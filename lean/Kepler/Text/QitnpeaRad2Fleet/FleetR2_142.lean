/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_142 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2272 -/

def L2272Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2272Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2272Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2272Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2272Cert : NLICert6 := mkRad2Cert L2272Lo L2272Hi L2272Cq L2272Wq

def L2272W : Fin 6 → PInt := rad2W L2272Cert

theorem L2272W_le : ∀ i, (L2272Cert.wq i).toQ ≤ (L2272W i).toQ := rad2W_le _

theorem L2272W_nonneg : ∀ i, 0 ≤ (L2272Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2272Wq i).toQ := by fin_cases i <;> norm_num [L2272Wq, QR.toQ]
  exact h

theorem L2272Shape : L2272Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2272Hlo : ∀ i, ((L2272Lo i).toQ : ℝ) ≤ ((L2272Cq i).toQ : ℝ) := by
  intro i
  have h : (L2272Lo i).toQ ≤ (L2272Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2272Hhi : ∀ i, ((L2272Cq i).toQ : ℝ) ≤ ((L2272Hi i).toQ : ℝ) := by
  intro i
  have h : (L2272Cq i).toQ ≤ (L2272Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2272Hwlo : ∀ i, ((L2272Cq i).toQ : ℝ) - ((L2272Lo i).toQ : ℝ) ≤ ((L2272Wq i).toQ : ℝ) := by
  intro i
  have h : (L2272Cq i).toQ - (L2272Lo i).toQ ≤ (L2272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2272Hwhi : ∀ i, ((L2272Hi i).toQ : ℝ) - ((L2272Cq i).toQ : ℝ) ≤ ((L2272Wq i).toQ : ℝ) := by
  intro i
  have h : (L2272Hi i).toQ - (L2272Cq i).toQ ≤ (L2272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2272Ctx : NLCtx L2272Cert :=
  mkCtx L2272Cert L2272Hlo L2272Hhi L2272Hwlo L2272Hwhi

/-- **The packed terminal accepts `L2272`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2272Term : pCheckTerm L2272W L2272Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2272TermPos : ∀ x ∈ L2272Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2272Ctx) L2272W_le L2272W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2272Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2272Shape pshapes_len)
    L2272Shape hpos hfoldPS L2272Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2272Bank {x : Fin 6 → ℝ} (hx : x ∈ L2272Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2272TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2273 -/

def L2273Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2273Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2273Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2273Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2273Cert : NLICert6 := mkRad2Cert L2273Lo L2273Hi L2273Cq L2273Wq

def L2273W : Fin 6 → PInt := rad2W L2273Cert

theorem L2273W_le : ∀ i, (L2273Cert.wq i).toQ ≤ (L2273W i).toQ := rad2W_le _

theorem L2273W_nonneg : ∀ i, 0 ≤ (L2273Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2273Wq i).toQ := by fin_cases i <;> norm_num [L2273Wq, QR.toQ]
  exact h

theorem L2273Shape : L2273Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2273Hlo : ∀ i, ((L2273Lo i).toQ : ℝ) ≤ ((L2273Cq i).toQ : ℝ) := by
  intro i
  have h : (L2273Lo i).toQ ≤ (L2273Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2273Hhi : ∀ i, ((L2273Cq i).toQ : ℝ) ≤ ((L2273Hi i).toQ : ℝ) := by
  intro i
  have h : (L2273Cq i).toQ ≤ (L2273Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2273Hwlo : ∀ i, ((L2273Cq i).toQ : ℝ) - ((L2273Lo i).toQ : ℝ) ≤ ((L2273Wq i).toQ : ℝ) := by
  intro i
  have h : (L2273Cq i).toQ - (L2273Lo i).toQ ≤ (L2273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2273Hwhi : ∀ i, ((L2273Hi i).toQ : ℝ) - ((L2273Cq i).toQ : ℝ) ≤ ((L2273Wq i).toQ : ℝ) := by
  intro i
  have h : (L2273Hi i).toQ - (L2273Cq i).toQ ≤ (L2273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2273Ctx : NLCtx L2273Cert :=
  mkCtx L2273Cert L2273Hlo L2273Hhi L2273Hwlo L2273Hwhi

/-- **The packed terminal accepts `L2273`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2273Term : pCheckTerm L2273W L2273Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2273TermPos : ∀ x ∈ L2273Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2273Ctx) L2273W_le L2273W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2273Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2273Shape pshapes_len)
    L2273Shape hpos hfoldPS L2273Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2273Bank {x : Fin 6 → ℝ} (hx : x ∈ L2273Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2273TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2274 -/

def L2274Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2274Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2274Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2274Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2274Cert : NLICert6 := mkRad2Cert L2274Lo L2274Hi L2274Cq L2274Wq

def L2274W : Fin 6 → PInt := rad2W L2274Cert

theorem L2274W_le : ∀ i, (L2274Cert.wq i).toQ ≤ (L2274W i).toQ := rad2W_le _

theorem L2274W_nonneg : ∀ i, 0 ≤ (L2274Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2274Wq i).toQ := by fin_cases i <;> norm_num [L2274Wq, QR.toQ]
  exact h

theorem L2274Shape : L2274Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2274Hlo : ∀ i, ((L2274Lo i).toQ : ℝ) ≤ ((L2274Cq i).toQ : ℝ) := by
  intro i
  have h : (L2274Lo i).toQ ≤ (L2274Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2274Hhi : ∀ i, ((L2274Cq i).toQ : ℝ) ≤ ((L2274Hi i).toQ : ℝ) := by
  intro i
  have h : (L2274Cq i).toQ ≤ (L2274Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2274Hwlo : ∀ i, ((L2274Cq i).toQ : ℝ) - ((L2274Lo i).toQ : ℝ) ≤ ((L2274Wq i).toQ : ℝ) := by
  intro i
  have h : (L2274Cq i).toQ - (L2274Lo i).toQ ≤ (L2274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2274Hwhi : ∀ i, ((L2274Hi i).toQ : ℝ) - ((L2274Cq i).toQ : ℝ) ≤ ((L2274Wq i).toQ : ℝ) := by
  intro i
  have h : (L2274Hi i).toQ - (L2274Cq i).toQ ≤ (L2274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2274Ctx : NLCtx L2274Cert :=
  mkCtx L2274Cert L2274Hlo L2274Hhi L2274Hwlo L2274Hwhi

/-- **The packed terminal accepts `L2274`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2274Term : pCheckTerm L2274W L2274Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2274TermPos : ∀ x ∈ L2274Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2274Ctx) L2274W_le L2274W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2274Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2274Shape pshapes_len)
    L2274Shape hpos hfoldPS L2274Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2274Bank {x : Fin 6 → ℝ} (hx : x ∈ L2274Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2274TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2275 -/

def L2275Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2275Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2275Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2275Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2275Cert : NLICert6 := mkRad2Cert L2275Lo L2275Hi L2275Cq L2275Wq

def L2275W : Fin 6 → PInt := rad2W L2275Cert

theorem L2275W_le : ∀ i, (L2275Cert.wq i).toQ ≤ (L2275W i).toQ := rad2W_le _

theorem L2275W_nonneg : ∀ i, 0 ≤ (L2275Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2275Wq i).toQ := by fin_cases i <;> norm_num [L2275Wq, QR.toQ]
  exact h

theorem L2275Shape : L2275Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2275Hlo : ∀ i, ((L2275Lo i).toQ : ℝ) ≤ ((L2275Cq i).toQ : ℝ) := by
  intro i
  have h : (L2275Lo i).toQ ≤ (L2275Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2275Hhi : ∀ i, ((L2275Cq i).toQ : ℝ) ≤ ((L2275Hi i).toQ : ℝ) := by
  intro i
  have h : (L2275Cq i).toQ ≤ (L2275Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2275Hwlo : ∀ i, ((L2275Cq i).toQ : ℝ) - ((L2275Lo i).toQ : ℝ) ≤ ((L2275Wq i).toQ : ℝ) := by
  intro i
  have h : (L2275Cq i).toQ - (L2275Lo i).toQ ≤ (L2275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2275Hwhi : ∀ i, ((L2275Hi i).toQ : ℝ) - ((L2275Cq i).toQ : ℝ) ≤ ((L2275Wq i).toQ : ℝ) := by
  intro i
  have h : (L2275Hi i).toQ - (L2275Cq i).toQ ≤ (L2275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2275Ctx : NLCtx L2275Cert :=
  mkCtx L2275Cert L2275Hlo L2275Hhi L2275Hwlo L2275Hwhi

/-- **The packed terminal accepts `L2275`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2275Term : pCheckTerm L2275W L2275Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2275TermPos : ∀ x ∈ L2275Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2275Ctx) L2275W_le L2275W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2275Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2275Shape pshapes_len)
    L2275Shape hpos hfoldPS L2275Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2275Bank {x : Fin 6 → ℝ} (hx : x ∈ L2275Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2275TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2276 -/

def L2276Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2276Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2276Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2276Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2276Cert : NLICert6 := mkRad2Cert L2276Lo L2276Hi L2276Cq L2276Wq

def L2276W : Fin 6 → PInt := rad2W L2276Cert

theorem L2276W_le : ∀ i, (L2276Cert.wq i).toQ ≤ (L2276W i).toQ := rad2W_le _

theorem L2276W_nonneg : ∀ i, 0 ≤ (L2276Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2276Wq i).toQ := by fin_cases i <;> norm_num [L2276Wq, QR.toQ]
  exact h

theorem L2276Shape : L2276Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2276Hlo : ∀ i, ((L2276Lo i).toQ : ℝ) ≤ ((L2276Cq i).toQ : ℝ) := by
  intro i
  have h : (L2276Lo i).toQ ≤ (L2276Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2276Hhi : ∀ i, ((L2276Cq i).toQ : ℝ) ≤ ((L2276Hi i).toQ : ℝ) := by
  intro i
  have h : (L2276Cq i).toQ ≤ (L2276Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2276Hwlo : ∀ i, ((L2276Cq i).toQ : ℝ) - ((L2276Lo i).toQ : ℝ) ≤ ((L2276Wq i).toQ : ℝ) := by
  intro i
  have h : (L2276Cq i).toQ - (L2276Lo i).toQ ≤ (L2276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2276Hwhi : ∀ i, ((L2276Hi i).toQ : ℝ) - ((L2276Cq i).toQ : ℝ) ≤ ((L2276Wq i).toQ : ℝ) := by
  intro i
  have h : (L2276Hi i).toQ - (L2276Cq i).toQ ≤ (L2276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2276Ctx : NLCtx L2276Cert :=
  mkCtx L2276Cert L2276Hlo L2276Hhi L2276Hwlo L2276Hwhi

/-- **The packed terminal accepts `L2276`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2276Term : pCheckTerm L2276W L2276Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2276TermPos : ∀ x ∈ L2276Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2276Ctx) L2276W_le L2276W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2276Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2276Shape pshapes_len)
    L2276Shape hpos hfoldPS L2276Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2276Bank {x : Fin 6 → ℝ} (hx : x ∈ L2276Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2276TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2277 -/

def L2277Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2277Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2277Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2277Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2277Cert : NLICert6 := mkRad2Cert L2277Lo L2277Hi L2277Cq L2277Wq

def L2277W : Fin 6 → PInt := rad2W L2277Cert

theorem L2277W_le : ∀ i, (L2277Cert.wq i).toQ ≤ (L2277W i).toQ := rad2W_le _

theorem L2277W_nonneg : ∀ i, 0 ≤ (L2277Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2277Wq i).toQ := by fin_cases i <;> norm_num [L2277Wq, QR.toQ]
  exact h

theorem L2277Shape : L2277Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2277Hlo : ∀ i, ((L2277Lo i).toQ : ℝ) ≤ ((L2277Cq i).toQ : ℝ) := by
  intro i
  have h : (L2277Lo i).toQ ≤ (L2277Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2277Hhi : ∀ i, ((L2277Cq i).toQ : ℝ) ≤ ((L2277Hi i).toQ : ℝ) := by
  intro i
  have h : (L2277Cq i).toQ ≤ (L2277Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2277Hwlo : ∀ i, ((L2277Cq i).toQ : ℝ) - ((L2277Lo i).toQ : ℝ) ≤ ((L2277Wq i).toQ : ℝ) := by
  intro i
  have h : (L2277Cq i).toQ - (L2277Lo i).toQ ≤ (L2277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2277Hwhi : ∀ i, ((L2277Hi i).toQ : ℝ) - ((L2277Cq i).toQ : ℝ) ≤ ((L2277Wq i).toQ : ℝ) := by
  intro i
  have h : (L2277Hi i).toQ - (L2277Cq i).toQ ≤ (L2277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2277Ctx : NLCtx L2277Cert :=
  mkCtx L2277Cert L2277Hlo L2277Hhi L2277Hwlo L2277Hwhi

/-- **The packed terminal accepts `L2277`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2277Term : pCheckTerm L2277W L2277Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2277TermPos : ∀ x ∈ L2277Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2277Ctx) L2277W_le L2277W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2277Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2277Shape pshapes_len)
    L2277Shape hpos hfoldPS L2277Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2277Bank {x : Fin 6 → ℝ} (hx : x ∈ L2277Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2277TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2278 -/

def L2278Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2278Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2278Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2278Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2278Cert : NLICert6 := mkRad2Cert L2278Lo L2278Hi L2278Cq L2278Wq

def L2278W : Fin 6 → PInt := rad2W L2278Cert

theorem L2278W_le : ∀ i, (L2278Cert.wq i).toQ ≤ (L2278W i).toQ := rad2W_le _

theorem L2278W_nonneg : ∀ i, 0 ≤ (L2278Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2278Wq i).toQ := by fin_cases i <;> norm_num [L2278Wq, QR.toQ]
  exact h

theorem L2278Shape : L2278Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2278Hlo : ∀ i, ((L2278Lo i).toQ : ℝ) ≤ ((L2278Cq i).toQ : ℝ) := by
  intro i
  have h : (L2278Lo i).toQ ≤ (L2278Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2278Hhi : ∀ i, ((L2278Cq i).toQ : ℝ) ≤ ((L2278Hi i).toQ : ℝ) := by
  intro i
  have h : (L2278Cq i).toQ ≤ (L2278Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2278Hwlo : ∀ i, ((L2278Cq i).toQ : ℝ) - ((L2278Lo i).toQ : ℝ) ≤ ((L2278Wq i).toQ : ℝ) := by
  intro i
  have h : (L2278Cq i).toQ - (L2278Lo i).toQ ≤ (L2278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2278Hwhi : ∀ i, ((L2278Hi i).toQ : ℝ) - ((L2278Cq i).toQ : ℝ) ≤ ((L2278Wq i).toQ : ℝ) := by
  intro i
  have h : (L2278Hi i).toQ - (L2278Cq i).toQ ≤ (L2278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2278Ctx : NLCtx L2278Cert :=
  mkCtx L2278Cert L2278Hlo L2278Hhi L2278Hwlo L2278Hwhi

/-- **The packed terminal accepts `L2278`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2278Term : pCheckTerm L2278W L2278Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2278TermPos : ∀ x ∈ L2278Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2278Ctx) L2278W_le L2278W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2278Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2278Shape pshapes_len)
    L2278Shape hpos hfoldPS L2278Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2278Bank {x : Fin 6 → ℝ} (hx : x ∈ L2278Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2278TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2279 -/

def L2279Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2279Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2279Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2279Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2279Cert : NLICert6 := mkRad2Cert L2279Lo L2279Hi L2279Cq L2279Wq

def L2279W : Fin 6 → PInt := rad2W L2279Cert

theorem L2279W_le : ∀ i, (L2279Cert.wq i).toQ ≤ (L2279W i).toQ := rad2W_le _

theorem L2279W_nonneg : ∀ i, 0 ≤ (L2279Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2279Wq i).toQ := by fin_cases i <;> norm_num [L2279Wq, QR.toQ]
  exact h

theorem L2279Shape : L2279Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2279Hlo : ∀ i, ((L2279Lo i).toQ : ℝ) ≤ ((L2279Cq i).toQ : ℝ) := by
  intro i
  have h : (L2279Lo i).toQ ≤ (L2279Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2279Hhi : ∀ i, ((L2279Cq i).toQ : ℝ) ≤ ((L2279Hi i).toQ : ℝ) := by
  intro i
  have h : (L2279Cq i).toQ ≤ (L2279Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2279Hwlo : ∀ i, ((L2279Cq i).toQ : ℝ) - ((L2279Lo i).toQ : ℝ) ≤ ((L2279Wq i).toQ : ℝ) := by
  intro i
  have h : (L2279Cq i).toQ - (L2279Lo i).toQ ≤ (L2279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2279Hwhi : ∀ i, ((L2279Hi i).toQ : ℝ) - ((L2279Cq i).toQ : ℝ) ≤ ((L2279Wq i).toQ : ℝ) := by
  intro i
  have h : (L2279Hi i).toQ - (L2279Cq i).toQ ≤ (L2279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2279Ctx : NLCtx L2279Cert :=
  mkCtx L2279Cert L2279Hlo L2279Hhi L2279Hwlo L2279Hwhi

/-- **The packed terminal accepts `L2279`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2279Term : pCheckTerm L2279W L2279Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2279TermPos : ∀ x ∈ L2279Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2279Ctx) L2279W_le L2279W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2279Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2279Shape pshapes_len)
    L2279Shape hpos hfoldPS L2279Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2279Bank {x : Fin 6 → ℝ} (hx : x ∈ L2279Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2279TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2280 -/

def L2280Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2280Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2280Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2280Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2280Cert : NLICert6 := mkRad2Cert L2280Lo L2280Hi L2280Cq L2280Wq

def L2280W : Fin 6 → PInt := rad2W L2280Cert

theorem L2280W_le : ∀ i, (L2280Cert.wq i).toQ ≤ (L2280W i).toQ := rad2W_le _

theorem L2280W_nonneg : ∀ i, 0 ≤ (L2280Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2280Wq i).toQ := by fin_cases i <;> norm_num [L2280Wq, QR.toQ]
  exact h

theorem L2280Shape : L2280Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2280Hlo : ∀ i, ((L2280Lo i).toQ : ℝ) ≤ ((L2280Cq i).toQ : ℝ) := by
  intro i
  have h : (L2280Lo i).toQ ≤ (L2280Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2280Hhi : ∀ i, ((L2280Cq i).toQ : ℝ) ≤ ((L2280Hi i).toQ : ℝ) := by
  intro i
  have h : (L2280Cq i).toQ ≤ (L2280Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2280Hwlo : ∀ i, ((L2280Cq i).toQ : ℝ) - ((L2280Lo i).toQ : ℝ) ≤ ((L2280Wq i).toQ : ℝ) := by
  intro i
  have h : (L2280Cq i).toQ - (L2280Lo i).toQ ≤ (L2280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2280Hwhi : ∀ i, ((L2280Hi i).toQ : ℝ) - ((L2280Cq i).toQ : ℝ) ≤ ((L2280Wq i).toQ : ℝ) := by
  intro i
  have h : (L2280Hi i).toQ - (L2280Cq i).toQ ≤ (L2280Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2280Ctx : NLCtx L2280Cert :=
  mkCtx L2280Cert L2280Hlo L2280Hhi L2280Hwlo L2280Hwhi

/-- **The packed terminal accepts `L2280`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2280Term : pCheckTerm L2280W L2280Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2280TermPos : ∀ x ∈ L2280Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2280Ctx) L2280W_le L2280W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2280Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2280Shape pshapes_len)
    L2280Shape hpos hfoldPS L2280Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2280Bank {x : Fin 6 → ℝ} (hx : x ∈ L2280Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2280TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2281 -/

def L2281Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2281Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2281Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2281Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2281Cert : NLICert6 := mkRad2Cert L2281Lo L2281Hi L2281Cq L2281Wq

def L2281W : Fin 6 → PInt := rad2W L2281Cert

theorem L2281W_le : ∀ i, (L2281Cert.wq i).toQ ≤ (L2281W i).toQ := rad2W_le _

theorem L2281W_nonneg : ∀ i, 0 ≤ (L2281Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2281Wq i).toQ := by fin_cases i <;> norm_num [L2281Wq, QR.toQ]
  exact h

theorem L2281Shape : L2281Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2281Hlo : ∀ i, ((L2281Lo i).toQ : ℝ) ≤ ((L2281Cq i).toQ : ℝ) := by
  intro i
  have h : (L2281Lo i).toQ ≤ (L2281Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2281Hhi : ∀ i, ((L2281Cq i).toQ : ℝ) ≤ ((L2281Hi i).toQ : ℝ) := by
  intro i
  have h : (L2281Cq i).toQ ≤ (L2281Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2281Hwlo : ∀ i, ((L2281Cq i).toQ : ℝ) - ((L2281Lo i).toQ : ℝ) ≤ ((L2281Wq i).toQ : ℝ) := by
  intro i
  have h : (L2281Cq i).toQ - (L2281Lo i).toQ ≤ (L2281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2281Hwhi : ∀ i, ((L2281Hi i).toQ : ℝ) - ((L2281Cq i).toQ : ℝ) ≤ ((L2281Wq i).toQ : ℝ) := by
  intro i
  have h : (L2281Hi i).toQ - (L2281Cq i).toQ ≤ (L2281Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2281Ctx : NLCtx L2281Cert :=
  mkCtx L2281Cert L2281Hlo L2281Hhi L2281Hwlo L2281Hwhi

/-- **The packed terminal accepts `L2281`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2281Term : pCheckTerm L2281W L2281Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2281TermPos : ∀ x ∈ L2281Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2281Ctx) L2281W_le L2281W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2281Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2281Shape pshapes_len)
    L2281Shape hpos hfoldPS L2281Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2281Bank {x : Fin 6 → ℝ} (hx : x ∈ L2281Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2281TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2282 -/

def L2282Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2282Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2282Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2282Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2282Cert : NLICert6 := mkRad2Cert L2282Lo L2282Hi L2282Cq L2282Wq

def L2282W : Fin 6 → PInt := rad2W L2282Cert

theorem L2282W_le : ∀ i, (L2282Cert.wq i).toQ ≤ (L2282W i).toQ := rad2W_le _

theorem L2282W_nonneg : ∀ i, 0 ≤ (L2282Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2282Wq i).toQ := by fin_cases i <;> norm_num [L2282Wq, QR.toQ]
  exact h

theorem L2282Shape : L2282Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2282Hlo : ∀ i, ((L2282Lo i).toQ : ℝ) ≤ ((L2282Cq i).toQ : ℝ) := by
  intro i
  have h : (L2282Lo i).toQ ≤ (L2282Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2282Hhi : ∀ i, ((L2282Cq i).toQ : ℝ) ≤ ((L2282Hi i).toQ : ℝ) := by
  intro i
  have h : (L2282Cq i).toQ ≤ (L2282Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2282Hwlo : ∀ i, ((L2282Cq i).toQ : ℝ) - ((L2282Lo i).toQ : ℝ) ≤ ((L2282Wq i).toQ : ℝ) := by
  intro i
  have h : (L2282Cq i).toQ - (L2282Lo i).toQ ≤ (L2282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2282Hwhi : ∀ i, ((L2282Hi i).toQ : ℝ) - ((L2282Cq i).toQ : ℝ) ≤ ((L2282Wq i).toQ : ℝ) := by
  intro i
  have h : (L2282Hi i).toQ - (L2282Cq i).toQ ≤ (L2282Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2282Ctx : NLCtx L2282Cert :=
  mkCtx L2282Cert L2282Hlo L2282Hhi L2282Hwlo L2282Hwhi

/-- **The packed terminal accepts `L2282`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2282Term : pCheckTerm L2282W L2282Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2282TermPos : ∀ x ∈ L2282Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2282Ctx) L2282W_le L2282W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2282Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2282Shape pshapes_len)
    L2282Shape hpos hfoldPS L2282Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2282Bank {x : Fin 6 → ℝ} (hx : x ∈ L2282Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2282TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2283 -/

def L2283Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2283Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2283Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2283Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2283Cert : NLICert6 := mkRad2Cert L2283Lo L2283Hi L2283Cq L2283Wq

def L2283W : Fin 6 → PInt := rad2W L2283Cert

theorem L2283W_le : ∀ i, (L2283Cert.wq i).toQ ≤ (L2283W i).toQ := rad2W_le _

theorem L2283W_nonneg : ∀ i, 0 ≤ (L2283Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2283Wq i).toQ := by fin_cases i <;> norm_num [L2283Wq, QR.toQ]
  exact h

theorem L2283Shape : L2283Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2283Hlo : ∀ i, ((L2283Lo i).toQ : ℝ) ≤ ((L2283Cq i).toQ : ℝ) := by
  intro i
  have h : (L2283Lo i).toQ ≤ (L2283Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2283Hhi : ∀ i, ((L2283Cq i).toQ : ℝ) ≤ ((L2283Hi i).toQ : ℝ) := by
  intro i
  have h : (L2283Cq i).toQ ≤ (L2283Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2283Hwlo : ∀ i, ((L2283Cq i).toQ : ℝ) - ((L2283Lo i).toQ : ℝ) ≤ ((L2283Wq i).toQ : ℝ) := by
  intro i
  have h : (L2283Cq i).toQ - (L2283Lo i).toQ ≤ (L2283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2283Hwhi : ∀ i, ((L2283Hi i).toQ : ℝ) - ((L2283Cq i).toQ : ℝ) ≤ ((L2283Wq i).toQ : ℝ) := by
  intro i
  have h : (L2283Hi i).toQ - (L2283Cq i).toQ ≤ (L2283Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2283Ctx : NLCtx L2283Cert :=
  mkCtx L2283Cert L2283Hlo L2283Hhi L2283Hwlo L2283Hwhi

/-- **The packed terminal accepts `L2283`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2283Term : pCheckTerm L2283W L2283Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2283TermPos : ∀ x ∈ L2283Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2283Ctx) L2283W_le L2283W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2283Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2283Shape pshapes_len)
    L2283Shape hpos hfoldPS L2283Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2283Bank {x : Fin 6 → ℝ} (hx : x ∈ L2283Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2283TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2284 -/

def L2284Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2284Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2284Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2284Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2284Cert : NLICert6 := mkRad2Cert L2284Lo L2284Hi L2284Cq L2284Wq

def L2284W : Fin 6 → PInt := rad2W L2284Cert

theorem L2284W_le : ∀ i, (L2284Cert.wq i).toQ ≤ (L2284W i).toQ := rad2W_le _

theorem L2284W_nonneg : ∀ i, 0 ≤ (L2284Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2284Wq i).toQ := by fin_cases i <;> norm_num [L2284Wq, QR.toQ]
  exact h

theorem L2284Shape : L2284Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2284Hlo : ∀ i, ((L2284Lo i).toQ : ℝ) ≤ ((L2284Cq i).toQ : ℝ) := by
  intro i
  have h : (L2284Lo i).toQ ≤ (L2284Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2284Hhi : ∀ i, ((L2284Cq i).toQ : ℝ) ≤ ((L2284Hi i).toQ : ℝ) := by
  intro i
  have h : (L2284Cq i).toQ ≤ (L2284Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2284Hwlo : ∀ i, ((L2284Cq i).toQ : ℝ) - ((L2284Lo i).toQ : ℝ) ≤ ((L2284Wq i).toQ : ℝ) := by
  intro i
  have h : (L2284Cq i).toQ - (L2284Lo i).toQ ≤ (L2284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2284Hwhi : ∀ i, ((L2284Hi i).toQ : ℝ) - ((L2284Cq i).toQ : ℝ) ≤ ((L2284Wq i).toQ : ℝ) := by
  intro i
  have h : (L2284Hi i).toQ - (L2284Cq i).toQ ≤ (L2284Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2284Ctx : NLCtx L2284Cert :=
  mkCtx L2284Cert L2284Hlo L2284Hhi L2284Hwlo L2284Hwhi

/-- **The packed terminal accepts `L2284`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2284Term : pCheckTerm L2284W L2284Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2284TermPos : ∀ x ∈ L2284Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2284Ctx) L2284W_le L2284W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2284Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2284Shape pshapes_len)
    L2284Shape hpos hfoldPS L2284Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2284Bank {x : Fin 6 → ℝ} (hx : x ∈ L2284Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2284TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2285 -/

def L2285Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2285Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2285Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2285Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2285Cert : NLICert6 := mkRad2Cert L2285Lo L2285Hi L2285Cq L2285Wq

def L2285W : Fin 6 → PInt := rad2W L2285Cert

theorem L2285W_le : ∀ i, (L2285Cert.wq i).toQ ≤ (L2285W i).toQ := rad2W_le _

theorem L2285W_nonneg : ∀ i, 0 ≤ (L2285Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2285Wq i).toQ := by fin_cases i <;> norm_num [L2285Wq, QR.toQ]
  exact h

theorem L2285Shape : L2285Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2285Hlo : ∀ i, ((L2285Lo i).toQ : ℝ) ≤ ((L2285Cq i).toQ : ℝ) := by
  intro i
  have h : (L2285Lo i).toQ ≤ (L2285Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2285Hhi : ∀ i, ((L2285Cq i).toQ : ℝ) ≤ ((L2285Hi i).toQ : ℝ) := by
  intro i
  have h : (L2285Cq i).toQ ≤ (L2285Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2285Hwlo : ∀ i, ((L2285Cq i).toQ : ℝ) - ((L2285Lo i).toQ : ℝ) ≤ ((L2285Wq i).toQ : ℝ) := by
  intro i
  have h : (L2285Cq i).toQ - (L2285Lo i).toQ ≤ (L2285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2285Hwhi : ∀ i, ((L2285Hi i).toQ : ℝ) - ((L2285Cq i).toQ : ℝ) ≤ ((L2285Wq i).toQ : ℝ) := by
  intro i
  have h : (L2285Hi i).toQ - (L2285Cq i).toQ ≤ (L2285Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2285Ctx : NLCtx L2285Cert :=
  mkCtx L2285Cert L2285Hlo L2285Hhi L2285Hwlo L2285Hwhi

/-- **The packed terminal accepts `L2285`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2285Term : pCheckTerm L2285W L2285Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2285TermPos : ∀ x ∈ L2285Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2285Ctx) L2285W_le L2285W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2285Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2285Shape pshapes_len)
    L2285Shape hpos hfoldPS L2285Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2285Bank {x : Fin 6 → ℝ} (hx : x ∈ L2285Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2285TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2286 -/

def L2286Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2286Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2286Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2286Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2286Cert : NLICert6 := mkRad2Cert L2286Lo L2286Hi L2286Cq L2286Wq

def L2286W : Fin 6 → PInt := rad2W L2286Cert

theorem L2286W_le : ∀ i, (L2286Cert.wq i).toQ ≤ (L2286W i).toQ := rad2W_le _

theorem L2286W_nonneg : ∀ i, 0 ≤ (L2286Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2286Wq i).toQ := by fin_cases i <;> norm_num [L2286Wq, QR.toQ]
  exact h

theorem L2286Shape : L2286Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2286Hlo : ∀ i, ((L2286Lo i).toQ : ℝ) ≤ ((L2286Cq i).toQ : ℝ) := by
  intro i
  have h : (L2286Lo i).toQ ≤ (L2286Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2286Hhi : ∀ i, ((L2286Cq i).toQ : ℝ) ≤ ((L2286Hi i).toQ : ℝ) := by
  intro i
  have h : (L2286Cq i).toQ ≤ (L2286Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2286Hwlo : ∀ i, ((L2286Cq i).toQ : ℝ) - ((L2286Lo i).toQ : ℝ) ≤ ((L2286Wq i).toQ : ℝ) := by
  intro i
  have h : (L2286Cq i).toQ - (L2286Lo i).toQ ≤ (L2286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2286Hwhi : ∀ i, ((L2286Hi i).toQ : ℝ) - ((L2286Cq i).toQ : ℝ) ≤ ((L2286Wq i).toQ : ℝ) := by
  intro i
  have h : (L2286Hi i).toQ - (L2286Cq i).toQ ≤ (L2286Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2286Ctx : NLCtx L2286Cert :=
  mkCtx L2286Cert L2286Hlo L2286Hhi L2286Hwlo L2286Hwhi

/-- **The packed terminal accepts `L2286`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2286Term : pCheckTerm L2286W L2286Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2286TermPos : ∀ x ∈ L2286Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2286Ctx) L2286W_le L2286W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2286Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2286Shape pshapes_len)
    L2286Shape hpos hfoldPS L2286Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2286Bank {x : Fin 6 → ℝ} (hx : x ∈ L2286Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2286TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2287 -/

def L2287Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2287Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2287Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2287Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2287Cert : NLICert6 := mkRad2Cert L2287Lo L2287Hi L2287Cq L2287Wq

def L2287W : Fin 6 → PInt := rad2W L2287Cert

theorem L2287W_le : ∀ i, (L2287Cert.wq i).toQ ≤ (L2287W i).toQ := rad2W_le _

theorem L2287W_nonneg : ∀ i, 0 ≤ (L2287Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2287Wq i).toQ := by fin_cases i <;> norm_num [L2287Wq, QR.toQ]
  exact h

theorem L2287Shape : L2287Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2287Hlo : ∀ i, ((L2287Lo i).toQ : ℝ) ≤ ((L2287Cq i).toQ : ℝ) := by
  intro i
  have h : (L2287Lo i).toQ ≤ (L2287Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2287Hhi : ∀ i, ((L2287Cq i).toQ : ℝ) ≤ ((L2287Hi i).toQ : ℝ) := by
  intro i
  have h : (L2287Cq i).toQ ≤ (L2287Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2287Hwlo : ∀ i, ((L2287Cq i).toQ : ℝ) - ((L2287Lo i).toQ : ℝ) ≤ ((L2287Wq i).toQ : ℝ) := by
  intro i
  have h : (L2287Cq i).toQ - (L2287Lo i).toQ ≤ (L2287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2287Hwhi : ∀ i, ((L2287Hi i).toQ : ℝ) - ((L2287Cq i).toQ : ℝ) ≤ ((L2287Wq i).toQ : ℝ) := by
  intro i
  have h : (L2287Hi i).toQ - (L2287Cq i).toQ ≤ (L2287Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2287Ctx : NLCtx L2287Cert :=
  mkCtx L2287Cert L2287Hlo L2287Hhi L2287Hwlo L2287Hwhi

/-- **The packed terminal accepts `L2287`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2287Term : pCheckTerm L2287W L2287Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2287TermPos : ∀ x ∈ L2287Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2287Ctx) L2287W_le L2287W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2287Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2287Shape pshapes_len)
    L2287Shape hpos hfoldPS L2287Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2287Bank {x : Fin 6 → ℝ} (hx : x ∈ L2287Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2287TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
