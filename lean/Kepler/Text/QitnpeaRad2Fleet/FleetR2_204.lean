/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_204 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3264 -/

def L3264Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3264Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3264Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3264Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3264Cert : NLICert6 := mkRad2Cert L3264Lo L3264Hi L3264Cq L3264Wq

def L3264W : Fin 6 → PInt := rad2W L3264Cert

theorem L3264W_le : ∀ i, (L3264Cert.wq i).toQ ≤ (L3264W i).toQ := rad2W_le _

theorem L3264W_nonneg : ∀ i, 0 ≤ (L3264Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3264Wq i).toQ := by fin_cases i <;> norm_num [L3264Wq, QR.toQ]
  exact h

theorem L3264Shape : L3264Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3264Hlo : ∀ i, ((L3264Lo i).toQ : ℝ) ≤ ((L3264Cq i).toQ : ℝ) := by
  intro i
  have h : (L3264Lo i).toQ ≤ (L3264Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3264Hhi : ∀ i, ((L3264Cq i).toQ : ℝ) ≤ ((L3264Hi i).toQ : ℝ) := by
  intro i
  have h : (L3264Cq i).toQ ≤ (L3264Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3264Hwlo : ∀ i, ((L3264Cq i).toQ : ℝ) - ((L3264Lo i).toQ : ℝ) ≤ ((L3264Wq i).toQ : ℝ) := by
  intro i
  have h : (L3264Cq i).toQ - (L3264Lo i).toQ ≤ (L3264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3264Hwhi : ∀ i, ((L3264Hi i).toQ : ℝ) - ((L3264Cq i).toQ : ℝ) ≤ ((L3264Wq i).toQ : ℝ) := by
  intro i
  have h : (L3264Hi i).toQ - (L3264Cq i).toQ ≤ (L3264Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3264Ctx : NLCtx L3264Cert :=
  mkCtx L3264Cert L3264Hlo L3264Hhi L3264Hwlo L3264Hwhi

/-- **The packed terminal accepts `L3264`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3264Term : pCheckTerm L3264W L3264Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3264TermPos : ∀ x ∈ L3264Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3264Ctx) L3264W_le L3264W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3264Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3264Shape pshapes_len)
    L3264Shape hpos hfoldPS L3264Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3264Bank {x : Fin 6 → ℝ} (hx : x ∈ L3264Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3264TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3265 -/

def L3265Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3265Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3265Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3265Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3265Cert : NLICert6 := mkRad2Cert L3265Lo L3265Hi L3265Cq L3265Wq

def L3265W : Fin 6 → PInt := rad2W L3265Cert

theorem L3265W_le : ∀ i, (L3265Cert.wq i).toQ ≤ (L3265W i).toQ := rad2W_le _

theorem L3265W_nonneg : ∀ i, 0 ≤ (L3265Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3265Wq i).toQ := by fin_cases i <;> norm_num [L3265Wq, QR.toQ]
  exact h

theorem L3265Shape : L3265Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3265Hlo : ∀ i, ((L3265Lo i).toQ : ℝ) ≤ ((L3265Cq i).toQ : ℝ) := by
  intro i
  have h : (L3265Lo i).toQ ≤ (L3265Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3265Hhi : ∀ i, ((L3265Cq i).toQ : ℝ) ≤ ((L3265Hi i).toQ : ℝ) := by
  intro i
  have h : (L3265Cq i).toQ ≤ (L3265Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3265Hwlo : ∀ i, ((L3265Cq i).toQ : ℝ) - ((L3265Lo i).toQ : ℝ) ≤ ((L3265Wq i).toQ : ℝ) := by
  intro i
  have h : (L3265Cq i).toQ - (L3265Lo i).toQ ≤ (L3265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3265Hwhi : ∀ i, ((L3265Hi i).toQ : ℝ) - ((L3265Cq i).toQ : ℝ) ≤ ((L3265Wq i).toQ : ℝ) := by
  intro i
  have h : (L3265Hi i).toQ - (L3265Cq i).toQ ≤ (L3265Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3265Ctx : NLCtx L3265Cert :=
  mkCtx L3265Cert L3265Hlo L3265Hhi L3265Hwlo L3265Hwhi

/-- **The packed terminal accepts `L3265`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3265Term : pCheckTerm L3265W L3265Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3265TermPos : ∀ x ∈ L3265Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3265Ctx) L3265W_le L3265W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3265Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3265Shape pshapes_len)
    L3265Shape hpos hfoldPS L3265Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3265Bank {x : Fin 6 → ℝ} (hx : x ∈ L3265Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3265TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3266 -/

def L3266Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3266Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3266Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3266Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3266Cert : NLICert6 := mkRad2Cert L3266Lo L3266Hi L3266Cq L3266Wq

def L3266W : Fin 6 → PInt := rad2W L3266Cert

theorem L3266W_le : ∀ i, (L3266Cert.wq i).toQ ≤ (L3266W i).toQ := rad2W_le _

theorem L3266W_nonneg : ∀ i, 0 ≤ (L3266Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3266Wq i).toQ := by fin_cases i <;> norm_num [L3266Wq, QR.toQ]
  exact h

theorem L3266Shape : L3266Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3266Hlo : ∀ i, ((L3266Lo i).toQ : ℝ) ≤ ((L3266Cq i).toQ : ℝ) := by
  intro i
  have h : (L3266Lo i).toQ ≤ (L3266Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3266Hhi : ∀ i, ((L3266Cq i).toQ : ℝ) ≤ ((L3266Hi i).toQ : ℝ) := by
  intro i
  have h : (L3266Cq i).toQ ≤ (L3266Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3266Hwlo : ∀ i, ((L3266Cq i).toQ : ℝ) - ((L3266Lo i).toQ : ℝ) ≤ ((L3266Wq i).toQ : ℝ) := by
  intro i
  have h : (L3266Cq i).toQ - (L3266Lo i).toQ ≤ (L3266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3266Hwhi : ∀ i, ((L3266Hi i).toQ : ℝ) - ((L3266Cq i).toQ : ℝ) ≤ ((L3266Wq i).toQ : ℝ) := by
  intro i
  have h : (L3266Hi i).toQ - (L3266Cq i).toQ ≤ (L3266Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3266Ctx : NLCtx L3266Cert :=
  mkCtx L3266Cert L3266Hlo L3266Hhi L3266Hwlo L3266Hwhi

/-- **The packed terminal accepts `L3266`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3266Term : pCheckTerm L3266W L3266Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3266TermPos : ∀ x ∈ L3266Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3266Ctx) L3266W_le L3266W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3266Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3266Shape pshapes_len)
    L3266Shape hpos hfoldPS L3266Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3266Bank {x : Fin 6 → ℝ} (hx : x ∈ L3266Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3266TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3267 -/

def L3267Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3267Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3267Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3267Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3267Cert : NLICert6 := mkRad2Cert L3267Lo L3267Hi L3267Cq L3267Wq

def L3267W : Fin 6 → PInt := rad2W L3267Cert

theorem L3267W_le : ∀ i, (L3267Cert.wq i).toQ ≤ (L3267W i).toQ := rad2W_le _

theorem L3267W_nonneg : ∀ i, 0 ≤ (L3267Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3267Wq i).toQ := by fin_cases i <;> norm_num [L3267Wq, QR.toQ]
  exact h

theorem L3267Shape : L3267Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3267Hlo : ∀ i, ((L3267Lo i).toQ : ℝ) ≤ ((L3267Cq i).toQ : ℝ) := by
  intro i
  have h : (L3267Lo i).toQ ≤ (L3267Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3267Hhi : ∀ i, ((L3267Cq i).toQ : ℝ) ≤ ((L3267Hi i).toQ : ℝ) := by
  intro i
  have h : (L3267Cq i).toQ ≤ (L3267Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3267Hwlo : ∀ i, ((L3267Cq i).toQ : ℝ) - ((L3267Lo i).toQ : ℝ) ≤ ((L3267Wq i).toQ : ℝ) := by
  intro i
  have h : (L3267Cq i).toQ - (L3267Lo i).toQ ≤ (L3267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3267Hwhi : ∀ i, ((L3267Hi i).toQ : ℝ) - ((L3267Cq i).toQ : ℝ) ≤ ((L3267Wq i).toQ : ℝ) := by
  intro i
  have h : (L3267Hi i).toQ - (L3267Cq i).toQ ≤ (L3267Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3267Ctx : NLCtx L3267Cert :=
  mkCtx L3267Cert L3267Hlo L3267Hhi L3267Hwlo L3267Hwhi

/-- **The packed terminal accepts `L3267`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3267Term : pCheckTerm L3267W L3267Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3267TermPos : ∀ x ∈ L3267Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3267Ctx) L3267W_le L3267W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3267Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3267Shape pshapes_len)
    L3267Shape hpos hfoldPS L3267Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3267Bank {x : Fin 6 → ℝ} (hx : x ∈ L3267Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3267TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3268 -/

def L3268Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3268Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3268Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3268Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3268Cert : NLICert6 := mkRad2Cert L3268Lo L3268Hi L3268Cq L3268Wq

def L3268W : Fin 6 → PInt := rad2W L3268Cert

theorem L3268W_le : ∀ i, (L3268Cert.wq i).toQ ≤ (L3268W i).toQ := rad2W_le _

theorem L3268W_nonneg : ∀ i, 0 ≤ (L3268Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3268Wq i).toQ := by fin_cases i <;> norm_num [L3268Wq, QR.toQ]
  exact h

theorem L3268Shape : L3268Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3268Hlo : ∀ i, ((L3268Lo i).toQ : ℝ) ≤ ((L3268Cq i).toQ : ℝ) := by
  intro i
  have h : (L3268Lo i).toQ ≤ (L3268Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3268Hhi : ∀ i, ((L3268Cq i).toQ : ℝ) ≤ ((L3268Hi i).toQ : ℝ) := by
  intro i
  have h : (L3268Cq i).toQ ≤ (L3268Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3268Hwlo : ∀ i, ((L3268Cq i).toQ : ℝ) - ((L3268Lo i).toQ : ℝ) ≤ ((L3268Wq i).toQ : ℝ) := by
  intro i
  have h : (L3268Cq i).toQ - (L3268Lo i).toQ ≤ (L3268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3268Hwhi : ∀ i, ((L3268Hi i).toQ : ℝ) - ((L3268Cq i).toQ : ℝ) ≤ ((L3268Wq i).toQ : ℝ) := by
  intro i
  have h : (L3268Hi i).toQ - (L3268Cq i).toQ ≤ (L3268Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3268Ctx : NLCtx L3268Cert :=
  mkCtx L3268Cert L3268Hlo L3268Hhi L3268Hwlo L3268Hwhi

/-- **The packed terminal accepts `L3268`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3268Term : pCheckTerm L3268W L3268Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3268TermPos : ∀ x ∈ L3268Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3268Ctx) L3268W_le L3268W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3268Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3268Shape pshapes_len)
    L3268Shape hpos hfoldPS L3268Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3268Bank {x : Fin 6 → ℝ} (hx : x ∈ L3268Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3268TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3269 -/

def L3269Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3269Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3269Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3269Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3269Cert : NLICert6 := mkRad2Cert L3269Lo L3269Hi L3269Cq L3269Wq

def L3269W : Fin 6 → PInt := rad2W L3269Cert

theorem L3269W_le : ∀ i, (L3269Cert.wq i).toQ ≤ (L3269W i).toQ := rad2W_le _

theorem L3269W_nonneg : ∀ i, 0 ≤ (L3269Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3269Wq i).toQ := by fin_cases i <;> norm_num [L3269Wq, QR.toQ]
  exact h

theorem L3269Shape : L3269Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3269Hlo : ∀ i, ((L3269Lo i).toQ : ℝ) ≤ ((L3269Cq i).toQ : ℝ) := by
  intro i
  have h : (L3269Lo i).toQ ≤ (L3269Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3269Hhi : ∀ i, ((L3269Cq i).toQ : ℝ) ≤ ((L3269Hi i).toQ : ℝ) := by
  intro i
  have h : (L3269Cq i).toQ ≤ (L3269Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3269Hwlo : ∀ i, ((L3269Cq i).toQ : ℝ) - ((L3269Lo i).toQ : ℝ) ≤ ((L3269Wq i).toQ : ℝ) := by
  intro i
  have h : (L3269Cq i).toQ - (L3269Lo i).toQ ≤ (L3269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3269Hwhi : ∀ i, ((L3269Hi i).toQ : ℝ) - ((L3269Cq i).toQ : ℝ) ≤ ((L3269Wq i).toQ : ℝ) := by
  intro i
  have h : (L3269Hi i).toQ - (L3269Cq i).toQ ≤ (L3269Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3269Ctx : NLCtx L3269Cert :=
  mkCtx L3269Cert L3269Hlo L3269Hhi L3269Hwlo L3269Hwhi

/-- **The packed terminal accepts `L3269`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3269Term : pCheckTerm L3269W L3269Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3269TermPos : ∀ x ∈ L3269Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3269Ctx) L3269W_le L3269W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3269Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3269Shape pshapes_len)
    L3269Shape hpos hfoldPS L3269Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3269Bank {x : Fin 6 → ℝ} (hx : x ∈ L3269Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3269TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3270 -/

def L3270Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3270Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3270Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3270Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3270Cert : NLICert6 := mkRad2Cert L3270Lo L3270Hi L3270Cq L3270Wq

def L3270W : Fin 6 → PInt := rad2W L3270Cert

theorem L3270W_le : ∀ i, (L3270Cert.wq i).toQ ≤ (L3270W i).toQ := rad2W_le _

theorem L3270W_nonneg : ∀ i, 0 ≤ (L3270Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3270Wq i).toQ := by fin_cases i <;> norm_num [L3270Wq, QR.toQ]
  exact h

theorem L3270Shape : L3270Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3270Hlo : ∀ i, ((L3270Lo i).toQ : ℝ) ≤ ((L3270Cq i).toQ : ℝ) := by
  intro i
  have h : (L3270Lo i).toQ ≤ (L3270Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3270Hhi : ∀ i, ((L3270Cq i).toQ : ℝ) ≤ ((L3270Hi i).toQ : ℝ) := by
  intro i
  have h : (L3270Cq i).toQ ≤ (L3270Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3270Hwlo : ∀ i, ((L3270Cq i).toQ : ℝ) - ((L3270Lo i).toQ : ℝ) ≤ ((L3270Wq i).toQ : ℝ) := by
  intro i
  have h : (L3270Cq i).toQ - (L3270Lo i).toQ ≤ (L3270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3270Hwhi : ∀ i, ((L3270Hi i).toQ : ℝ) - ((L3270Cq i).toQ : ℝ) ≤ ((L3270Wq i).toQ : ℝ) := by
  intro i
  have h : (L3270Hi i).toQ - (L3270Cq i).toQ ≤ (L3270Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3270Ctx : NLCtx L3270Cert :=
  mkCtx L3270Cert L3270Hlo L3270Hhi L3270Hwlo L3270Hwhi

/-- **The packed terminal accepts `L3270`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3270Term : pCheckTerm L3270W L3270Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3270TermPos : ∀ x ∈ L3270Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3270Ctx) L3270W_le L3270W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3270Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3270Shape pshapes_len)
    L3270Shape hpos hfoldPS L3270Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3270Bank {x : Fin 6 → ℝ} (hx : x ∈ L3270Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3270TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3271 -/

def L3271Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3271Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3271Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3271Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3271Cert : NLICert6 := mkRad2Cert L3271Lo L3271Hi L3271Cq L3271Wq

def L3271W : Fin 6 → PInt := rad2W L3271Cert

theorem L3271W_le : ∀ i, (L3271Cert.wq i).toQ ≤ (L3271W i).toQ := rad2W_le _

theorem L3271W_nonneg : ∀ i, 0 ≤ (L3271Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3271Wq i).toQ := by fin_cases i <;> norm_num [L3271Wq, QR.toQ]
  exact h

theorem L3271Shape : L3271Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3271Hlo : ∀ i, ((L3271Lo i).toQ : ℝ) ≤ ((L3271Cq i).toQ : ℝ) := by
  intro i
  have h : (L3271Lo i).toQ ≤ (L3271Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3271Hhi : ∀ i, ((L3271Cq i).toQ : ℝ) ≤ ((L3271Hi i).toQ : ℝ) := by
  intro i
  have h : (L3271Cq i).toQ ≤ (L3271Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3271Hwlo : ∀ i, ((L3271Cq i).toQ : ℝ) - ((L3271Lo i).toQ : ℝ) ≤ ((L3271Wq i).toQ : ℝ) := by
  intro i
  have h : (L3271Cq i).toQ - (L3271Lo i).toQ ≤ (L3271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3271Hwhi : ∀ i, ((L3271Hi i).toQ : ℝ) - ((L3271Cq i).toQ : ℝ) ≤ ((L3271Wq i).toQ : ℝ) := by
  intro i
  have h : (L3271Hi i).toQ - (L3271Cq i).toQ ≤ (L3271Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3271Ctx : NLCtx L3271Cert :=
  mkCtx L3271Cert L3271Hlo L3271Hhi L3271Hwlo L3271Hwhi

/-- **The packed terminal accepts `L3271`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3271Term : pCheckTerm L3271W L3271Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3271TermPos : ∀ x ∈ L3271Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3271Ctx) L3271W_le L3271W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3271Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3271Shape pshapes_len)
    L3271Shape hpos hfoldPS L3271Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3271Bank {x : Fin 6 → ℝ} (hx : x ∈ L3271Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3271TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3272 -/

def L3272Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3272Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3272Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3272Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3272Cert : NLICert6 := mkRad2Cert L3272Lo L3272Hi L3272Cq L3272Wq

def L3272W : Fin 6 → PInt := rad2W L3272Cert

theorem L3272W_le : ∀ i, (L3272Cert.wq i).toQ ≤ (L3272W i).toQ := rad2W_le _

theorem L3272W_nonneg : ∀ i, 0 ≤ (L3272Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3272Wq i).toQ := by fin_cases i <;> norm_num [L3272Wq, QR.toQ]
  exact h

theorem L3272Shape : L3272Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3272Hlo : ∀ i, ((L3272Lo i).toQ : ℝ) ≤ ((L3272Cq i).toQ : ℝ) := by
  intro i
  have h : (L3272Lo i).toQ ≤ (L3272Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3272Hhi : ∀ i, ((L3272Cq i).toQ : ℝ) ≤ ((L3272Hi i).toQ : ℝ) := by
  intro i
  have h : (L3272Cq i).toQ ≤ (L3272Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3272Hwlo : ∀ i, ((L3272Cq i).toQ : ℝ) - ((L3272Lo i).toQ : ℝ) ≤ ((L3272Wq i).toQ : ℝ) := by
  intro i
  have h : (L3272Cq i).toQ - (L3272Lo i).toQ ≤ (L3272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3272Hwhi : ∀ i, ((L3272Hi i).toQ : ℝ) - ((L3272Cq i).toQ : ℝ) ≤ ((L3272Wq i).toQ : ℝ) := by
  intro i
  have h : (L3272Hi i).toQ - (L3272Cq i).toQ ≤ (L3272Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3272Ctx : NLCtx L3272Cert :=
  mkCtx L3272Cert L3272Hlo L3272Hhi L3272Hwlo L3272Hwhi

/-- **The packed terminal accepts `L3272`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3272Term : pCheckTerm L3272W L3272Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3272TermPos : ∀ x ∈ L3272Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3272Ctx) L3272W_le L3272W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3272Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3272Shape pshapes_len)
    L3272Shape hpos hfoldPS L3272Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3272Bank {x : Fin 6 → ℝ} (hx : x ∈ L3272Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3272TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3273 -/

def L3273Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3273Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3273Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3273Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3273Cert : NLICert6 := mkRad2Cert L3273Lo L3273Hi L3273Cq L3273Wq

def L3273W : Fin 6 → PInt := rad2W L3273Cert

theorem L3273W_le : ∀ i, (L3273Cert.wq i).toQ ≤ (L3273W i).toQ := rad2W_le _

theorem L3273W_nonneg : ∀ i, 0 ≤ (L3273Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3273Wq i).toQ := by fin_cases i <;> norm_num [L3273Wq, QR.toQ]
  exact h

theorem L3273Shape : L3273Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3273Hlo : ∀ i, ((L3273Lo i).toQ : ℝ) ≤ ((L3273Cq i).toQ : ℝ) := by
  intro i
  have h : (L3273Lo i).toQ ≤ (L3273Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3273Hhi : ∀ i, ((L3273Cq i).toQ : ℝ) ≤ ((L3273Hi i).toQ : ℝ) := by
  intro i
  have h : (L3273Cq i).toQ ≤ (L3273Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3273Hwlo : ∀ i, ((L3273Cq i).toQ : ℝ) - ((L3273Lo i).toQ : ℝ) ≤ ((L3273Wq i).toQ : ℝ) := by
  intro i
  have h : (L3273Cq i).toQ - (L3273Lo i).toQ ≤ (L3273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3273Hwhi : ∀ i, ((L3273Hi i).toQ : ℝ) - ((L3273Cq i).toQ : ℝ) ≤ ((L3273Wq i).toQ : ℝ) := by
  intro i
  have h : (L3273Hi i).toQ - (L3273Cq i).toQ ≤ (L3273Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3273Ctx : NLCtx L3273Cert :=
  mkCtx L3273Cert L3273Hlo L3273Hhi L3273Hwlo L3273Hwhi

/-- **The packed terminal accepts `L3273`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3273Term : pCheckTerm L3273W L3273Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3273TermPos : ∀ x ∈ L3273Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3273Ctx) L3273W_le L3273W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3273Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3273Shape pshapes_len)
    L3273Shape hpos hfoldPS L3273Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3273Bank {x : Fin 6 → ℝ} (hx : x ∈ L3273Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3273TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3274 -/

def L3274Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3274Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3274Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3274Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3274Cert : NLICert6 := mkRad2Cert L3274Lo L3274Hi L3274Cq L3274Wq

def L3274W : Fin 6 → PInt := rad2W L3274Cert

theorem L3274W_le : ∀ i, (L3274Cert.wq i).toQ ≤ (L3274W i).toQ := rad2W_le _

theorem L3274W_nonneg : ∀ i, 0 ≤ (L3274Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3274Wq i).toQ := by fin_cases i <;> norm_num [L3274Wq, QR.toQ]
  exact h

theorem L3274Shape : L3274Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3274Hlo : ∀ i, ((L3274Lo i).toQ : ℝ) ≤ ((L3274Cq i).toQ : ℝ) := by
  intro i
  have h : (L3274Lo i).toQ ≤ (L3274Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3274Hhi : ∀ i, ((L3274Cq i).toQ : ℝ) ≤ ((L3274Hi i).toQ : ℝ) := by
  intro i
  have h : (L3274Cq i).toQ ≤ (L3274Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3274Hwlo : ∀ i, ((L3274Cq i).toQ : ℝ) - ((L3274Lo i).toQ : ℝ) ≤ ((L3274Wq i).toQ : ℝ) := by
  intro i
  have h : (L3274Cq i).toQ - (L3274Lo i).toQ ≤ (L3274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3274Hwhi : ∀ i, ((L3274Hi i).toQ : ℝ) - ((L3274Cq i).toQ : ℝ) ≤ ((L3274Wq i).toQ : ℝ) := by
  intro i
  have h : (L3274Hi i).toQ - (L3274Cq i).toQ ≤ (L3274Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3274Ctx : NLCtx L3274Cert :=
  mkCtx L3274Cert L3274Hlo L3274Hhi L3274Hwlo L3274Hwhi

/-- **The packed terminal accepts `L3274`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3274Term : pCheckTerm L3274W L3274Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3274TermPos : ∀ x ∈ L3274Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3274Ctx) L3274W_le L3274W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3274Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3274Shape pshapes_len)
    L3274Shape hpos hfoldPS L3274Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3274Bank {x : Fin 6 → ℝ} (hx : x ∈ L3274Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3274TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3275 -/

def L3275Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3275Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3275Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3275Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3275Cert : NLICert6 := mkRad2Cert L3275Lo L3275Hi L3275Cq L3275Wq

def L3275W : Fin 6 → PInt := rad2W L3275Cert

theorem L3275W_le : ∀ i, (L3275Cert.wq i).toQ ≤ (L3275W i).toQ := rad2W_le _

theorem L3275W_nonneg : ∀ i, 0 ≤ (L3275Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3275Wq i).toQ := by fin_cases i <;> norm_num [L3275Wq, QR.toQ]
  exact h

theorem L3275Shape : L3275Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3275Hlo : ∀ i, ((L3275Lo i).toQ : ℝ) ≤ ((L3275Cq i).toQ : ℝ) := by
  intro i
  have h : (L3275Lo i).toQ ≤ (L3275Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3275Hhi : ∀ i, ((L3275Cq i).toQ : ℝ) ≤ ((L3275Hi i).toQ : ℝ) := by
  intro i
  have h : (L3275Cq i).toQ ≤ (L3275Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3275Hwlo : ∀ i, ((L3275Cq i).toQ : ℝ) - ((L3275Lo i).toQ : ℝ) ≤ ((L3275Wq i).toQ : ℝ) := by
  intro i
  have h : (L3275Cq i).toQ - (L3275Lo i).toQ ≤ (L3275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3275Hwhi : ∀ i, ((L3275Hi i).toQ : ℝ) - ((L3275Cq i).toQ : ℝ) ≤ ((L3275Wq i).toQ : ℝ) := by
  intro i
  have h : (L3275Hi i).toQ - (L3275Cq i).toQ ≤ (L3275Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3275Ctx : NLCtx L3275Cert :=
  mkCtx L3275Cert L3275Hlo L3275Hhi L3275Hwlo L3275Hwhi

/-- **The packed terminal accepts `L3275`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3275Term : pCheckTerm L3275W L3275Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3275TermPos : ∀ x ∈ L3275Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3275Ctx) L3275W_le L3275W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3275Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3275Shape pshapes_len)
    L3275Shape hpos hfoldPS L3275Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3275Bank {x : Fin 6 → ℝ} (hx : x ∈ L3275Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3275TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3276 -/

def L3276Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3276Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3276Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3276Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3276Cert : NLICert6 := mkRad2Cert L3276Lo L3276Hi L3276Cq L3276Wq

def L3276W : Fin 6 → PInt := rad2W L3276Cert

theorem L3276W_le : ∀ i, (L3276Cert.wq i).toQ ≤ (L3276W i).toQ := rad2W_le _

theorem L3276W_nonneg : ∀ i, 0 ≤ (L3276Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3276Wq i).toQ := by fin_cases i <;> norm_num [L3276Wq, QR.toQ]
  exact h

theorem L3276Shape : L3276Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3276Hlo : ∀ i, ((L3276Lo i).toQ : ℝ) ≤ ((L3276Cq i).toQ : ℝ) := by
  intro i
  have h : (L3276Lo i).toQ ≤ (L3276Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3276Hhi : ∀ i, ((L3276Cq i).toQ : ℝ) ≤ ((L3276Hi i).toQ : ℝ) := by
  intro i
  have h : (L3276Cq i).toQ ≤ (L3276Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3276Hwlo : ∀ i, ((L3276Cq i).toQ : ℝ) - ((L3276Lo i).toQ : ℝ) ≤ ((L3276Wq i).toQ : ℝ) := by
  intro i
  have h : (L3276Cq i).toQ - (L3276Lo i).toQ ≤ (L3276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3276Hwhi : ∀ i, ((L3276Hi i).toQ : ℝ) - ((L3276Cq i).toQ : ℝ) ≤ ((L3276Wq i).toQ : ℝ) := by
  intro i
  have h : (L3276Hi i).toQ - (L3276Cq i).toQ ≤ (L3276Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3276Ctx : NLCtx L3276Cert :=
  mkCtx L3276Cert L3276Hlo L3276Hhi L3276Hwlo L3276Hwhi

/-- **The packed terminal accepts `L3276`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3276Term : pCheckTerm L3276W L3276Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3276TermPos : ∀ x ∈ L3276Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3276Ctx) L3276W_le L3276W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3276Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3276Shape pshapes_len)
    L3276Shape hpos hfoldPS L3276Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3276Bank {x : Fin 6 → ℝ} (hx : x ∈ L3276Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3276TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3277 -/

def L3277Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3277Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3277Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3277Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3277Cert : NLICert6 := mkRad2Cert L3277Lo L3277Hi L3277Cq L3277Wq

def L3277W : Fin 6 → PInt := rad2W L3277Cert

theorem L3277W_le : ∀ i, (L3277Cert.wq i).toQ ≤ (L3277W i).toQ := rad2W_le _

theorem L3277W_nonneg : ∀ i, 0 ≤ (L3277Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3277Wq i).toQ := by fin_cases i <;> norm_num [L3277Wq, QR.toQ]
  exact h

theorem L3277Shape : L3277Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3277Hlo : ∀ i, ((L3277Lo i).toQ : ℝ) ≤ ((L3277Cq i).toQ : ℝ) := by
  intro i
  have h : (L3277Lo i).toQ ≤ (L3277Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3277Hhi : ∀ i, ((L3277Cq i).toQ : ℝ) ≤ ((L3277Hi i).toQ : ℝ) := by
  intro i
  have h : (L3277Cq i).toQ ≤ (L3277Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3277Hwlo : ∀ i, ((L3277Cq i).toQ : ℝ) - ((L3277Lo i).toQ : ℝ) ≤ ((L3277Wq i).toQ : ℝ) := by
  intro i
  have h : (L3277Cq i).toQ - (L3277Lo i).toQ ≤ (L3277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3277Hwhi : ∀ i, ((L3277Hi i).toQ : ℝ) - ((L3277Cq i).toQ : ℝ) ≤ ((L3277Wq i).toQ : ℝ) := by
  intro i
  have h : (L3277Hi i).toQ - (L3277Cq i).toQ ≤ (L3277Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3277Ctx : NLCtx L3277Cert :=
  mkCtx L3277Cert L3277Hlo L3277Hhi L3277Hwlo L3277Hwhi

/-- **The packed terminal accepts `L3277`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3277Term : pCheckTerm L3277W L3277Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3277TermPos : ∀ x ∈ L3277Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3277Ctx) L3277W_le L3277W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3277Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3277Shape pshapes_len)
    L3277Shape hpos hfoldPS L3277Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3277Bank {x : Fin 6 → ℝ} (hx : x ∈ L3277Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3277TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3278 -/

def L3278Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3278Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3278Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3278Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3278Cert : NLICert6 := mkRad2Cert L3278Lo L3278Hi L3278Cq L3278Wq

def L3278W : Fin 6 → PInt := rad2W L3278Cert

theorem L3278W_le : ∀ i, (L3278Cert.wq i).toQ ≤ (L3278W i).toQ := rad2W_le _

theorem L3278W_nonneg : ∀ i, 0 ≤ (L3278Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3278Wq i).toQ := by fin_cases i <;> norm_num [L3278Wq, QR.toQ]
  exact h

theorem L3278Shape : L3278Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3278Hlo : ∀ i, ((L3278Lo i).toQ : ℝ) ≤ ((L3278Cq i).toQ : ℝ) := by
  intro i
  have h : (L3278Lo i).toQ ≤ (L3278Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3278Hhi : ∀ i, ((L3278Cq i).toQ : ℝ) ≤ ((L3278Hi i).toQ : ℝ) := by
  intro i
  have h : (L3278Cq i).toQ ≤ (L3278Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3278Hwlo : ∀ i, ((L3278Cq i).toQ : ℝ) - ((L3278Lo i).toQ : ℝ) ≤ ((L3278Wq i).toQ : ℝ) := by
  intro i
  have h : (L3278Cq i).toQ - (L3278Lo i).toQ ≤ (L3278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3278Hwhi : ∀ i, ((L3278Hi i).toQ : ℝ) - ((L3278Cq i).toQ : ℝ) ≤ ((L3278Wq i).toQ : ℝ) := by
  intro i
  have h : (L3278Hi i).toQ - (L3278Cq i).toQ ≤ (L3278Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3278Ctx : NLCtx L3278Cert :=
  mkCtx L3278Cert L3278Hlo L3278Hhi L3278Hwlo L3278Hwhi

/-- **The packed terminal accepts `L3278`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3278Term : pCheckTerm L3278W L3278Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3278TermPos : ∀ x ∈ L3278Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3278Ctx) L3278W_le L3278W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3278Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3278Shape pshapes_len)
    L3278Shape hpos hfoldPS L3278Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3278Bank {x : Fin 6 → ℝ} (hx : x ∈ L3278Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3278TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3279 -/

def L3279Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3279Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3279Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3279Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3279Cert : NLICert6 := mkRad2Cert L3279Lo L3279Hi L3279Cq L3279Wq

def L3279W : Fin 6 → PInt := rad2W L3279Cert

theorem L3279W_le : ∀ i, (L3279Cert.wq i).toQ ≤ (L3279W i).toQ := rad2W_le _

theorem L3279W_nonneg : ∀ i, 0 ≤ (L3279Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3279Wq i).toQ := by fin_cases i <;> norm_num [L3279Wq, QR.toQ]
  exact h

theorem L3279Shape : L3279Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3279Hlo : ∀ i, ((L3279Lo i).toQ : ℝ) ≤ ((L3279Cq i).toQ : ℝ) := by
  intro i
  have h : (L3279Lo i).toQ ≤ (L3279Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3279Hhi : ∀ i, ((L3279Cq i).toQ : ℝ) ≤ ((L3279Hi i).toQ : ℝ) := by
  intro i
  have h : (L3279Cq i).toQ ≤ (L3279Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3279Hwlo : ∀ i, ((L3279Cq i).toQ : ℝ) - ((L3279Lo i).toQ : ℝ) ≤ ((L3279Wq i).toQ : ℝ) := by
  intro i
  have h : (L3279Cq i).toQ - (L3279Lo i).toQ ≤ (L3279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3279Hwhi : ∀ i, ((L3279Hi i).toQ : ℝ) - ((L3279Cq i).toQ : ℝ) ≤ ((L3279Wq i).toQ : ℝ) := by
  intro i
  have h : (L3279Hi i).toQ - (L3279Cq i).toQ ≤ (L3279Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3279Ctx : NLCtx L3279Cert :=
  mkCtx L3279Cert L3279Hlo L3279Hhi L3279Hwlo L3279Hwhi

/-- **The packed terminal accepts `L3279`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3279Term : pCheckTerm L3279W L3279Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3279TermPos : ∀ x ∈ L3279Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3279Ctx) L3279W_le L3279W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3279Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3279Shape pshapes_len)
    L3279Shape hpos hfoldPS L3279Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3279Bank {x : Fin 6 → ℝ} (hx : x ∈ L3279Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3279TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
