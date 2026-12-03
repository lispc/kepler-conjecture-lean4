/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_115 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1840 -/

def L1840Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1840Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1840Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1840Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1840Cert : NLICert6 := mkRad2Cert L1840Lo L1840Hi L1840Cq L1840Wq

def L1840W : Fin 6 → PInt := rad2W L1840Cert

theorem L1840W_le : ∀ i, (L1840Cert.wq i).toQ ≤ (L1840W i).toQ := rad2W_le _

theorem L1840W_nonneg : ∀ i, 0 ≤ (L1840Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1840Wq i).toQ := by fin_cases i <;> norm_num [L1840Wq, QR.toQ]
  exact h

theorem L1840Shape : L1840Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1840Hlo : ∀ i, ((L1840Lo i).toQ : ℝ) ≤ ((L1840Cq i).toQ : ℝ) := by
  intro i
  have h : (L1840Lo i).toQ ≤ (L1840Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1840Hhi : ∀ i, ((L1840Cq i).toQ : ℝ) ≤ ((L1840Hi i).toQ : ℝ) := by
  intro i
  have h : (L1840Cq i).toQ ≤ (L1840Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1840Hwlo : ∀ i, ((L1840Cq i).toQ : ℝ) - ((L1840Lo i).toQ : ℝ) ≤ ((L1840Wq i).toQ : ℝ) := by
  intro i
  have h : (L1840Cq i).toQ - (L1840Lo i).toQ ≤ (L1840Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1840Hwhi : ∀ i, ((L1840Hi i).toQ : ℝ) - ((L1840Cq i).toQ : ℝ) ≤ ((L1840Wq i).toQ : ℝ) := by
  intro i
  have h : (L1840Hi i).toQ - (L1840Cq i).toQ ≤ (L1840Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1840Ctx : NLCtx L1840Cert :=
  mkCtx L1840Cert L1840Hlo L1840Hhi L1840Hwlo L1840Hwhi

/-- **The packed terminal accepts `L1840`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1840Term : pCheckTerm L1840W L1840Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1840TermPos : ∀ x ∈ L1840Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1840Ctx) L1840W_le L1840W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1840Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1840Shape pshapes_len)
    L1840Shape hpos hfoldPS L1840Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1840Bank {x : Fin 6 → ℝ} (hx : x ∈ L1840Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1840TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1841 -/

def L1841Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1841Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1841Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1841Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1841Cert : NLICert6 := mkRad2Cert L1841Lo L1841Hi L1841Cq L1841Wq

def L1841W : Fin 6 → PInt := rad2W L1841Cert

theorem L1841W_le : ∀ i, (L1841Cert.wq i).toQ ≤ (L1841W i).toQ := rad2W_le _

theorem L1841W_nonneg : ∀ i, 0 ≤ (L1841Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1841Wq i).toQ := by fin_cases i <;> norm_num [L1841Wq, QR.toQ]
  exact h

theorem L1841Shape : L1841Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1841Hlo : ∀ i, ((L1841Lo i).toQ : ℝ) ≤ ((L1841Cq i).toQ : ℝ) := by
  intro i
  have h : (L1841Lo i).toQ ≤ (L1841Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1841Hhi : ∀ i, ((L1841Cq i).toQ : ℝ) ≤ ((L1841Hi i).toQ : ℝ) := by
  intro i
  have h : (L1841Cq i).toQ ≤ (L1841Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1841Hwlo : ∀ i, ((L1841Cq i).toQ : ℝ) - ((L1841Lo i).toQ : ℝ) ≤ ((L1841Wq i).toQ : ℝ) := by
  intro i
  have h : (L1841Cq i).toQ - (L1841Lo i).toQ ≤ (L1841Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1841Hwhi : ∀ i, ((L1841Hi i).toQ : ℝ) - ((L1841Cq i).toQ : ℝ) ≤ ((L1841Wq i).toQ : ℝ) := by
  intro i
  have h : (L1841Hi i).toQ - (L1841Cq i).toQ ≤ (L1841Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1841Ctx : NLCtx L1841Cert :=
  mkCtx L1841Cert L1841Hlo L1841Hhi L1841Hwlo L1841Hwhi

/-- **The packed terminal accepts `L1841`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1841Term : pCheckTerm L1841W L1841Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1841TermPos : ∀ x ∈ L1841Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1841Ctx) L1841W_le L1841W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1841Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1841Shape pshapes_len)
    L1841Shape hpos hfoldPS L1841Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1841Bank {x : Fin 6 → ℝ} (hx : x ∈ L1841Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1841TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1842 -/

def L1842Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1842Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1842Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1842Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1842Cert : NLICert6 := mkRad2Cert L1842Lo L1842Hi L1842Cq L1842Wq

def L1842W : Fin 6 → PInt := rad2W L1842Cert

theorem L1842W_le : ∀ i, (L1842Cert.wq i).toQ ≤ (L1842W i).toQ := rad2W_le _

theorem L1842W_nonneg : ∀ i, 0 ≤ (L1842Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1842Wq i).toQ := by fin_cases i <;> norm_num [L1842Wq, QR.toQ]
  exact h

theorem L1842Shape : L1842Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1842Hlo : ∀ i, ((L1842Lo i).toQ : ℝ) ≤ ((L1842Cq i).toQ : ℝ) := by
  intro i
  have h : (L1842Lo i).toQ ≤ (L1842Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1842Hhi : ∀ i, ((L1842Cq i).toQ : ℝ) ≤ ((L1842Hi i).toQ : ℝ) := by
  intro i
  have h : (L1842Cq i).toQ ≤ (L1842Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1842Hwlo : ∀ i, ((L1842Cq i).toQ : ℝ) - ((L1842Lo i).toQ : ℝ) ≤ ((L1842Wq i).toQ : ℝ) := by
  intro i
  have h : (L1842Cq i).toQ - (L1842Lo i).toQ ≤ (L1842Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1842Hwhi : ∀ i, ((L1842Hi i).toQ : ℝ) - ((L1842Cq i).toQ : ℝ) ≤ ((L1842Wq i).toQ : ℝ) := by
  intro i
  have h : (L1842Hi i).toQ - (L1842Cq i).toQ ≤ (L1842Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1842Ctx : NLCtx L1842Cert :=
  mkCtx L1842Cert L1842Hlo L1842Hhi L1842Hwlo L1842Hwhi

/-- **The packed terminal accepts `L1842`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1842Term : pCheckTerm L1842W L1842Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1842TermPos : ∀ x ∈ L1842Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1842Ctx) L1842W_le L1842W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1842Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1842Shape pshapes_len)
    L1842Shape hpos hfoldPS L1842Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1842Bank {x : Fin 6 → ℝ} (hx : x ∈ L1842Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1842TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1843 -/

def L1843Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1843Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1843Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1843Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1843Cert : NLICert6 := mkRad2Cert L1843Lo L1843Hi L1843Cq L1843Wq

def L1843W : Fin 6 → PInt := rad2W L1843Cert

theorem L1843W_le : ∀ i, (L1843Cert.wq i).toQ ≤ (L1843W i).toQ := rad2W_le _

theorem L1843W_nonneg : ∀ i, 0 ≤ (L1843Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1843Wq i).toQ := by fin_cases i <;> norm_num [L1843Wq, QR.toQ]
  exact h

theorem L1843Shape : L1843Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1843Hlo : ∀ i, ((L1843Lo i).toQ : ℝ) ≤ ((L1843Cq i).toQ : ℝ) := by
  intro i
  have h : (L1843Lo i).toQ ≤ (L1843Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1843Hhi : ∀ i, ((L1843Cq i).toQ : ℝ) ≤ ((L1843Hi i).toQ : ℝ) := by
  intro i
  have h : (L1843Cq i).toQ ≤ (L1843Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1843Hwlo : ∀ i, ((L1843Cq i).toQ : ℝ) - ((L1843Lo i).toQ : ℝ) ≤ ((L1843Wq i).toQ : ℝ) := by
  intro i
  have h : (L1843Cq i).toQ - (L1843Lo i).toQ ≤ (L1843Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1843Hwhi : ∀ i, ((L1843Hi i).toQ : ℝ) - ((L1843Cq i).toQ : ℝ) ≤ ((L1843Wq i).toQ : ℝ) := by
  intro i
  have h : (L1843Hi i).toQ - (L1843Cq i).toQ ≤ (L1843Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1843Ctx : NLCtx L1843Cert :=
  mkCtx L1843Cert L1843Hlo L1843Hhi L1843Hwlo L1843Hwhi

/-- **The packed terminal accepts `L1843`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1843Term : pCheckTerm L1843W L1843Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1843TermPos : ∀ x ∈ L1843Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1843Ctx) L1843W_le L1843W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1843Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1843Shape pshapes_len)
    L1843Shape hpos hfoldPS L1843Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1843Bank {x : Fin 6 → ℝ} (hx : x ∈ L1843Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1843TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1844 -/

def L1844Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1844Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1844Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1844Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1844Cert : NLICert6 := mkRad2Cert L1844Lo L1844Hi L1844Cq L1844Wq

def L1844W : Fin 6 → PInt := rad2W L1844Cert

theorem L1844W_le : ∀ i, (L1844Cert.wq i).toQ ≤ (L1844W i).toQ := rad2W_le _

theorem L1844W_nonneg : ∀ i, 0 ≤ (L1844Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1844Wq i).toQ := by fin_cases i <;> norm_num [L1844Wq, QR.toQ]
  exact h

theorem L1844Shape : L1844Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1844Hlo : ∀ i, ((L1844Lo i).toQ : ℝ) ≤ ((L1844Cq i).toQ : ℝ) := by
  intro i
  have h : (L1844Lo i).toQ ≤ (L1844Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1844Hhi : ∀ i, ((L1844Cq i).toQ : ℝ) ≤ ((L1844Hi i).toQ : ℝ) := by
  intro i
  have h : (L1844Cq i).toQ ≤ (L1844Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1844Hwlo : ∀ i, ((L1844Cq i).toQ : ℝ) - ((L1844Lo i).toQ : ℝ) ≤ ((L1844Wq i).toQ : ℝ) := by
  intro i
  have h : (L1844Cq i).toQ - (L1844Lo i).toQ ≤ (L1844Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1844Hwhi : ∀ i, ((L1844Hi i).toQ : ℝ) - ((L1844Cq i).toQ : ℝ) ≤ ((L1844Wq i).toQ : ℝ) := by
  intro i
  have h : (L1844Hi i).toQ - (L1844Cq i).toQ ≤ (L1844Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1844Ctx : NLCtx L1844Cert :=
  mkCtx L1844Cert L1844Hlo L1844Hhi L1844Hwlo L1844Hwhi

/-- **The packed terminal accepts `L1844`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1844Term : pCheckTerm L1844W L1844Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1844TermPos : ∀ x ∈ L1844Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1844Ctx) L1844W_le L1844W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1844Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1844Shape pshapes_len)
    L1844Shape hpos hfoldPS L1844Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1844Bank {x : Fin 6 → ℝ} (hx : x ∈ L1844Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1844TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1845 -/

def L1845Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1845Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1845Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1845Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1845Cert : NLICert6 := mkRad2Cert L1845Lo L1845Hi L1845Cq L1845Wq

def L1845W : Fin 6 → PInt := rad2W L1845Cert

theorem L1845W_le : ∀ i, (L1845Cert.wq i).toQ ≤ (L1845W i).toQ := rad2W_le _

theorem L1845W_nonneg : ∀ i, 0 ≤ (L1845Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1845Wq i).toQ := by fin_cases i <;> norm_num [L1845Wq, QR.toQ]
  exact h

theorem L1845Shape : L1845Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1845Hlo : ∀ i, ((L1845Lo i).toQ : ℝ) ≤ ((L1845Cq i).toQ : ℝ) := by
  intro i
  have h : (L1845Lo i).toQ ≤ (L1845Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1845Hhi : ∀ i, ((L1845Cq i).toQ : ℝ) ≤ ((L1845Hi i).toQ : ℝ) := by
  intro i
  have h : (L1845Cq i).toQ ≤ (L1845Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1845Hwlo : ∀ i, ((L1845Cq i).toQ : ℝ) - ((L1845Lo i).toQ : ℝ) ≤ ((L1845Wq i).toQ : ℝ) := by
  intro i
  have h : (L1845Cq i).toQ - (L1845Lo i).toQ ≤ (L1845Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1845Hwhi : ∀ i, ((L1845Hi i).toQ : ℝ) - ((L1845Cq i).toQ : ℝ) ≤ ((L1845Wq i).toQ : ℝ) := by
  intro i
  have h : (L1845Hi i).toQ - (L1845Cq i).toQ ≤ (L1845Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1845Ctx : NLCtx L1845Cert :=
  mkCtx L1845Cert L1845Hlo L1845Hhi L1845Hwlo L1845Hwhi

/-- **The packed terminal accepts `L1845`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1845Term : pCheckTerm L1845W L1845Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1845TermPos : ∀ x ∈ L1845Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1845Ctx) L1845W_le L1845W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1845Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1845Shape pshapes_len)
    L1845Shape hpos hfoldPS L1845Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1845Bank {x : Fin 6 → ℝ} (hx : x ∈ L1845Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1845TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1846 -/

def L1846Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1846Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1846Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1846Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1846Cert : NLICert6 := mkRad2Cert L1846Lo L1846Hi L1846Cq L1846Wq

def L1846W : Fin 6 → PInt := rad2W L1846Cert

theorem L1846W_le : ∀ i, (L1846Cert.wq i).toQ ≤ (L1846W i).toQ := rad2W_le _

theorem L1846W_nonneg : ∀ i, 0 ≤ (L1846Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1846Wq i).toQ := by fin_cases i <;> norm_num [L1846Wq, QR.toQ]
  exact h

theorem L1846Shape : L1846Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1846Hlo : ∀ i, ((L1846Lo i).toQ : ℝ) ≤ ((L1846Cq i).toQ : ℝ) := by
  intro i
  have h : (L1846Lo i).toQ ≤ (L1846Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1846Hhi : ∀ i, ((L1846Cq i).toQ : ℝ) ≤ ((L1846Hi i).toQ : ℝ) := by
  intro i
  have h : (L1846Cq i).toQ ≤ (L1846Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1846Hwlo : ∀ i, ((L1846Cq i).toQ : ℝ) - ((L1846Lo i).toQ : ℝ) ≤ ((L1846Wq i).toQ : ℝ) := by
  intro i
  have h : (L1846Cq i).toQ - (L1846Lo i).toQ ≤ (L1846Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1846Hwhi : ∀ i, ((L1846Hi i).toQ : ℝ) - ((L1846Cq i).toQ : ℝ) ≤ ((L1846Wq i).toQ : ℝ) := by
  intro i
  have h : (L1846Hi i).toQ - (L1846Cq i).toQ ≤ (L1846Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1846Ctx : NLCtx L1846Cert :=
  mkCtx L1846Cert L1846Hlo L1846Hhi L1846Hwlo L1846Hwhi

/-- **The packed terminal accepts `L1846`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1846Term : pCheckTerm L1846W L1846Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1846TermPos : ∀ x ∈ L1846Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1846Ctx) L1846W_le L1846W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1846Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1846Shape pshapes_len)
    L1846Shape hpos hfoldPS L1846Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1846Bank {x : Fin 6 → ℝ} (hx : x ∈ L1846Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1846TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1847 -/

def L1847Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1847Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1847Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1847Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1847Cert : NLICert6 := mkRad2Cert L1847Lo L1847Hi L1847Cq L1847Wq

def L1847W : Fin 6 → PInt := rad2W L1847Cert

theorem L1847W_le : ∀ i, (L1847Cert.wq i).toQ ≤ (L1847W i).toQ := rad2W_le _

theorem L1847W_nonneg : ∀ i, 0 ≤ (L1847Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1847Wq i).toQ := by fin_cases i <;> norm_num [L1847Wq, QR.toQ]
  exact h

theorem L1847Shape : L1847Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1847Hlo : ∀ i, ((L1847Lo i).toQ : ℝ) ≤ ((L1847Cq i).toQ : ℝ) := by
  intro i
  have h : (L1847Lo i).toQ ≤ (L1847Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1847Hhi : ∀ i, ((L1847Cq i).toQ : ℝ) ≤ ((L1847Hi i).toQ : ℝ) := by
  intro i
  have h : (L1847Cq i).toQ ≤ (L1847Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1847Hwlo : ∀ i, ((L1847Cq i).toQ : ℝ) - ((L1847Lo i).toQ : ℝ) ≤ ((L1847Wq i).toQ : ℝ) := by
  intro i
  have h : (L1847Cq i).toQ - (L1847Lo i).toQ ≤ (L1847Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1847Hwhi : ∀ i, ((L1847Hi i).toQ : ℝ) - ((L1847Cq i).toQ : ℝ) ≤ ((L1847Wq i).toQ : ℝ) := by
  intro i
  have h : (L1847Hi i).toQ - (L1847Cq i).toQ ≤ (L1847Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1847Ctx : NLCtx L1847Cert :=
  mkCtx L1847Cert L1847Hlo L1847Hhi L1847Hwlo L1847Hwhi

/-- **The packed terminal accepts `L1847`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1847Term : pCheckTerm L1847W L1847Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1847TermPos : ∀ x ∈ L1847Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1847Ctx) L1847W_le L1847W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1847Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1847Shape pshapes_len)
    L1847Shape hpos hfoldPS L1847Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1847Bank {x : Fin 6 → ℝ} (hx : x ∈ L1847Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1847TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1848 -/

def L1848Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1848Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1848Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1848Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1848Cert : NLICert6 := mkRad2Cert L1848Lo L1848Hi L1848Cq L1848Wq

def L1848W : Fin 6 → PInt := rad2W L1848Cert

theorem L1848W_le : ∀ i, (L1848Cert.wq i).toQ ≤ (L1848W i).toQ := rad2W_le _

theorem L1848W_nonneg : ∀ i, 0 ≤ (L1848Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1848Wq i).toQ := by fin_cases i <;> norm_num [L1848Wq, QR.toQ]
  exact h

theorem L1848Shape : L1848Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1848Hlo : ∀ i, ((L1848Lo i).toQ : ℝ) ≤ ((L1848Cq i).toQ : ℝ) := by
  intro i
  have h : (L1848Lo i).toQ ≤ (L1848Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1848Hhi : ∀ i, ((L1848Cq i).toQ : ℝ) ≤ ((L1848Hi i).toQ : ℝ) := by
  intro i
  have h : (L1848Cq i).toQ ≤ (L1848Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1848Hwlo : ∀ i, ((L1848Cq i).toQ : ℝ) - ((L1848Lo i).toQ : ℝ) ≤ ((L1848Wq i).toQ : ℝ) := by
  intro i
  have h : (L1848Cq i).toQ - (L1848Lo i).toQ ≤ (L1848Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1848Hwhi : ∀ i, ((L1848Hi i).toQ : ℝ) - ((L1848Cq i).toQ : ℝ) ≤ ((L1848Wq i).toQ : ℝ) := by
  intro i
  have h : (L1848Hi i).toQ - (L1848Cq i).toQ ≤ (L1848Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1848Ctx : NLCtx L1848Cert :=
  mkCtx L1848Cert L1848Hlo L1848Hhi L1848Hwlo L1848Hwhi

/-- **The packed terminal accepts `L1848`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1848Term : pCheckTerm L1848W L1848Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1848TermPos : ∀ x ∈ L1848Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1848Ctx) L1848W_le L1848W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1848Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1848Shape pshapes_len)
    L1848Shape hpos hfoldPS L1848Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1848Bank {x : Fin 6 → ℝ} (hx : x ∈ L1848Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1848TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1849 -/

def L1849Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1849Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1849Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1849Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1849Cert : NLICert6 := mkRad2Cert L1849Lo L1849Hi L1849Cq L1849Wq

def L1849W : Fin 6 → PInt := rad2W L1849Cert

theorem L1849W_le : ∀ i, (L1849Cert.wq i).toQ ≤ (L1849W i).toQ := rad2W_le _

theorem L1849W_nonneg : ∀ i, 0 ≤ (L1849Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1849Wq i).toQ := by fin_cases i <;> norm_num [L1849Wq, QR.toQ]
  exact h

theorem L1849Shape : L1849Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1849Hlo : ∀ i, ((L1849Lo i).toQ : ℝ) ≤ ((L1849Cq i).toQ : ℝ) := by
  intro i
  have h : (L1849Lo i).toQ ≤ (L1849Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1849Hhi : ∀ i, ((L1849Cq i).toQ : ℝ) ≤ ((L1849Hi i).toQ : ℝ) := by
  intro i
  have h : (L1849Cq i).toQ ≤ (L1849Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1849Hwlo : ∀ i, ((L1849Cq i).toQ : ℝ) - ((L1849Lo i).toQ : ℝ) ≤ ((L1849Wq i).toQ : ℝ) := by
  intro i
  have h : (L1849Cq i).toQ - (L1849Lo i).toQ ≤ (L1849Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1849Hwhi : ∀ i, ((L1849Hi i).toQ : ℝ) - ((L1849Cq i).toQ : ℝ) ≤ ((L1849Wq i).toQ : ℝ) := by
  intro i
  have h : (L1849Hi i).toQ - (L1849Cq i).toQ ≤ (L1849Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1849Ctx : NLCtx L1849Cert :=
  mkCtx L1849Cert L1849Hlo L1849Hhi L1849Hwlo L1849Hwhi

/-- **The packed terminal accepts `L1849`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1849Term : pCheckTerm L1849W L1849Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1849TermPos : ∀ x ∈ L1849Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1849Ctx) L1849W_le L1849W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1849Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1849Shape pshapes_len)
    L1849Shape hpos hfoldPS L1849Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1849Bank {x : Fin 6 → ℝ} (hx : x ∈ L1849Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1849TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1850 -/

def L1850Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1850Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1850Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1850Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1850Cert : NLICert6 := mkRad2Cert L1850Lo L1850Hi L1850Cq L1850Wq

def L1850W : Fin 6 → PInt := rad2W L1850Cert

theorem L1850W_le : ∀ i, (L1850Cert.wq i).toQ ≤ (L1850W i).toQ := rad2W_le _

theorem L1850W_nonneg : ∀ i, 0 ≤ (L1850Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1850Wq i).toQ := by fin_cases i <;> norm_num [L1850Wq, QR.toQ]
  exact h

theorem L1850Shape : L1850Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1850Hlo : ∀ i, ((L1850Lo i).toQ : ℝ) ≤ ((L1850Cq i).toQ : ℝ) := by
  intro i
  have h : (L1850Lo i).toQ ≤ (L1850Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1850Hhi : ∀ i, ((L1850Cq i).toQ : ℝ) ≤ ((L1850Hi i).toQ : ℝ) := by
  intro i
  have h : (L1850Cq i).toQ ≤ (L1850Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1850Hwlo : ∀ i, ((L1850Cq i).toQ : ℝ) - ((L1850Lo i).toQ : ℝ) ≤ ((L1850Wq i).toQ : ℝ) := by
  intro i
  have h : (L1850Cq i).toQ - (L1850Lo i).toQ ≤ (L1850Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1850Hwhi : ∀ i, ((L1850Hi i).toQ : ℝ) - ((L1850Cq i).toQ : ℝ) ≤ ((L1850Wq i).toQ : ℝ) := by
  intro i
  have h : (L1850Hi i).toQ - (L1850Cq i).toQ ≤ (L1850Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1850Ctx : NLCtx L1850Cert :=
  mkCtx L1850Cert L1850Hlo L1850Hhi L1850Hwlo L1850Hwhi

/-- **The packed terminal accepts `L1850`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1850Term : pCheckTerm L1850W L1850Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1850TermPos : ∀ x ∈ L1850Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1850Ctx) L1850W_le L1850W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1850Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1850Shape pshapes_len)
    L1850Shape hpos hfoldPS L1850Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1850Bank {x : Fin 6 → ℝ} (hx : x ∈ L1850Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1850TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1851 -/

def L1851Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1851Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1851Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1851Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1851Cert : NLICert6 := mkRad2Cert L1851Lo L1851Hi L1851Cq L1851Wq

def L1851W : Fin 6 → PInt := rad2W L1851Cert

theorem L1851W_le : ∀ i, (L1851Cert.wq i).toQ ≤ (L1851W i).toQ := rad2W_le _

theorem L1851W_nonneg : ∀ i, 0 ≤ (L1851Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1851Wq i).toQ := by fin_cases i <;> norm_num [L1851Wq, QR.toQ]
  exact h

theorem L1851Shape : L1851Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1851Hlo : ∀ i, ((L1851Lo i).toQ : ℝ) ≤ ((L1851Cq i).toQ : ℝ) := by
  intro i
  have h : (L1851Lo i).toQ ≤ (L1851Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1851Hhi : ∀ i, ((L1851Cq i).toQ : ℝ) ≤ ((L1851Hi i).toQ : ℝ) := by
  intro i
  have h : (L1851Cq i).toQ ≤ (L1851Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1851Hwlo : ∀ i, ((L1851Cq i).toQ : ℝ) - ((L1851Lo i).toQ : ℝ) ≤ ((L1851Wq i).toQ : ℝ) := by
  intro i
  have h : (L1851Cq i).toQ - (L1851Lo i).toQ ≤ (L1851Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1851Hwhi : ∀ i, ((L1851Hi i).toQ : ℝ) - ((L1851Cq i).toQ : ℝ) ≤ ((L1851Wq i).toQ : ℝ) := by
  intro i
  have h : (L1851Hi i).toQ - (L1851Cq i).toQ ≤ (L1851Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1851Ctx : NLCtx L1851Cert :=
  mkCtx L1851Cert L1851Hlo L1851Hhi L1851Hwlo L1851Hwhi

/-- **The packed terminal accepts `L1851`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1851Term : pCheckTerm L1851W L1851Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1851TermPos : ∀ x ∈ L1851Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1851Ctx) L1851W_le L1851W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1851Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1851Shape pshapes_len)
    L1851Shape hpos hfoldPS L1851Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1851Bank {x : Fin 6 → ℝ} (hx : x ∈ L1851Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1851TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1852 -/

def L1852Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1852Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1852Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1852Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1852Cert : NLICert6 := mkRad2Cert L1852Lo L1852Hi L1852Cq L1852Wq

def L1852W : Fin 6 → PInt := rad2W L1852Cert

theorem L1852W_le : ∀ i, (L1852Cert.wq i).toQ ≤ (L1852W i).toQ := rad2W_le _

theorem L1852W_nonneg : ∀ i, 0 ≤ (L1852Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1852Wq i).toQ := by fin_cases i <;> norm_num [L1852Wq, QR.toQ]
  exact h

theorem L1852Shape : L1852Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1852Hlo : ∀ i, ((L1852Lo i).toQ : ℝ) ≤ ((L1852Cq i).toQ : ℝ) := by
  intro i
  have h : (L1852Lo i).toQ ≤ (L1852Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1852Hhi : ∀ i, ((L1852Cq i).toQ : ℝ) ≤ ((L1852Hi i).toQ : ℝ) := by
  intro i
  have h : (L1852Cq i).toQ ≤ (L1852Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1852Hwlo : ∀ i, ((L1852Cq i).toQ : ℝ) - ((L1852Lo i).toQ : ℝ) ≤ ((L1852Wq i).toQ : ℝ) := by
  intro i
  have h : (L1852Cq i).toQ - (L1852Lo i).toQ ≤ (L1852Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1852Hwhi : ∀ i, ((L1852Hi i).toQ : ℝ) - ((L1852Cq i).toQ : ℝ) ≤ ((L1852Wq i).toQ : ℝ) := by
  intro i
  have h : (L1852Hi i).toQ - (L1852Cq i).toQ ≤ (L1852Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1852Ctx : NLCtx L1852Cert :=
  mkCtx L1852Cert L1852Hlo L1852Hhi L1852Hwlo L1852Hwhi

/-- **The packed terminal accepts `L1852`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1852Term : pCheckTerm L1852W L1852Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1852TermPos : ∀ x ∈ L1852Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1852Ctx) L1852W_le L1852W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1852Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1852Shape pshapes_len)
    L1852Shape hpos hfoldPS L1852Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1852Bank {x : Fin 6 → ℝ} (hx : x ∈ L1852Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1852TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1853 -/

def L1853Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1853Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1853Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1853Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1853Cert : NLICert6 := mkRad2Cert L1853Lo L1853Hi L1853Cq L1853Wq

def L1853W : Fin 6 → PInt := rad2W L1853Cert

theorem L1853W_le : ∀ i, (L1853Cert.wq i).toQ ≤ (L1853W i).toQ := rad2W_le _

theorem L1853W_nonneg : ∀ i, 0 ≤ (L1853Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1853Wq i).toQ := by fin_cases i <;> norm_num [L1853Wq, QR.toQ]
  exact h

theorem L1853Shape : L1853Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1853Hlo : ∀ i, ((L1853Lo i).toQ : ℝ) ≤ ((L1853Cq i).toQ : ℝ) := by
  intro i
  have h : (L1853Lo i).toQ ≤ (L1853Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1853Hhi : ∀ i, ((L1853Cq i).toQ : ℝ) ≤ ((L1853Hi i).toQ : ℝ) := by
  intro i
  have h : (L1853Cq i).toQ ≤ (L1853Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1853Hwlo : ∀ i, ((L1853Cq i).toQ : ℝ) - ((L1853Lo i).toQ : ℝ) ≤ ((L1853Wq i).toQ : ℝ) := by
  intro i
  have h : (L1853Cq i).toQ - (L1853Lo i).toQ ≤ (L1853Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1853Hwhi : ∀ i, ((L1853Hi i).toQ : ℝ) - ((L1853Cq i).toQ : ℝ) ≤ ((L1853Wq i).toQ : ℝ) := by
  intro i
  have h : (L1853Hi i).toQ - (L1853Cq i).toQ ≤ (L1853Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1853Ctx : NLCtx L1853Cert :=
  mkCtx L1853Cert L1853Hlo L1853Hhi L1853Hwlo L1853Hwhi

/-- **The packed terminal accepts `L1853`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1853Term : pCheckTerm L1853W L1853Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1853TermPos : ∀ x ∈ L1853Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1853Ctx) L1853W_le L1853W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1853Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1853Shape pshapes_len)
    L1853Shape hpos hfoldPS L1853Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1853Bank {x : Fin 6 → ℝ} (hx : x ∈ L1853Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1853TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1854 -/

def L1854Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1854Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1854Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1854Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1854Cert : NLICert6 := mkRad2Cert L1854Lo L1854Hi L1854Cq L1854Wq

def L1854W : Fin 6 → PInt := rad2W L1854Cert

theorem L1854W_le : ∀ i, (L1854Cert.wq i).toQ ≤ (L1854W i).toQ := rad2W_le _

theorem L1854W_nonneg : ∀ i, 0 ≤ (L1854Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1854Wq i).toQ := by fin_cases i <;> norm_num [L1854Wq, QR.toQ]
  exact h

theorem L1854Shape : L1854Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1854Hlo : ∀ i, ((L1854Lo i).toQ : ℝ) ≤ ((L1854Cq i).toQ : ℝ) := by
  intro i
  have h : (L1854Lo i).toQ ≤ (L1854Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1854Hhi : ∀ i, ((L1854Cq i).toQ : ℝ) ≤ ((L1854Hi i).toQ : ℝ) := by
  intro i
  have h : (L1854Cq i).toQ ≤ (L1854Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1854Hwlo : ∀ i, ((L1854Cq i).toQ : ℝ) - ((L1854Lo i).toQ : ℝ) ≤ ((L1854Wq i).toQ : ℝ) := by
  intro i
  have h : (L1854Cq i).toQ - (L1854Lo i).toQ ≤ (L1854Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1854Hwhi : ∀ i, ((L1854Hi i).toQ : ℝ) - ((L1854Cq i).toQ : ℝ) ≤ ((L1854Wq i).toQ : ℝ) := by
  intro i
  have h : (L1854Hi i).toQ - (L1854Cq i).toQ ≤ (L1854Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1854Ctx : NLCtx L1854Cert :=
  mkCtx L1854Cert L1854Hlo L1854Hhi L1854Hwlo L1854Hwhi

/-- **The packed terminal accepts `L1854`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1854Term : pCheckTerm L1854W L1854Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1854TermPos : ∀ x ∈ L1854Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1854Ctx) L1854W_le L1854W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1854Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1854Shape pshapes_len)
    L1854Shape hpos hfoldPS L1854Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1854Bank {x : Fin 6 → ℝ} (hx : x ∈ L1854Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1854TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1855 -/

def L1855Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1855Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1855Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1855Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1855Cert : NLICert6 := mkRad2Cert L1855Lo L1855Hi L1855Cq L1855Wq

def L1855W : Fin 6 → PInt := rad2W L1855Cert

theorem L1855W_le : ∀ i, (L1855Cert.wq i).toQ ≤ (L1855W i).toQ := rad2W_le _

theorem L1855W_nonneg : ∀ i, 0 ≤ (L1855Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1855Wq i).toQ := by fin_cases i <;> norm_num [L1855Wq, QR.toQ]
  exact h

theorem L1855Shape : L1855Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1855Hlo : ∀ i, ((L1855Lo i).toQ : ℝ) ≤ ((L1855Cq i).toQ : ℝ) := by
  intro i
  have h : (L1855Lo i).toQ ≤ (L1855Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1855Hhi : ∀ i, ((L1855Cq i).toQ : ℝ) ≤ ((L1855Hi i).toQ : ℝ) := by
  intro i
  have h : (L1855Cq i).toQ ≤ (L1855Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1855Hwlo : ∀ i, ((L1855Cq i).toQ : ℝ) - ((L1855Lo i).toQ : ℝ) ≤ ((L1855Wq i).toQ : ℝ) := by
  intro i
  have h : (L1855Cq i).toQ - (L1855Lo i).toQ ≤ (L1855Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1855Hwhi : ∀ i, ((L1855Hi i).toQ : ℝ) - ((L1855Cq i).toQ : ℝ) ≤ ((L1855Wq i).toQ : ℝ) := by
  intro i
  have h : (L1855Hi i).toQ - (L1855Cq i).toQ ≤ (L1855Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1855Ctx : NLCtx L1855Cert :=
  mkCtx L1855Cert L1855Hlo L1855Hhi L1855Hwlo L1855Hwhi

/-- **The packed terminal accepts `L1855`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1855Term : pCheckTerm L1855W L1855Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1855TermPos : ∀ x ∈ L1855Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1855Ctx) L1855W_le L1855W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1855Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1855Shape pshapes_len)
    L1855Shape hpos hfoldPS L1855Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1855Bank {x : Fin 6 → ℝ} (hx : x ∈ L1855Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1855TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
