/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_102 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1632 -/

def L1632Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1632Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1632Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1632Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1632Cert : NLICert6 := mkRad2Cert L1632Lo L1632Hi L1632Cq L1632Wq

def L1632W : Fin 6 → PInt := rad2W L1632Cert

theorem L1632W_le : ∀ i, (L1632Cert.wq i).toQ ≤ (L1632W i).toQ := rad2W_le _

theorem L1632W_nonneg : ∀ i, 0 ≤ (L1632Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1632Wq i).toQ := by fin_cases i <;> norm_num [L1632Wq, QR.toQ]
  exact h

theorem L1632Shape : L1632Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1632Hlo : ∀ i, ((L1632Lo i).toQ : ℝ) ≤ ((L1632Cq i).toQ : ℝ) := by
  intro i
  have h : (L1632Lo i).toQ ≤ (L1632Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1632Hhi : ∀ i, ((L1632Cq i).toQ : ℝ) ≤ ((L1632Hi i).toQ : ℝ) := by
  intro i
  have h : (L1632Cq i).toQ ≤ (L1632Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1632Hwlo : ∀ i, ((L1632Cq i).toQ : ℝ) - ((L1632Lo i).toQ : ℝ) ≤ ((L1632Wq i).toQ : ℝ) := by
  intro i
  have h : (L1632Cq i).toQ - (L1632Lo i).toQ ≤ (L1632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1632Hwhi : ∀ i, ((L1632Hi i).toQ : ℝ) - ((L1632Cq i).toQ : ℝ) ≤ ((L1632Wq i).toQ : ℝ) := by
  intro i
  have h : (L1632Hi i).toQ - (L1632Cq i).toQ ≤ (L1632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1632Ctx : NLCtx L1632Cert :=
  mkCtx L1632Cert L1632Hlo L1632Hhi L1632Hwlo L1632Hwhi

/-- **The packed terminal accepts `L1632`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1632Term : pCheckTerm L1632W L1632Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1632TermPos : ∀ x ∈ L1632Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1632Ctx) L1632W_le L1632W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1632Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1632Shape pshapes_len)
    L1632Shape hpos hfoldPS L1632Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1632Bank {x : Fin 6 → ℝ} (hx : x ∈ L1632Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1632TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1633 -/

def L1633Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1633Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1633Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1633Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1633Cert : NLICert6 := mkRad2Cert L1633Lo L1633Hi L1633Cq L1633Wq

def L1633W : Fin 6 → PInt := rad2W L1633Cert

theorem L1633W_le : ∀ i, (L1633Cert.wq i).toQ ≤ (L1633W i).toQ := rad2W_le _

theorem L1633W_nonneg : ∀ i, 0 ≤ (L1633Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1633Wq i).toQ := by fin_cases i <;> norm_num [L1633Wq, QR.toQ]
  exact h

theorem L1633Shape : L1633Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1633Hlo : ∀ i, ((L1633Lo i).toQ : ℝ) ≤ ((L1633Cq i).toQ : ℝ) := by
  intro i
  have h : (L1633Lo i).toQ ≤ (L1633Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1633Hhi : ∀ i, ((L1633Cq i).toQ : ℝ) ≤ ((L1633Hi i).toQ : ℝ) := by
  intro i
  have h : (L1633Cq i).toQ ≤ (L1633Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1633Hwlo : ∀ i, ((L1633Cq i).toQ : ℝ) - ((L1633Lo i).toQ : ℝ) ≤ ((L1633Wq i).toQ : ℝ) := by
  intro i
  have h : (L1633Cq i).toQ - (L1633Lo i).toQ ≤ (L1633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1633Hwhi : ∀ i, ((L1633Hi i).toQ : ℝ) - ((L1633Cq i).toQ : ℝ) ≤ ((L1633Wq i).toQ : ℝ) := by
  intro i
  have h : (L1633Hi i).toQ - (L1633Cq i).toQ ≤ (L1633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1633Ctx : NLCtx L1633Cert :=
  mkCtx L1633Cert L1633Hlo L1633Hhi L1633Hwlo L1633Hwhi

/-- **The packed terminal accepts `L1633`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1633Term : pCheckTerm L1633W L1633Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1633TermPos : ∀ x ∈ L1633Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1633Ctx) L1633W_le L1633W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1633Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1633Shape pshapes_len)
    L1633Shape hpos hfoldPS L1633Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1633Bank {x : Fin 6 → ℝ} (hx : x ∈ L1633Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1633TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1634 -/

def L1634Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1634Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1634Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1634Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1634Cert : NLICert6 := mkRad2Cert L1634Lo L1634Hi L1634Cq L1634Wq

def L1634W : Fin 6 → PInt := rad2W L1634Cert

theorem L1634W_le : ∀ i, (L1634Cert.wq i).toQ ≤ (L1634W i).toQ := rad2W_le _

theorem L1634W_nonneg : ∀ i, 0 ≤ (L1634Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1634Wq i).toQ := by fin_cases i <;> norm_num [L1634Wq, QR.toQ]
  exact h

theorem L1634Shape : L1634Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1634Hlo : ∀ i, ((L1634Lo i).toQ : ℝ) ≤ ((L1634Cq i).toQ : ℝ) := by
  intro i
  have h : (L1634Lo i).toQ ≤ (L1634Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1634Hhi : ∀ i, ((L1634Cq i).toQ : ℝ) ≤ ((L1634Hi i).toQ : ℝ) := by
  intro i
  have h : (L1634Cq i).toQ ≤ (L1634Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1634Hwlo : ∀ i, ((L1634Cq i).toQ : ℝ) - ((L1634Lo i).toQ : ℝ) ≤ ((L1634Wq i).toQ : ℝ) := by
  intro i
  have h : (L1634Cq i).toQ - (L1634Lo i).toQ ≤ (L1634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1634Hwhi : ∀ i, ((L1634Hi i).toQ : ℝ) - ((L1634Cq i).toQ : ℝ) ≤ ((L1634Wq i).toQ : ℝ) := by
  intro i
  have h : (L1634Hi i).toQ - (L1634Cq i).toQ ≤ (L1634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1634Ctx : NLCtx L1634Cert :=
  mkCtx L1634Cert L1634Hlo L1634Hhi L1634Hwlo L1634Hwhi

/-- **The packed terminal accepts `L1634`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1634Term : pCheckTerm L1634W L1634Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1634TermPos : ∀ x ∈ L1634Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1634Ctx) L1634W_le L1634W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1634Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1634Shape pshapes_len)
    L1634Shape hpos hfoldPS L1634Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1634Bank {x : Fin 6 → ℝ} (hx : x ∈ L1634Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1634TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1635 -/

def L1635Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1635Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1635Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1635Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1635Cert : NLICert6 := mkRad2Cert L1635Lo L1635Hi L1635Cq L1635Wq

def L1635W : Fin 6 → PInt := rad2W L1635Cert

theorem L1635W_le : ∀ i, (L1635Cert.wq i).toQ ≤ (L1635W i).toQ := rad2W_le _

theorem L1635W_nonneg : ∀ i, 0 ≤ (L1635Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1635Wq i).toQ := by fin_cases i <;> norm_num [L1635Wq, QR.toQ]
  exact h

theorem L1635Shape : L1635Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1635Hlo : ∀ i, ((L1635Lo i).toQ : ℝ) ≤ ((L1635Cq i).toQ : ℝ) := by
  intro i
  have h : (L1635Lo i).toQ ≤ (L1635Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1635Hhi : ∀ i, ((L1635Cq i).toQ : ℝ) ≤ ((L1635Hi i).toQ : ℝ) := by
  intro i
  have h : (L1635Cq i).toQ ≤ (L1635Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1635Hwlo : ∀ i, ((L1635Cq i).toQ : ℝ) - ((L1635Lo i).toQ : ℝ) ≤ ((L1635Wq i).toQ : ℝ) := by
  intro i
  have h : (L1635Cq i).toQ - (L1635Lo i).toQ ≤ (L1635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1635Hwhi : ∀ i, ((L1635Hi i).toQ : ℝ) - ((L1635Cq i).toQ : ℝ) ≤ ((L1635Wq i).toQ : ℝ) := by
  intro i
  have h : (L1635Hi i).toQ - (L1635Cq i).toQ ≤ (L1635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1635Ctx : NLCtx L1635Cert :=
  mkCtx L1635Cert L1635Hlo L1635Hhi L1635Hwlo L1635Hwhi

/-- **The packed terminal accepts `L1635`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1635Term : pCheckTerm L1635W L1635Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1635TermPos : ∀ x ∈ L1635Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1635Ctx) L1635W_le L1635W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1635Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1635Shape pshapes_len)
    L1635Shape hpos hfoldPS L1635Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1635Bank {x : Fin 6 → ℝ} (hx : x ∈ L1635Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1635TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1636 -/

def L1636Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1636Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1636Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1636Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1636Cert : NLICert6 := mkRad2Cert L1636Lo L1636Hi L1636Cq L1636Wq

def L1636W : Fin 6 → PInt := rad2W L1636Cert

theorem L1636W_le : ∀ i, (L1636Cert.wq i).toQ ≤ (L1636W i).toQ := rad2W_le _

theorem L1636W_nonneg : ∀ i, 0 ≤ (L1636Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1636Wq i).toQ := by fin_cases i <;> norm_num [L1636Wq, QR.toQ]
  exact h

theorem L1636Shape : L1636Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1636Hlo : ∀ i, ((L1636Lo i).toQ : ℝ) ≤ ((L1636Cq i).toQ : ℝ) := by
  intro i
  have h : (L1636Lo i).toQ ≤ (L1636Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1636Hhi : ∀ i, ((L1636Cq i).toQ : ℝ) ≤ ((L1636Hi i).toQ : ℝ) := by
  intro i
  have h : (L1636Cq i).toQ ≤ (L1636Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1636Hwlo : ∀ i, ((L1636Cq i).toQ : ℝ) - ((L1636Lo i).toQ : ℝ) ≤ ((L1636Wq i).toQ : ℝ) := by
  intro i
  have h : (L1636Cq i).toQ - (L1636Lo i).toQ ≤ (L1636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1636Hwhi : ∀ i, ((L1636Hi i).toQ : ℝ) - ((L1636Cq i).toQ : ℝ) ≤ ((L1636Wq i).toQ : ℝ) := by
  intro i
  have h : (L1636Hi i).toQ - (L1636Cq i).toQ ≤ (L1636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1636Ctx : NLCtx L1636Cert :=
  mkCtx L1636Cert L1636Hlo L1636Hhi L1636Hwlo L1636Hwhi

/-- **The packed terminal accepts `L1636`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1636Term : pCheckTerm L1636W L1636Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1636TermPos : ∀ x ∈ L1636Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1636Ctx) L1636W_le L1636W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1636Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1636Shape pshapes_len)
    L1636Shape hpos hfoldPS L1636Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1636Bank {x : Fin 6 → ℝ} (hx : x ∈ L1636Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1636TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1637 -/

def L1637Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1637Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1637Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1637Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1637Cert : NLICert6 := mkRad2Cert L1637Lo L1637Hi L1637Cq L1637Wq

def L1637W : Fin 6 → PInt := rad2W L1637Cert

theorem L1637W_le : ∀ i, (L1637Cert.wq i).toQ ≤ (L1637W i).toQ := rad2W_le _

theorem L1637W_nonneg : ∀ i, 0 ≤ (L1637Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1637Wq i).toQ := by fin_cases i <;> norm_num [L1637Wq, QR.toQ]
  exact h

theorem L1637Shape : L1637Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1637Hlo : ∀ i, ((L1637Lo i).toQ : ℝ) ≤ ((L1637Cq i).toQ : ℝ) := by
  intro i
  have h : (L1637Lo i).toQ ≤ (L1637Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1637Hhi : ∀ i, ((L1637Cq i).toQ : ℝ) ≤ ((L1637Hi i).toQ : ℝ) := by
  intro i
  have h : (L1637Cq i).toQ ≤ (L1637Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1637Hwlo : ∀ i, ((L1637Cq i).toQ : ℝ) - ((L1637Lo i).toQ : ℝ) ≤ ((L1637Wq i).toQ : ℝ) := by
  intro i
  have h : (L1637Cq i).toQ - (L1637Lo i).toQ ≤ (L1637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1637Hwhi : ∀ i, ((L1637Hi i).toQ : ℝ) - ((L1637Cq i).toQ : ℝ) ≤ ((L1637Wq i).toQ : ℝ) := by
  intro i
  have h : (L1637Hi i).toQ - (L1637Cq i).toQ ≤ (L1637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1637Ctx : NLCtx L1637Cert :=
  mkCtx L1637Cert L1637Hlo L1637Hhi L1637Hwlo L1637Hwhi

/-- **The packed terminal accepts `L1637`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1637Term : pCheckTerm L1637W L1637Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1637TermPos : ∀ x ∈ L1637Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1637Ctx) L1637W_le L1637W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1637Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1637Shape pshapes_len)
    L1637Shape hpos hfoldPS L1637Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1637Bank {x : Fin 6 → ℝ} (hx : x ∈ L1637Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1637TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1638 -/

def L1638Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1638Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1638Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1638Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1638Cert : NLICert6 := mkRad2Cert L1638Lo L1638Hi L1638Cq L1638Wq

def L1638W : Fin 6 → PInt := rad2W L1638Cert

theorem L1638W_le : ∀ i, (L1638Cert.wq i).toQ ≤ (L1638W i).toQ := rad2W_le _

theorem L1638W_nonneg : ∀ i, 0 ≤ (L1638Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1638Wq i).toQ := by fin_cases i <;> norm_num [L1638Wq, QR.toQ]
  exact h

theorem L1638Shape : L1638Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1638Hlo : ∀ i, ((L1638Lo i).toQ : ℝ) ≤ ((L1638Cq i).toQ : ℝ) := by
  intro i
  have h : (L1638Lo i).toQ ≤ (L1638Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1638Hhi : ∀ i, ((L1638Cq i).toQ : ℝ) ≤ ((L1638Hi i).toQ : ℝ) := by
  intro i
  have h : (L1638Cq i).toQ ≤ (L1638Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1638Hwlo : ∀ i, ((L1638Cq i).toQ : ℝ) - ((L1638Lo i).toQ : ℝ) ≤ ((L1638Wq i).toQ : ℝ) := by
  intro i
  have h : (L1638Cq i).toQ - (L1638Lo i).toQ ≤ (L1638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1638Hwhi : ∀ i, ((L1638Hi i).toQ : ℝ) - ((L1638Cq i).toQ : ℝ) ≤ ((L1638Wq i).toQ : ℝ) := by
  intro i
  have h : (L1638Hi i).toQ - (L1638Cq i).toQ ≤ (L1638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1638Ctx : NLCtx L1638Cert :=
  mkCtx L1638Cert L1638Hlo L1638Hhi L1638Hwlo L1638Hwhi

/-- **The packed terminal accepts `L1638`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1638Term : pCheckTerm L1638W L1638Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1638TermPos : ∀ x ∈ L1638Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1638Ctx) L1638W_le L1638W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1638Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1638Shape pshapes_len)
    L1638Shape hpos hfoldPS L1638Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1638Bank {x : Fin 6 → ℝ} (hx : x ∈ L1638Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1638TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1639 -/

def L1639Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1639Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1639Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1639Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1639Cert : NLICert6 := mkRad2Cert L1639Lo L1639Hi L1639Cq L1639Wq

def L1639W : Fin 6 → PInt := rad2W L1639Cert

theorem L1639W_le : ∀ i, (L1639Cert.wq i).toQ ≤ (L1639W i).toQ := rad2W_le _

theorem L1639W_nonneg : ∀ i, 0 ≤ (L1639Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1639Wq i).toQ := by fin_cases i <;> norm_num [L1639Wq, QR.toQ]
  exact h

theorem L1639Shape : L1639Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1639Hlo : ∀ i, ((L1639Lo i).toQ : ℝ) ≤ ((L1639Cq i).toQ : ℝ) := by
  intro i
  have h : (L1639Lo i).toQ ≤ (L1639Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1639Hhi : ∀ i, ((L1639Cq i).toQ : ℝ) ≤ ((L1639Hi i).toQ : ℝ) := by
  intro i
  have h : (L1639Cq i).toQ ≤ (L1639Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1639Hwlo : ∀ i, ((L1639Cq i).toQ : ℝ) - ((L1639Lo i).toQ : ℝ) ≤ ((L1639Wq i).toQ : ℝ) := by
  intro i
  have h : (L1639Cq i).toQ - (L1639Lo i).toQ ≤ (L1639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1639Hwhi : ∀ i, ((L1639Hi i).toQ : ℝ) - ((L1639Cq i).toQ : ℝ) ≤ ((L1639Wq i).toQ : ℝ) := by
  intro i
  have h : (L1639Hi i).toQ - (L1639Cq i).toQ ≤ (L1639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1639Ctx : NLCtx L1639Cert :=
  mkCtx L1639Cert L1639Hlo L1639Hhi L1639Hwlo L1639Hwhi

/-- **The packed terminal accepts `L1639`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1639Term : pCheckTerm L1639W L1639Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1639TermPos : ∀ x ∈ L1639Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1639Ctx) L1639W_le L1639W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1639Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1639Shape pshapes_len)
    L1639Shape hpos hfoldPS L1639Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1639Bank {x : Fin 6 → ℝ} (hx : x ∈ L1639Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1639TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1640 -/

def L1640Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1640Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1640Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1640Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1640Cert : NLICert6 := mkRad2Cert L1640Lo L1640Hi L1640Cq L1640Wq

def L1640W : Fin 6 → PInt := rad2W L1640Cert

theorem L1640W_le : ∀ i, (L1640Cert.wq i).toQ ≤ (L1640W i).toQ := rad2W_le _

theorem L1640W_nonneg : ∀ i, 0 ≤ (L1640Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1640Wq i).toQ := by fin_cases i <;> norm_num [L1640Wq, QR.toQ]
  exact h

theorem L1640Shape : L1640Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1640Hlo : ∀ i, ((L1640Lo i).toQ : ℝ) ≤ ((L1640Cq i).toQ : ℝ) := by
  intro i
  have h : (L1640Lo i).toQ ≤ (L1640Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1640Hhi : ∀ i, ((L1640Cq i).toQ : ℝ) ≤ ((L1640Hi i).toQ : ℝ) := by
  intro i
  have h : (L1640Cq i).toQ ≤ (L1640Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1640Hwlo : ∀ i, ((L1640Cq i).toQ : ℝ) - ((L1640Lo i).toQ : ℝ) ≤ ((L1640Wq i).toQ : ℝ) := by
  intro i
  have h : (L1640Cq i).toQ - (L1640Lo i).toQ ≤ (L1640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1640Hwhi : ∀ i, ((L1640Hi i).toQ : ℝ) - ((L1640Cq i).toQ : ℝ) ≤ ((L1640Wq i).toQ : ℝ) := by
  intro i
  have h : (L1640Hi i).toQ - (L1640Cq i).toQ ≤ (L1640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1640Ctx : NLCtx L1640Cert :=
  mkCtx L1640Cert L1640Hlo L1640Hhi L1640Hwlo L1640Hwhi

/-- **The packed terminal accepts `L1640`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1640Term : pCheckTerm L1640W L1640Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1640TermPos : ∀ x ∈ L1640Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1640Ctx) L1640W_le L1640W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1640Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1640Shape pshapes_len)
    L1640Shape hpos hfoldPS L1640Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1640Bank {x : Fin 6 → ℝ} (hx : x ∈ L1640Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1640TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1641 -/

def L1641Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1641Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1641Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1641Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1641Cert : NLICert6 := mkRad2Cert L1641Lo L1641Hi L1641Cq L1641Wq

def L1641W : Fin 6 → PInt := rad2W L1641Cert

theorem L1641W_le : ∀ i, (L1641Cert.wq i).toQ ≤ (L1641W i).toQ := rad2W_le _

theorem L1641W_nonneg : ∀ i, 0 ≤ (L1641Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1641Wq i).toQ := by fin_cases i <;> norm_num [L1641Wq, QR.toQ]
  exact h

theorem L1641Shape : L1641Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1641Hlo : ∀ i, ((L1641Lo i).toQ : ℝ) ≤ ((L1641Cq i).toQ : ℝ) := by
  intro i
  have h : (L1641Lo i).toQ ≤ (L1641Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1641Hhi : ∀ i, ((L1641Cq i).toQ : ℝ) ≤ ((L1641Hi i).toQ : ℝ) := by
  intro i
  have h : (L1641Cq i).toQ ≤ (L1641Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1641Hwlo : ∀ i, ((L1641Cq i).toQ : ℝ) - ((L1641Lo i).toQ : ℝ) ≤ ((L1641Wq i).toQ : ℝ) := by
  intro i
  have h : (L1641Cq i).toQ - (L1641Lo i).toQ ≤ (L1641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1641Hwhi : ∀ i, ((L1641Hi i).toQ : ℝ) - ((L1641Cq i).toQ : ℝ) ≤ ((L1641Wq i).toQ : ℝ) := by
  intro i
  have h : (L1641Hi i).toQ - (L1641Cq i).toQ ≤ (L1641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1641Ctx : NLCtx L1641Cert :=
  mkCtx L1641Cert L1641Hlo L1641Hhi L1641Hwlo L1641Hwhi

/-- **The packed terminal accepts `L1641`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1641Term : pCheckTerm L1641W L1641Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1641TermPos : ∀ x ∈ L1641Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1641Ctx) L1641W_le L1641W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1641Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1641Shape pshapes_len)
    L1641Shape hpos hfoldPS L1641Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1641Bank {x : Fin 6 → ℝ} (hx : x ∈ L1641Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1641TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1642 -/

def L1642Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1642Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1642Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1642Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1642Cert : NLICert6 := mkRad2Cert L1642Lo L1642Hi L1642Cq L1642Wq

def L1642W : Fin 6 → PInt := rad2W L1642Cert

theorem L1642W_le : ∀ i, (L1642Cert.wq i).toQ ≤ (L1642W i).toQ := rad2W_le _

theorem L1642W_nonneg : ∀ i, 0 ≤ (L1642Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1642Wq i).toQ := by fin_cases i <;> norm_num [L1642Wq, QR.toQ]
  exact h

theorem L1642Shape : L1642Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1642Hlo : ∀ i, ((L1642Lo i).toQ : ℝ) ≤ ((L1642Cq i).toQ : ℝ) := by
  intro i
  have h : (L1642Lo i).toQ ≤ (L1642Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1642Hhi : ∀ i, ((L1642Cq i).toQ : ℝ) ≤ ((L1642Hi i).toQ : ℝ) := by
  intro i
  have h : (L1642Cq i).toQ ≤ (L1642Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1642Hwlo : ∀ i, ((L1642Cq i).toQ : ℝ) - ((L1642Lo i).toQ : ℝ) ≤ ((L1642Wq i).toQ : ℝ) := by
  intro i
  have h : (L1642Cq i).toQ - (L1642Lo i).toQ ≤ (L1642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1642Hwhi : ∀ i, ((L1642Hi i).toQ : ℝ) - ((L1642Cq i).toQ : ℝ) ≤ ((L1642Wq i).toQ : ℝ) := by
  intro i
  have h : (L1642Hi i).toQ - (L1642Cq i).toQ ≤ (L1642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1642Ctx : NLCtx L1642Cert :=
  mkCtx L1642Cert L1642Hlo L1642Hhi L1642Hwlo L1642Hwhi

/-- **The packed terminal accepts `L1642`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1642Term : pCheckTerm L1642W L1642Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1642TermPos : ∀ x ∈ L1642Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1642Ctx) L1642W_le L1642W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1642Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1642Shape pshapes_len)
    L1642Shape hpos hfoldPS L1642Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1642Bank {x : Fin 6 → ℝ} (hx : x ∈ L1642Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1642TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1643 -/

def L1643Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1643Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1643Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1643Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1643Cert : NLICert6 := mkRad2Cert L1643Lo L1643Hi L1643Cq L1643Wq

def L1643W : Fin 6 → PInt := rad2W L1643Cert

theorem L1643W_le : ∀ i, (L1643Cert.wq i).toQ ≤ (L1643W i).toQ := rad2W_le _

theorem L1643W_nonneg : ∀ i, 0 ≤ (L1643Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1643Wq i).toQ := by fin_cases i <;> norm_num [L1643Wq, QR.toQ]
  exact h

theorem L1643Shape : L1643Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1643Hlo : ∀ i, ((L1643Lo i).toQ : ℝ) ≤ ((L1643Cq i).toQ : ℝ) := by
  intro i
  have h : (L1643Lo i).toQ ≤ (L1643Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1643Hhi : ∀ i, ((L1643Cq i).toQ : ℝ) ≤ ((L1643Hi i).toQ : ℝ) := by
  intro i
  have h : (L1643Cq i).toQ ≤ (L1643Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1643Hwlo : ∀ i, ((L1643Cq i).toQ : ℝ) - ((L1643Lo i).toQ : ℝ) ≤ ((L1643Wq i).toQ : ℝ) := by
  intro i
  have h : (L1643Cq i).toQ - (L1643Lo i).toQ ≤ (L1643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1643Hwhi : ∀ i, ((L1643Hi i).toQ : ℝ) - ((L1643Cq i).toQ : ℝ) ≤ ((L1643Wq i).toQ : ℝ) := by
  intro i
  have h : (L1643Hi i).toQ - (L1643Cq i).toQ ≤ (L1643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1643Ctx : NLCtx L1643Cert :=
  mkCtx L1643Cert L1643Hlo L1643Hhi L1643Hwlo L1643Hwhi

/-- **The packed terminal accepts `L1643`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1643Term : pCheckTerm L1643W L1643Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1643TermPos : ∀ x ∈ L1643Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1643Ctx) L1643W_le L1643W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1643Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1643Shape pshapes_len)
    L1643Shape hpos hfoldPS L1643Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1643Bank {x : Fin 6 → ℝ} (hx : x ∈ L1643Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1643TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1644 -/

def L1644Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1644Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1644Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1644Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1644Cert : NLICert6 := mkRad2Cert L1644Lo L1644Hi L1644Cq L1644Wq

def L1644W : Fin 6 → PInt := rad2W L1644Cert

theorem L1644W_le : ∀ i, (L1644Cert.wq i).toQ ≤ (L1644W i).toQ := rad2W_le _

theorem L1644W_nonneg : ∀ i, 0 ≤ (L1644Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1644Wq i).toQ := by fin_cases i <;> norm_num [L1644Wq, QR.toQ]
  exact h

theorem L1644Shape : L1644Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1644Hlo : ∀ i, ((L1644Lo i).toQ : ℝ) ≤ ((L1644Cq i).toQ : ℝ) := by
  intro i
  have h : (L1644Lo i).toQ ≤ (L1644Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1644Hhi : ∀ i, ((L1644Cq i).toQ : ℝ) ≤ ((L1644Hi i).toQ : ℝ) := by
  intro i
  have h : (L1644Cq i).toQ ≤ (L1644Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1644Hwlo : ∀ i, ((L1644Cq i).toQ : ℝ) - ((L1644Lo i).toQ : ℝ) ≤ ((L1644Wq i).toQ : ℝ) := by
  intro i
  have h : (L1644Cq i).toQ - (L1644Lo i).toQ ≤ (L1644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1644Hwhi : ∀ i, ((L1644Hi i).toQ : ℝ) - ((L1644Cq i).toQ : ℝ) ≤ ((L1644Wq i).toQ : ℝ) := by
  intro i
  have h : (L1644Hi i).toQ - (L1644Cq i).toQ ≤ (L1644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1644Ctx : NLCtx L1644Cert :=
  mkCtx L1644Cert L1644Hlo L1644Hhi L1644Hwlo L1644Hwhi

/-- **The packed terminal accepts `L1644`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1644Term : pCheckTerm L1644W L1644Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1644TermPos : ∀ x ∈ L1644Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1644Ctx) L1644W_le L1644W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1644Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1644Shape pshapes_len)
    L1644Shape hpos hfoldPS L1644Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1644Bank {x : Fin 6 → ℝ} (hx : x ∈ L1644Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1644TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1645 -/

def L1645Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1645Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1645Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1645Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1645Cert : NLICert6 := mkRad2Cert L1645Lo L1645Hi L1645Cq L1645Wq

def L1645W : Fin 6 → PInt := rad2W L1645Cert

theorem L1645W_le : ∀ i, (L1645Cert.wq i).toQ ≤ (L1645W i).toQ := rad2W_le _

theorem L1645W_nonneg : ∀ i, 0 ≤ (L1645Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1645Wq i).toQ := by fin_cases i <;> norm_num [L1645Wq, QR.toQ]
  exact h

theorem L1645Shape : L1645Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1645Hlo : ∀ i, ((L1645Lo i).toQ : ℝ) ≤ ((L1645Cq i).toQ : ℝ) := by
  intro i
  have h : (L1645Lo i).toQ ≤ (L1645Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1645Hhi : ∀ i, ((L1645Cq i).toQ : ℝ) ≤ ((L1645Hi i).toQ : ℝ) := by
  intro i
  have h : (L1645Cq i).toQ ≤ (L1645Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1645Hwlo : ∀ i, ((L1645Cq i).toQ : ℝ) - ((L1645Lo i).toQ : ℝ) ≤ ((L1645Wq i).toQ : ℝ) := by
  intro i
  have h : (L1645Cq i).toQ - (L1645Lo i).toQ ≤ (L1645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1645Hwhi : ∀ i, ((L1645Hi i).toQ : ℝ) - ((L1645Cq i).toQ : ℝ) ≤ ((L1645Wq i).toQ : ℝ) := by
  intro i
  have h : (L1645Hi i).toQ - (L1645Cq i).toQ ≤ (L1645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1645Ctx : NLCtx L1645Cert :=
  mkCtx L1645Cert L1645Hlo L1645Hhi L1645Hwlo L1645Hwhi

/-- **The packed terminal accepts `L1645`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1645Term : pCheckTerm L1645W L1645Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1645TermPos : ∀ x ∈ L1645Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1645Ctx) L1645W_le L1645W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1645Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1645Shape pshapes_len)
    L1645Shape hpos hfoldPS L1645Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1645Bank {x : Fin 6 → ℝ} (hx : x ∈ L1645Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1645TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1646 -/

def L1646Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1646Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1646Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1646Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1646Cert : NLICert6 := mkRad2Cert L1646Lo L1646Hi L1646Cq L1646Wq

def L1646W : Fin 6 → PInt := rad2W L1646Cert

theorem L1646W_le : ∀ i, (L1646Cert.wq i).toQ ≤ (L1646W i).toQ := rad2W_le _

theorem L1646W_nonneg : ∀ i, 0 ≤ (L1646Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1646Wq i).toQ := by fin_cases i <;> norm_num [L1646Wq, QR.toQ]
  exact h

theorem L1646Shape : L1646Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1646Hlo : ∀ i, ((L1646Lo i).toQ : ℝ) ≤ ((L1646Cq i).toQ : ℝ) := by
  intro i
  have h : (L1646Lo i).toQ ≤ (L1646Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1646Hhi : ∀ i, ((L1646Cq i).toQ : ℝ) ≤ ((L1646Hi i).toQ : ℝ) := by
  intro i
  have h : (L1646Cq i).toQ ≤ (L1646Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1646Hwlo : ∀ i, ((L1646Cq i).toQ : ℝ) - ((L1646Lo i).toQ : ℝ) ≤ ((L1646Wq i).toQ : ℝ) := by
  intro i
  have h : (L1646Cq i).toQ - (L1646Lo i).toQ ≤ (L1646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1646Hwhi : ∀ i, ((L1646Hi i).toQ : ℝ) - ((L1646Cq i).toQ : ℝ) ≤ ((L1646Wq i).toQ : ℝ) := by
  intro i
  have h : (L1646Hi i).toQ - (L1646Cq i).toQ ≤ (L1646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1646Ctx : NLCtx L1646Cert :=
  mkCtx L1646Cert L1646Hlo L1646Hhi L1646Hwlo L1646Hwhi

/-- **The packed terminal accepts `L1646`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1646Term : pCheckTerm L1646W L1646Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1646TermPos : ∀ x ∈ L1646Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1646Ctx) L1646W_le L1646W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1646Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1646Shape pshapes_len)
    L1646Shape hpos hfoldPS L1646Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1646Bank {x : Fin 6 → ℝ} (hx : x ∈ L1646Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1646TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1647 -/

def L1647Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1647Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1647Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1647Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1647Cert : NLICert6 := mkRad2Cert L1647Lo L1647Hi L1647Cq L1647Wq

def L1647W : Fin 6 → PInt := rad2W L1647Cert

theorem L1647W_le : ∀ i, (L1647Cert.wq i).toQ ≤ (L1647W i).toQ := rad2W_le _

theorem L1647W_nonneg : ∀ i, 0 ≤ (L1647Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1647Wq i).toQ := by fin_cases i <;> norm_num [L1647Wq, QR.toQ]
  exact h

theorem L1647Shape : L1647Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1647Hlo : ∀ i, ((L1647Lo i).toQ : ℝ) ≤ ((L1647Cq i).toQ : ℝ) := by
  intro i
  have h : (L1647Lo i).toQ ≤ (L1647Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1647Hhi : ∀ i, ((L1647Cq i).toQ : ℝ) ≤ ((L1647Hi i).toQ : ℝ) := by
  intro i
  have h : (L1647Cq i).toQ ≤ (L1647Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1647Hwlo : ∀ i, ((L1647Cq i).toQ : ℝ) - ((L1647Lo i).toQ : ℝ) ≤ ((L1647Wq i).toQ : ℝ) := by
  intro i
  have h : (L1647Cq i).toQ - (L1647Lo i).toQ ≤ (L1647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1647Hwhi : ∀ i, ((L1647Hi i).toQ : ℝ) - ((L1647Cq i).toQ : ℝ) ≤ ((L1647Wq i).toQ : ℝ) := by
  intro i
  have h : (L1647Hi i).toQ - (L1647Cq i).toQ ≤ (L1647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1647Ctx : NLCtx L1647Cert :=
  mkCtx L1647Cert L1647Hlo L1647Hhi L1647Hwlo L1647Hwhi

/-- **The packed terminal accepts `L1647`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1647Term : pCheckTerm L1647W L1647Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1647TermPos : ∀ x ∈ L1647Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1647Ctx) L1647W_le L1647W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1647Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1647Shape pshapes_len)
    L1647Shape hpos hfoldPS L1647Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1647Bank {x : Fin 6 → ℝ} (hx : x ∈ L1647Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1647TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
