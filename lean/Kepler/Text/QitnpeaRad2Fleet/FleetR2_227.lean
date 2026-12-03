/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_227 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3632 -/

def L3632Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3632Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3632Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3632Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3632Cert : NLICert6 := mkRad2Cert L3632Lo L3632Hi L3632Cq L3632Wq

def L3632W : Fin 6 → PInt := rad2W L3632Cert

theorem L3632W_le : ∀ i, (L3632Cert.wq i).toQ ≤ (L3632W i).toQ := rad2W_le _

theorem L3632W_nonneg : ∀ i, 0 ≤ (L3632Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3632Wq i).toQ := by fin_cases i <;> norm_num [L3632Wq, QR.toQ]
  exact h

theorem L3632Shape : L3632Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3632Hlo : ∀ i, ((L3632Lo i).toQ : ℝ) ≤ ((L3632Cq i).toQ : ℝ) := by
  intro i
  have h : (L3632Lo i).toQ ≤ (L3632Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3632Hhi : ∀ i, ((L3632Cq i).toQ : ℝ) ≤ ((L3632Hi i).toQ : ℝ) := by
  intro i
  have h : (L3632Cq i).toQ ≤ (L3632Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3632Hwlo : ∀ i, ((L3632Cq i).toQ : ℝ) - ((L3632Lo i).toQ : ℝ) ≤ ((L3632Wq i).toQ : ℝ) := by
  intro i
  have h : (L3632Cq i).toQ - (L3632Lo i).toQ ≤ (L3632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3632Hwhi : ∀ i, ((L3632Hi i).toQ : ℝ) - ((L3632Cq i).toQ : ℝ) ≤ ((L3632Wq i).toQ : ℝ) := by
  intro i
  have h : (L3632Hi i).toQ - (L3632Cq i).toQ ≤ (L3632Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3632Ctx : NLCtx L3632Cert :=
  mkCtx L3632Cert L3632Hlo L3632Hhi L3632Hwlo L3632Hwhi

/-- **The packed terminal accepts `L3632`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3632Term : pCheckTerm L3632W L3632Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3632TermPos : ∀ x ∈ L3632Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3632Ctx) L3632W_le L3632W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3632Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3632Shape pshapes_len)
    L3632Shape hpos hfoldPS L3632Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3632Bank {x : Fin 6 → ℝ} (hx : x ∈ L3632Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3632TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3633 -/

def L3633Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3633Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3633Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3633Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3633Cert : NLICert6 := mkRad2Cert L3633Lo L3633Hi L3633Cq L3633Wq

def L3633W : Fin 6 → PInt := rad2W L3633Cert

theorem L3633W_le : ∀ i, (L3633Cert.wq i).toQ ≤ (L3633W i).toQ := rad2W_le _

theorem L3633W_nonneg : ∀ i, 0 ≤ (L3633Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3633Wq i).toQ := by fin_cases i <;> norm_num [L3633Wq, QR.toQ]
  exact h

theorem L3633Shape : L3633Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3633Hlo : ∀ i, ((L3633Lo i).toQ : ℝ) ≤ ((L3633Cq i).toQ : ℝ) := by
  intro i
  have h : (L3633Lo i).toQ ≤ (L3633Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3633Hhi : ∀ i, ((L3633Cq i).toQ : ℝ) ≤ ((L3633Hi i).toQ : ℝ) := by
  intro i
  have h : (L3633Cq i).toQ ≤ (L3633Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3633Hwlo : ∀ i, ((L3633Cq i).toQ : ℝ) - ((L3633Lo i).toQ : ℝ) ≤ ((L3633Wq i).toQ : ℝ) := by
  intro i
  have h : (L3633Cq i).toQ - (L3633Lo i).toQ ≤ (L3633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3633Hwhi : ∀ i, ((L3633Hi i).toQ : ℝ) - ((L3633Cq i).toQ : ℝ) ≤ ((L3633Wq i).toQ : ℝ) := by
  intro i
  have h : (L3633Hi i).toQ - (L3633Cq i).toQ ≤ (L3633Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3633Ctx : NLCtx L3633Cert :=
  mkCtx L3633Cert L3633Hlo L3633Hhi L3633Hwlo L3633Hwhi

/-- **The packed terminal accepts `L3633`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3633Term : pCheckTerm L3633W L3633Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3633TermPos : ∀ x ∈ L3633Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3633Ctx) L3633W_le L3633W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3633Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3633Shape pshapes_len)
    L3633Shape hpos hfoldPS L3633Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3633Bank {x : Fin 6 → ℝ} (hx : x ∈ L3633Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3633TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3634 -/

def L3634Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3634Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3634Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3634Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3634Cert : NLICert6 := mkRad2Cert L3634Lo L3634Hi L3634Cq L3634Wq

def L3634W : Fin 6 → PInt := rad2W L3634Cert

theorem L3634W_le : ∀ i, (L3634Cert.wq i).toQ ≤ (L3634W i).toQ := rad2W_le _

theorem L3634W_nonneg : ∀ i, 0 ≤ (L3634Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3634Wq i).toQ := by fin_cases i <;> norm_num [L3634Wq, QR.toQ]
  exact h

theorem L3634Shape : L3634Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3634Hlo : ∀ i, ((L3634Lo i).toQ : ℝ) ≤ ((L3634Cq i).toQ : ℝ) := by
  intro i
  have h : (L3634Lo i).toQ ≤ (L3634Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3634Hhi : ∀ i, ((L3634Cq i).toQ : ℝ) ≤ ((L3634Hi i).toQ : ℝ) := by
  intro i
  have h : (L3634Cq i).toQ ≤ (L3634Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3634Hwlo : ∀ i, ((L3634Cq i).toQ : ℝ) - ((L3634Lo i).toQ : ℝ) ≤ ((L3634Wq i).toQ : ℝ) := by
  intro i
  have h : (L3634Cq i).toQ - (L3634Lo i).toQ ≤ (L3634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3634Hwhi : ∀ i, ((L3634Hi i).toQ : ℝ) - ((L3634Cq i).toQ : ℝ) ≤ ((L3634Wq i).toQ : ℝ) := by
  intro i
  have h : (L3634Hi i).toQ - (L3634Cq i).toQ ≤ (L3634Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3634Ctx : NLCtx L3634Cert :=
  mkCtx L3634Cert L3634Hlo L3634Hhi L3634Hwlo L3634Hwhi

/-- **The packed terminal accepts `L3634`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3634Term : pCheckTerm L3634W L3634Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3634TermPos : ∀ x ∈ L3634Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3634Ctx) L3634W_le L3634W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3634Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3634Shape pshapes_len)
    L3634Shape hpos hfoldPS L3634Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3634Bank {x : Fin 6 → ℝ} (hx : x ∈ L3634Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3634TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3635 -/

def L3635Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3635Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3635Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3635Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3635Cert : NLICert6 := mkRad2Cert L3635Lo L3635Hi L3635Cq L3635Wq

def L3635W : Fin 6 → PInt := rad2W L3635Cert

theorem L3635W_le : ∀ i, (L3635Cert.wq i).toQ ≤ (L3635W i).toQ := rad2W_le _

theorem L3635W_nonneg : ∀ i, 0 ≤ (L3635Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3635Wq i).toQ := by fin_cases i <;> norm_num [L3635Wq, QR.toQ]
  exact h

theorem L3635Shape : L3635Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3635Hlo : ∀ i, ((L3635Lo i).toQ : ℝ) ≤ ((L3635Cq i).toQ : ℝ) := by
  intro i
  have h : (L3635Lo i).toQ ≤ (L3635Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3635Hhi : ∀ i, ((L3635Cq i).toQ : ℝ) ≤ ((L3635Hi i).toQ : ℝ) := by
  intro i
  have h : (L3635Cq i).toQ ≤ (L3635Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3635Hwlo : ∀ i, ((L3635Cq i).toQ : ℝ) - ((L3635Lo i).toQ : ℝ) ≤ ((L3635Wq i).toQ : ℝ) := by
  intro i
  have h : (L3635Cq i).toQ - (L3635Lo i).toQ ≤ (L3635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3635Hwhi : ∀ i, ((L3635Hi i).toQ : ℝ) - ((L3635Cq i).toQ : ℝ) ≤ ((L3635Wq i).toQ : ℝ) := by
  intro i
  have h : (L3635Hi i).toQ - (L3635Cq i).toQ ≤ (L3635Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3635Ctx : NLCtx L3635Cert :=
  mkCtx L3635Cert L3635Hlo L3635Hhi L3635Hwlo L3635Hwhi

/-- **The packed terminal accepts `L3635`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3635Term : pCheckTerm L3635W L3635Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3635TermPos : ∀ x ∈ L3635Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3635Ctx) L3635W_le L3635W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3635Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3635Shape pshapes_len)
    L3635Shape hpos hfoldPS L3635Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3635Bank {x : Fin 6 → ℝ} (hx : x ∈ L3635Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3635TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3636 -/

def L3636Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3636Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3636Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3636Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3636Cert : NLICert6 := mkRad2Cert L3636Lo L3636Hi L3636Cq L3636Wq

def L3636W : Fin 6 → PInt := rad2W L3636Cert

theorem L3636W_le : ∀ i, (L3636Cert.wq i).toQ ≤ (L3636W i).toQ := rad2W_le _

theorem L3636W_nonneg : ∀ i, 0 ≤ (L3636Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3636Wq i).toQ := by fin_cases i <;> norm_num [L3636Wq, QR.toQ]
  exact h

theorem L3636Shape : L3636Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3636Hlo : ∀ i, ((L3636Lo i).toQ : ℝ) ≤ ((L3636Cq i).toQ : ℝ) := by
  intro i
  have h : (L3636Lo i).toQ ≤ (L3636Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3636Hhi : ∀ i, ((L3636Cq i).toQ : ℝ) ≤ ((L3636Hi i).toQ : ℝ) := by
  intro i
  have h : (L3636Cq i).toQ ≤ (L3636Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3636Hwlo : ∀ i, ((L3636Cq i).toQ : ℝ) - ((L3636Lo i).toQ : ℝ) ≤ ((L3636Wq i).toQ : ℝ) := by
  intro i
  have h : (L3636Cq i).toQ - (L3636Lo i).toQ ≤ (L3636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3636Hwhi : ∀ i, ((L3636Hi i).toQ : ℝ) - ((L3636Cq i).toQ : ℝ) ≤ ((L3636Wq i).toQ : ℝ) := by
  intro i
  have h : (L3636Hi i).toQ - (L3636Cq i).toQ ≤ (L3636Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3636Ctx : NLCtx L3636Cert :=
  mkCtx L3636Cert L3636Hlo L3636Hhi L3636Hwlo L3636Hwhi

/-- **The packed terminal accepts `L3636`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3636Term : pCheckTerm L3636W L3636Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3636TermPos : ∀ x ∈ L3636Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3636Ctx) L3636W_le L3636W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3636Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3636Shape pshapes_len)
    L3636Shape hpos hfoldPS L3636Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3636Bank {x : Fin 6 → ℝ} (hx : x ∈ L3636Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3636TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3637 -/

def L3637Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3637Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3637Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3637Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3637Cert : NLICert6 := mkRad2Cert L3637Lo L3637Hi L3637Cq L3637Wq

def L3637W : Fin 6 → PInt := rad2W L3637Cert

theorem L3637W_le : ∀ i, (L3637Cert.wq i).toQ ≤ (L3637W i).toQ := rad2W_le _

theorem L3637W_nonneg : ∀ i, 0 ≤ (L3637Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3637Wq i).toQ := by fin_cases i <;> norm_num [L3637Wq, QR.toQ]
  exact h

theorem L3637Shape : L3637Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3637Hlo : ∀ i, ((L3637Lo i).toQ : ℝ) ≤ ((L3637Cq i).toQ : ℝ) := by
  intro i
  have h : (L3637Lo i).toQ ≤ (L3637Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3637Hhi : ∀ i, ((L3637Cq i).toQ : ℝ) ≤ ((L3637Hi i).toQ : ℝ) := by
  intro i
  have h : (L3637Cq i).toQ ≤ (L3637Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3637Hwlo : ∀ i, ((L3637Cq i).toQ : ℝ) - ((L3637Lo i).toQ : ℝ) ≤ ((L3637Wq i).toQ : ℝ) := by
  intro i
  have h : (L3637Cq i).toQ - (L3637Lo i).toQ ≤ (L3637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3637Hwhi : ∀ i, ((L3637Hi i).toQ : ℝ) - ((L3637Cq i).toQ : ℝ) ≤ ((L3637Wq i).toQ : ℝ) := by
  intro i
  have h : (L3637Hi i).toQ - (L3637Cq i).toQ ≤ (L3637Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3637Ctx : NLCtx L3637Cert :=
  mkCtx L3637Cert L3637Hlo L3637Hhi L3637Hwlo L3637Hwhi

/-- **The packed terminal accepts `L3637`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3637Term : pCheckTerm L3637W L3637Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3637TermPos : ∀ x ∈ L3637Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3637Ctx) L3637W_le L3637W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3637Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3637Shape pshapes_len)
    L3637Shape hpos hfoldPS L3637Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3637Bank {x : Fin 6 → ℝ} (hx : x ∈ L3637Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3637TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3638 -/

def L3638Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3638Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3638Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3638Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3638Cert : NLICert6 := mkRad2Cert L3638Lo L3638Hi L3638Cq L3638Wq

def L3638W : Fin 6 → PInt := rad2W L3638Cert

theorem L3638W_le : ∀ i, (L3638Cert.wq i).toQ ≤ (L3638W i).toQ := rad2W_le _

theorem L3638W_nonneg : ∀ i, 0 ≤ (L3638Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3638Wq i).toQ := by fin_cases i <;> norm_num [L3638Wq, QR.toQ]
  exact h

theorem L3638Shape : L3638Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3638Hlo : ∀ i, ((L3638Lo i).toQ : ℝ) ≤ ((L3638Cq i).toQ : ℝ) := by
  intro i
  have h : (L3638Lo i).toQ ≤ (L3638Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3638Hhi : ∀ i, ((L3638Cq i).toQ : ℝ) ≤ ((L3638Hi i).toQ : ℝ) := by
  intro i
  have h : (L3638Cq i).toQ ≤ (L3638Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3638Hwlo : ∀ i, ((L3638Cq i).toQ : ℝ) - ((L3638Lo i).toQ : ℝ) ≤ ((L3638Wq i).toQ : ℝ) := by
  intro i
  have h : (L3638Cq i).toQ - (L3638Lo i).toQ ≤ (L3638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3638Hwhi : ∀ i, ((L3638Hi i).toQ : ℝ) - ((L3638Cq i).toQ : ℝ) ≤ ((L3638Wq i).toQ : ℝ) := by
  intro i
  have h : (L3638Hi i).toQ - (L3638Cq i).toQ ≤ (L3638Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3638Ctx : NLCtx L3638Cert :=
  mkCtx L3638Cert L3638Hlo L3638Hhi L3638Hwlo L3638Hwhi

/-- **The packed terminal accepts `L3638`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3638Term : pCheckTerm L3638W L3638Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3638TermPos : ∀ x ∈ L3638Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3638Ctx) L3638W_le L3638W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3638Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3638Shape pshapes_len)
    L3638Shape hpos hfoldPS L3638Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3638Bank {x : Fin 6 → ℝ} (hx : x ∈ L3638Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3638TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3639 -/

def L3639Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3639Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3639Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3639Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3639Cert : NLICert6 := mkRad2Cert L3639Lo L3639Hi L3639Cq L3639Wq

def L3639W : Fin 6 → PInt := rad2W L3639Cert

theorem L3639W_le : ∀ i, (L3639Cert.wq i).toQ ≤ (L3639W i).toQ := rad2W_le _

theorem L3639W_nonneg : ∀ i, 0 ≤ (L3639Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3639Wq i).toQ := by fin_cases i <;> norm_num [L3639Wq, QR.toQ]
  exact h

theorem L3639Shape : L3639Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3639Hlo : ∀ i, ((L3639Lo i).toQ : ℝ) ≤ ((L3639Cq i).toQ : ℝ) := by
  intro i
  have h : (L3639Lo i).toQ ≤ (L3639Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3639Hhi : ∀ i, ((L3639Cq i).toQ : ℝ) ≤ ((L3639Hi i).toQ : ℝ) := by
  intro i
  have h : (L3639Cq i).toQ ≤ (L3639Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3639Hwlo : ∀ i, ((L3639Cq i).toQ : ℝ) - ((L3639Lo i).toQ : ℝ) ≤ ((L3639Wq i).toQ : ℝ) := by
  intro i
  have h : (L3639Cq i).toQ - (L3639Lo i).toQ ≤ (L3639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3639Hwhi : ∀ i, ((L3639Hi i).toQ : ℝ) - ((L3639Cq i).toQ : ℝ) ≤ ((L3639Wq i).toQ : ℝ) := by
  intro i
  have h : (L3639Hi i).toQ - (L3639Cq i).toQ ≤ (L3639Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3639Ctx : NLCtx L3639Cert :=
  mkCtx L3639Cert L3639Hlo L3639Hhi L3639Hwlo L3639Hwhi

/-- **The packed terminal accepts `L3639`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3639Term : pCheckTerm L3639W L3639Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3639TermPos : ∀ x ∈ L3639Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3639Ctx) L3639W_le L3639W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3639Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3639Shape pshapes_len)
    L3639Shape hpos hfoldPS L3639Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3639Bank {x : Fin 6 → ℝ} (hx : x ∈ L3639Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3639TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3640 -/

def L3640Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3640Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3640Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3640Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3640Cert : NLICert6 := mkRad2Cert L3640Lo L3640Hi L3640Cq L3640Wq

def L3640W : Fin 6 → PInt := rad2W L3640Cert

theorem L3640W_le : ∀ i, (L3640Cert.wq i).toQ ≤ (L3640W i).toQ := rad2W_le _

theorem L3640W_nonneg : ∀ i, 0 ≤ (L3640Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3640Wq i).toQ := by fin_cases i <;> norm_num [L3640Wq, QR.toQ]
  exact h

theorem L3640Shape : L3640Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3640Hlo : ∀ i, ((L3640Lo i).toQ : ℝ) ≤ ((L3640Cq i).toQ : ℝ) := by
  intro i
  have h : (L3640Lo i).toQ ≤ (L3640Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3640Hhi : ∀ i, ((L3640Cq i).toQ : ℝ) ≤ ((L3640Hi i).toQ : ℝ) := by
  intro i
  have h : (L3640Cq i).toQ ≤ (L3640Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3640Hwlo : ∀ i, ((L3640Cq i).toQ : ℝ) - ((L3640Lo i).toQ : ℝ) ≤ ((L3640Wq i).toQ : ℝ) := by
  intro i
  have h : (L3640Cq i).toQ - (L3640Lo i).toQ ≤ (L3640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3640Hwhi : ∀ i, ((L3640Hi i).toQ : ℝ) - ((L3640Cq i).toQ : ℝ) ≤ ((L3640Wq i).toQ : ℝ) := by
  intro i
  have h : (L3640Hi i).toQ - (L3640Cq i).toQ ≤ (L3640Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3640Ctx : NLCtx L3640Cert :=
  mkCtx L3640Cert L3640Hlo L3640Hhi L3640Hwlo L3640Hwhi

/-- **The packed terminal accepts `L3640`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3640Term : pCheckTerm L3640W L3640Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3640TermPos : ∀ x ∈ L3640Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3640Ctx) L3640W_le L3640W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3640Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3640Shape pshapes_len)
    L3640Shape hpos hfoldPS L3640Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3640Bank {x : Fin 6 → ℝ} (hx : x ∈ L3640Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3640TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3641 -/

def L3641Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3641Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3641Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3641Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3641Cert : NLICert6 := mkRad2Cert L3641Lo L3641Hi L3641Cq L3641Wq

def L3641W : Fin 6 → PInt := rad2W L3641Cert

theorem L3641W_le : ∀ i, (L3641Cert.wq i).toQ ≤ (L3641W i).toQ := rad2W_le _

theorem L3641W_nonneg : ∀ i, 0 ≤ (L3641Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3641Wq i).toQ := by fin_cases i <;> norm_num [L3641Wq, QR.toQ]
  exact h

theorem L3641Shape : L3641Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3641Hlo : ∀ i, ((L3641Lo i).toQ : ℝ) ≤ ((L3641Cq i).toQ : ℝ) := by
  intro i
  have h : (L3641Lo i).toQ ≤ (L3641Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3641Hhi : ∀ i, ((L3641Cq i).toQ : ℝ) ≤ ((L3641Hi i).toQ : ℝ) := by
  intro i
  have h : (L3641Cq i).toQ ≤ (L3641Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3641Hwlo : ∀ i, ((L3641Cq i).toQ : ℝ) - ((L3641Lo i).toQ : ℝ) ≤ ((L3641Wq i).toQ : ℝ) := by
  intro i
  have h : (L3641Cq i).toQ - (L3641Lo i).toQ ≤ (L3641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3641Hwhi : ∀ i, ((L3641Hi i).toQ : ℝ) - ((L3641Cq i).toQ : ℝ) ≤ ((L3641Wq i).toQ : ℝ) := by
  intro i
  have h : (L3641Hi i).toQ - (L3641Cq i).toQ ≤ (L3641Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3641Ctx : NLCtx L3641Cert :=
  mkCtx L3641Cert L3641Hlo L3641Hhi L3641Hwlo L3641Hwhi

/-- **The packed terminal accepts `L3641`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3641Term : pCheckTerm L3641W L3641Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3641TermPos : ∀ x ∈ L3641Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3641Ctx) L3641W_le L3641W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3641Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3641Shape pshapes_len)
    L3641Shape hpos hfoldPS L3641Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3641Bank {x : Fin 6 → ℝ} (hx : x ∈ L3641Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3641TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3642 -/

def L3642Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3642Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3642Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3642Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3642Cert : NLICert6 := mkRad2Cert L3642Lo L3642Hi L3642Cq L3642Wq

def L3642W : Fin 6 → PInt := rad2W L3642Cert

theorem L3642W_le : ∀ i, (L3642Cert.wq i).toQ ≤ (L3642W i).toQ := rad2W_le _

theorem L3642W_nonneg : ∀ i, 0 ≤ (L3642Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3642Wq i).toQ := by fin_cases i <;> norm_num [L3642Wq, QR.toQ]
  exact h

theorem L3642Shape : L3642Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3642Hlo : ∀ i, ((L3642Lo i).toQ : ℝ) ≤ ((L3642Cq i).toQ : ℝ) := by
  intro i
  have h : (L3642Lo i).toQ ≤ (L3642Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3642Hhi : ∀ i, ((L3642Cq i).toQ : ℝ) ≤ ((L3642Hi i).toQ : ℝ) := by
  intro i
  have h : (L3642Cq i).toQ ≤ (L3642Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3642Hwlo : ∀ i, ((L3642Cq i).toQ : ℝ) - ((L3642Lo i).toQ : ℝ) ≤ ((L3642Wq i).toQ : ℝ) := by
  intro i
  have h : (L3642Cq i).toQ - (L3642Lo i).toQ ≤ (L3642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3642Hwhi : ∀ i, ((L3642Hi i).toQ : ℝ) - ((L3642Cq i).toQ : ℝ) ≤ ((L3642Wq i).toQ : ℝ) := by
  intro i
  have h : (L3642Hi i).toQ - (L3642Cq i).toQ ≤ (L3642Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3642Ctx : NLCtx L3642Cert :=
  mkCtx L3642Cert L3642Hlo L3642Hhi L3642Hwlo L3642Hwhi

/-- **The packed terminal accepts `L3642`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3642Term : pCheckTerm L3642W L3642Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3642TermPos : ∀ x ∈ L3642Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3642Ctx) L3642W_le L3642W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3642Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3642Shape pshapes_len)
    L3642Shape hpos hfoldPS L3642Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3642Bank {x : Fin 6 → ℝ} (hx : x ∈ L3642Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3642TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3643 -/

def L3643Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3643Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3643Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3643Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3643Cert : NLICert6 := mkRad2Cert L3643Lo L3643Hi L3643Cq L3643Wq

def L3643W : Fin 6 → PInt := rad2W L3643Cert

theorem L3643W_le : ∀ i, (L3643Cert.wq i).toQ ≤ (L3643W i).toQ := rad2W_le _

theorem L3643W_nonneg : ∀ i, 0 ≤ (L3643Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3643Wq i).toQ := by fin_cases i <;> norm_num [L3643Wq, QR.toQ]
  exact h

theorem L3643Shape : L3643Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3643Hlo : ∀ i, ((L3643Lo i).toQ : ℝ) ≤ ((L3643Cq i).toQ : ℝ) := by
  intro i
  have h : (L3643Lo i).toQ ≤ (L3643Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3643Hhi : ∀ i, ((L3643Cq i).toQ : ℝ) ≤ ((L3643Hi i).toQ : ℝ) := by
  intro i
  have h : (L3643Cq i).toQ ≤ (L3643Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3643Hwlo : ∀ i, ((L3643Cq i).toQ : ℝ) - ((L3643Lo i).toQ : ℝ) ≤ ((L3643Wq i).toQ : ℝ) := by
  intro i
  have h : (L3643Cq i).toQ - (L3643Lo i).toQ ≤ (L3643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3643Hwhi : ∀ i, ((L3643Hi i).toQ : ℝ) - ((L3643Cq i).toQ : ℝ) ≤ ((L3643Wq i).toQ : ℝ) := by
  intro i
  have h : (L3643Hi i).toQ - (L3643Cq i).toQ ≤ (L3643Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3643Ctx : NLCtx L3643Cert :=
  mkCtx L3643Cert L3643Hlo L3643Hhi L3643Hwlo L3643Hwhi

/-- **The packed terminal accepts `L3643`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3643Term : pCheckTerm L3643W L3643Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3643TermPos : ∀ x ∈ L3643Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3643Ctx) L3643W_le L3643W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3643Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3643Shape pshapes_len)
    L3643Shape hpos hfoldPS L3643Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3643Bank {x : Fin 6 → ℝ} (hx : x ∈ L3643Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3643TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3644 -/

def L3644Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3644Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3644Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3644Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3644Cert : NLICert6 := mkRad2Cert L3644Lo L3644Hi L3644Cq L3644Wq

def L3644W : Fin 6 → PInt := rad2W L3644Cert

theorem L3644W_le : ∀ i, (L3644Cert.wq i).toQ ≤ (L3644W i).toQ := rad2W_le _

theorem L3644W_nonneg : ∀ i, 0 ≤ (L3644Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3644Wq i).toQ := by fin_cases i <;> norm_num [L3644Wq, QR.toQ]
  exact h

theorem L3644Shape : L3644Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3644Hlo : ∀ i, ((L3644Lo i).toQ : ℝ) ≤ ((L3644Cq i).toQ : ℝ) := by
  intro i
  have h : (L3644Lo i).toQ ≤ (L3644Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3644Hhi : ∀ i, ((L3644Cq i).toQ : ℝ) ≤ ((L3644Hi i).toQ : ℝ) := by
  intro i
  have h : (L3644Cq i).toQ ≤ (L3644Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3644Hwlo : ∀ i, ((L3644Cq i).toQ : ℝ) - ((L3644Lo i).toQ : ℝ) ≤ ((L3644Wq i).toQ : ℝ) := by
  intro i
  have h : (L3644Cq i).toQ - (L3644Lo i).toQ ≤ (L3644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3644Hwhi : ∀ i, ((L3644Hi i).toQ : ℝ) - ((L3644Cq i).toQ : ℝ) ≤ ((L3644Wq i).toQ : ℝ) := by
  intro i
  have h : (L3644Hi i).toQ - (L3644Cq i).toQ ≤ (L3644Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3644Ctx : NLCtx L3644Cert :=
  mkCtx L3644Cert L3644Hlo L3644Hhi L3644Hwlo L3644Hwhi

/-- **The packed terminal accepts `L3644`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3644Term : pCheckTerm L3644W L3644Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3644TermPos : ∀ x ∈ L3644Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3644Ctx) L3644W_le L3644W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3644Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3644Shape pshapes_len)
    L3644Shape hpos hfoldPS L3644Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3644Bank {x : Fin 6 → ℝ} (hx : x ∈ L3644Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3644TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3645 -/

def L3645Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3645Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3645Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3645Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3645Cert : NLICert6 := mkRad2Cert L3645Lo L3645Hi L3645Cq L3645Wq

def L3645W : Fin 6 → PInt := rad2W L3645Cert

theorem L3645W_le : ∀ i, (L3645Cert.wq i).toQ ≤ (L3645W i).toQ := rad2W_le _

theorem L3645W_nonneg : ∀ i, 0 ≤ (L3645Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3645Wq i).toQ := by fin_cases i <;> norm_num [L3645Wq, QR.toQ]
  exact h

theorem L3645Shape : L3645Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3645Hlo : ∀ i, ((L3645Lo i).toQ : ℝ) ≤ ((L3645Cq i).toQ : ℝ) := by
  intro i
  have h : (L3645Lo i).toQ ≤ (L3645Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3645Hhi : ∀ i, ((L3645Cq i).toQ : ℝ) ≤ ((L3645Hi i).toQ : ℝ) := by
  intro i
  have h : (L3645Cq i).toQ ≤ (L3645Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3645Hwlo : ∀ i, ((L3645Cq i).toQ : ℝ) - ((L3645Lo i).toQ : ℝ) ≤ ((L3645Wq i).toQ : ℝ) := by
  intro i
  have h : (L3645Cq i).toQ - (L3645Lo i).toQ ≤ (L3645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3645Hwhi : ∀ i, ((L3645Hi i).toQ : ℝ) - ((L3645Cq i).toQ : ℝ) ≤ ((L3645Wq i).toQ : ℝ) := by
  intro i
  have h : (L3645Hi i).toQ - (L3645Cq i).toQ ≤ (L3645Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3645Ctx : NLCtx L3645Cert :=
  mkCtx L3645Cert L3645Hlo L3645Hhi L3645Hwlo L3645Hwhi

/-- **The packed terminal accepts `L3645`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3645Term : pCheckTerm L3645W L3645Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3645TermPos : ∀ x ∈ L3645Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3645Ctx) L3645W_le L3645W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3645Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3645Shape pshapes_len)
    L3645Shape hpos hfoldPS L3645Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3645Bank {x : Fin 6 → ℝ} (hx : x ∈ L3645Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3645TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3646 -/

def L3646Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3646Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3646Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3646Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3646Cert : NLICert6 := mkRad2Cert L3646Lo L3646Hi L3646Cq L3646Wq

def L3646W : Fin 6 → PInt := rad2W L3646Cert

theorem L3646W_le : ∀ i, (L3646Cert.wq i).toQ ≤ (L3646W i).toQ := rad2W_le _

theorem L3646W_nonneg : ∀ i, 0 ≤ (L3646Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3646Wq i).toQ := by fin_cases i <;> norm_num [L3646Wq, QR.toQ]
  exact h

theorem L3646Shape : L3646Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3646Hlo : ∀ i, ((L3646Lo i).toQ : ℝ) ≤ ((L3646Cq i).toQ : ℝ) := by
  intro i
  have h : (L3646Lo i).toQ ≤ (L3646Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3646Hhi : ∀ i, ((L3646Cq i).toQ : ℝ) ≤ ((L3646Hi i).toQ : ℝ) := by
  intro i
  have h : (L3646Cq i).toQ ≤ (L3646Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3646Hwlo : ∀ i, ((L3646Cq i).toQ : ℝ) - ((L3646Lo i).toQ : ℝ) ≤ ((L3646Wq i).toQ : ℝ) := by
  intro i
  have h : (L3646Cq i).toQ - (L3646Lo i).toQ ≤ (L3646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3646Hwhi : ∀ i, ((L3646Hi i).toQ : ℝ) - ((L3646Cq i).toQ : ℝ) ≤ ((L3646Wq i).toQ : ℝ) := by
  intro i
  have h : (L3646Hi i).toQ - (L3646Cq i).toQ ≤ (L3646Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3646Ctx : NLCtx L3646Cert :=
  mkCtx L3646Cert L3646Hlo L3646Hhi L3646Hwlo L3646Hwhi

/-- **The packed terminal accepts `L3646`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3646Term : pCheckTerm L3646W L3646Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3646TermPos : ∀ x ∈ L3646Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3646Ctx) L3646W_le L3646W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3646Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3646Shape pshapes_len)
    L3646Shape hpos hfoldPS L3646Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3646Bank {x : Fin 6 → ℝ} (hx : x ∈ L3646Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3646TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3647 -/

def L3647Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3647Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3647Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3647Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3647Cert : NLICert6 := mkRad2Cert L3647Lo L3647Hi L3647Cq L3647Wq

def L3647W : Fin 6 → PInt := rad2W L3647Cert

theorem L3647W_le : ∀ i, (L3647Cert.wq i).toQ ≤ (L3647W i).toQ := rad2W_le _

theorem L3647W_nonneg : ∀ i, 0 ≤ (L3647Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3647Wq i).toQ := by fin_cases i <;> norm_num [L3647Wq, QR.toQ]
  exact h

theorem L3647Shape : L3647Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3647Hlo : ∀ i, ((L3647Lo i).toQ : ℝ) ≤ ((L3647Cq i).toQ : ℝ) := by
  intro i
  have h : (L3647Lo i).toQ ≤ (L3647Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3647Hhi : ∀ i, ((L3647Cq i).toQ : ℝ) ≤ ((L3647Hi i).toQ : ℝ) := by
  intro i
  have h : (L3647Cq i).toQ ≤ (L3647Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3647Hwlo : ∀ i, ((L3647Cq i).toQ : ℝ) - ((L3647Lo i).toQ : ℝ) ≤ ((L3647Wq i).toQ : ℝ) := by
  intro i
  have h : (L3647Cq i).toQ - (L3647Lo i).toQ ≤ (L3647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3647Hwhi : ∀ i, ((L3647Hi i).toQ : ℝ) - ((L3647Cq i).toQ : ℝ) ≤ ((L3647Wq i).toQ : ℝ) := by
  intro i
  have h : (L3647Hi i).toQ - (L3647Cq i).toQ ≤ (L3647Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3647Ctx : NLCtx L3647Cert :=
  mkCtx L3647Cert L3647Hlo L3647Hhi L3647Hwlo L3647Hwhi

/-- **The packed terminal accepts `L3647`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3647Term : pCheckTerm L3647W L3647Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3647TermPos : ∀ x ∈ L3647Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3647Ctx) L3647W_le L3647W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3647Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3647Shape pshapes_len)
    L3647Shape hpos hfoldPS L3647Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3647Bank {x : Fin 6 → ℝ} (hx : x ∈ L3647Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3647TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
