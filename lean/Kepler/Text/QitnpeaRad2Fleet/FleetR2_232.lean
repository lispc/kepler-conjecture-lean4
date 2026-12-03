/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_232 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3712 -/

def L3712Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3712Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3712Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3712Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3712Cert : NLICert6 := mkRad2Cert L3712Lo L3712Hi L3712Cq L3712Wq

def L3712W : Fin 6 → PInt := rad2W L3712Cert

theorem L3712W_le : ∀ i, (L3712Cert.wq i).toQ ≤ (L3712W i).toQ := rad2W_le _

theorem L3712W_nonneg : ∀ i, 0 ≤ (L3712Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3712Wq i).toQ := by fin_cases i <;> norm_num [L3712Wq, QR.toQ]
  exact h

theorem L3712Shape : L3712Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3712Hlo : ∀ i, ((L3712Lo i).toQ : ℝ) ≤ ((L3712Cq i).toQ : ℝ) := by
  intro i
  have h : (L3712Lo i).toQ ≤ (L3712Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3712Hhi : ∀ i, ((L3712Cq i).toQ : ℝ) ≤ ((L3712Hi i).toQ : ℝ) := by
  intro i
  have h : (L3712Cq i).toQ ≤ (L3712Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3712Hwlo : ∀ i, ((L3712Cq i).toQ : ℝ) - ((L3712Lo i).toQ : ℝ) ≤ ((L3712Wq i).toQ : ℝ) := by
  intro i
  have h : (L3712Cq i).toQ - (L3712Lo i).toQ ≤ (L3712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3712Hwhi : ∀ i, ((L3712Hi i).toQ : ℝ) - ((L3712Cq i).toQ : ℝ) ≤ ((L3712Wq i).toQ : ℝ) := by
  intro i
  have h : (L3712Hi i).toQ - (L3712Cq i).toQ ≤ (L3712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3712Ctx : NLCtx L3712Cert :=
  mkCtx L3712Cert L3712Hlo L3712Hhi L3712Hwlo L3712Hwhi

/-- **The packed terminal accepts `L3712`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3712Term : pCheckTerm L3712W L3712Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3712TermPos : ∀ x ∈ L3712Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3712Ctx) L3712W_le L3712W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3712Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3712Shape pshapes_len)
    L3712Shape hpos hfoldPS L3712Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3712Bank {x : Fin 6 → ℝ} (hx : x ∈ L3712Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3712TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3713 -/

def L3713Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3713Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3713Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3713Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3713Cert : NLICert6 := mkRad2Cert L3713Lo L3713Hi L3713Cq L3713Wq

def L3713W : Fin 6 → PInt := rad2W L3713Cert

theorem L3713W_le : ∀ i, (L3713Cert.wq i).toQ ≤ (L3713W i).toQ := rad2W_le _

theorem L3713W_nonneg : ∀ i, 0 ≤ (L3713Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3713Wq i).toQ := by fin_cases i <;> norm_num [L3713Wq, QR.toQ]
  exact h

theorem L3713Shape : L3713Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3713Hlo : ∀ i, ((L3713Lo i).toQ : ℝ) ≤ ((L3713Cq i).toQ : ℝ) := by
  intro i
  have h : (L3713Lo i).toQ ≤ (L3713Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3713Hhi : ∀ i, ((L3713Cq i).toQ : ℝ) ≤ ((L3713Hi i).toQ : ℝ) := by
  intro i
  have h : (L3713Cq i).toQ ≤ (L3713Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3713Hwlo : ∀ i, ((L3713Cq i).toQ : ℝ) - ((L3713Lo i).toQ : ℝ) ≤ ((L3713Wq i).toQ : ℝ) := by
  intro i
  have h : (L3713Cq i).toQ - (L3713Lo i).toQ ≤ (L3713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3713Hwhi : ∀ i, ((L3713Hi i).toQ : ℝ) - ((L3713Cq i).toQ : ℝ) ≤ ((L3713Wq i).toQ : ℝ) := by
  intro i
  have h : (L3713Hi i).toQ - (L3713Cq i).toQ ≤ (L3713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3713Ctx : NLCtx L3713Cert :=
  mkCtx L3713Cert L3713Hlo L3713Hhi L3713Hwlo L3713Hwhi

/-- **The packed terminal accepts `L3713`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3713Term : pCheckTerm L3713W L3713Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3713TermPos : ∀ x ∈ L3713Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3713Ctx) L3713W_le L3713W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3713Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3713Shape pshapes_len)
    L3713Shape hpos hfoldPS L3713Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3713Bank {x : Fin 6 → ℝ} (hx : x ∈ L3713Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3713TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3714 -/

def L3714Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3714Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3714Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3714Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3714Cert : NLICert6 := mkRad2Cert L3714Lo L3714Hi L3714Cq L3714Wq

def L3714W : Fin 6 → PInt := rad2W L3714Cert

theorem L3714W_le : ∀ i, (L3714Cert.wq i).toQ ≤ (L3714W i).toQ := rad2W_le _

theorem L3714W_nonneg : ∀ i, 0 ≤ (L3714Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3714Wq i).toQ := by fin_cases i <;> norm_num [L3714Wq, QR.toQ]
  exact h

theorem L3714Shape : L3714Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3714Hlo : ∀ i, ((L3714Lo i).toQ : ℝ) ≤ ((L3714Cq i).toQ : ℝ) := by
  intro i
  have h : (L3714Lo i).toQ ≤ (L3714Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3714Hhi : ∀ i, ((L3714Cq i).toQ : ℝ) ≤ ((L3714Hi i).toQ : ℝ) := by
  intro i
  have h : (L3714Cq i).toQ ≤ (L3714Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3714Hwlo : ∀ i, ((L3714Cq i).toQ : ℝ) - ((L3714Lo i).toQ : ℝ) ≤ ((L3714Wq i).toQ : ℝ) := by
  intro i
  have h : (L3714Cq i).toQ - (L3714Lo i).toQ ≤ (L3714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3714Hwhi : ∀ i, ((L3714Hi i).toQ : ℝ) - ((L3714Cq i).toQ : ℝ) ≤ ((L3714Wq i).toQ : ℝ) := by
  intro i
  have h : (L3714Hi i).toQ - (L3714Cq i).toQ ≤ (L3714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3714Ctx : NLCtx L3714Cert :=
  mkCtx L3714Cert L3714Hlo L3714Hhi L3714Hwlo L3714Hwhi

/-- **The packed terminal accepts `L3714`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3714Term : pCheckTerm L3714W L3714Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3714TermPos : ∀ x ∈ L3714Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3714Ctx) L3714W_le L3714W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3714Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3714Shape pshapes_len)
    L3714Shape hpos hfoldPS L3714Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3714Bank {x : Fin 6 → ℝ} (hx : x ∈ L3714Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3714TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3715 -/

def L3715Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3715Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3715Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3715Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3715Cert : NLICert6 := mkRad2Cert L3715Lo L3715Hi L3715Cq L3715Wq

def L3715W : Fin 6 → PInt := rad2W L3715Cert

theorem L3715W_le : ∀ i, (L3715Cert.wq i).toQ ≤ (L3715W i).toQ := rad2W_le _

theorem L3715W_nonneg : ∀ i, 0 ≤ (L3715Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3715Wq i).toQ := by fin_cases i <;> norm_num [L3715Wq, QR.toQ]
  exact h

theorem L3715Shape : L3715Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3715Hlo : ∀ i, ((L3715Lo i).toQ : ℝ) ≤ ((L3715Cq i).toQ : ℝ) := by
  intro i
  have h : (L3715Lo i).toQ ≤ (L3715Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3715Hhi : ∀ i, ((L3715Cq i).toQ : ℝ) ≤ ((L3715Hi i).toQ : ℝ) := by
  intro i
  have h : (L3715Cq i).toQ ≤ (L3715Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3715Hwlo : ∀ i, ((L3715Cq i).toQ : ℝ) - ((L3715Lo i).toQ : ℝ) ≤ ((L3715Wq i).toQ : ℝ) := by
  intro i
  have h : (L3715Cq i).toQ - (L3715Lo i).toQ ≤ (L3715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3715Hwhi : ∀ i, ((L3715Hi i).toQ : ℝ) - ((L3715Cq i).toQ : ℝ) ≤ ((L3715Wq i).toQ : ℝ) := by
  intro i
  have h : (L3715Hi i).toQ - (L3715Cq i).toQ ≤ (L3715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3715Ctx : NLCtx L3715Cert :=
  mkCtx L3715Cert L3715Hlo L3715Hhi L3715Hwlo L3715Hwhi

/-- **The packed terminal accepts `L3715`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3715Term : pCheckTerm L3715W L3715Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3715TermPos : ∀ x ∈ L3715Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3715Ctx) L3715W_le L3715W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3715Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3715Shape pshapes_len)
    L3715Shape hpos hfoldPS L3715Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3715Bank {x : Fin 6 → ℝ} (hx : x ∈ L3715Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3715TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3716 -/

def L3716Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3716Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3716Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3716Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3716Cert : NLICert6 := mkRad2Cert L3716Lo L3716Hi L3716Cq L3716Wq

def L3716W : Fin 6 → PInt := rad2W L3716Cert

theorem L3716W_le : ∀ i, (L3716Cert.wq i).toQ ≤ (L3716W i).toQ := rad2W_le _

theorem L3716W_nonneg : ∀ i, 0 ≤ (L3716Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3716Wq i).toQ := by fin_cases i <;> norm_num [L3716Wq, QR.toQ]
  exact h

theorem L3716Shape : L3716Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3716Hlo : ∀ i, ((L3716Lo i).toQ : ℝ) ≤ ((L3716Cq i).toQ : ℝ) := by
  intro i
  have h : (L3716Lo i).toQ ≤ (L3716Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3716Hhi : ∀ i, ((L3716Cq i).toQ : ℝ) ≤ ((L3716Hi i).toQ : ℝ) := by
  intro i
  have h : (L3716Cq i).toQ ≤ (L3716Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3716Hwlo : ∀ i, ((L3716Cq i).toQ : ℝ) - ((L3716Lo i).toQ : ℝ) ≤ ((L3716Wq i).toQ : ℝ) := by
  intro i
  have h : (L3716Cq i).toQ - (L3716Lo i).toQ ≤ (L3716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3716Hwhi : ∀ i, ((L3716Hi i).toQ : ℝ) - ((L3716Cq i).toQ : ℝ) ≤ ((L3716Wq i).toQ : ℝ) := by
  intro i
  have h : (L3716Hi i).toQ - (L3716Cq i).toQ ≤ (L3716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3716Ctx : NLCtx L3716Cert :=
  mkCtx L3716Cert L3716Hlo L3716Hhi L3716Hwlo L3716Hwhi

/-- **The packed terminal accepts `L3716`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3716Term : pCheckTerm L3716W L3716Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3716TermPos : ∀ x ∈ L3716Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3716Ctx) L3716W_le L3716W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3716Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3716Shape pshapes_len)
    L3716Shape hpos hfoldPS L3716Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3716Bank {x : Fin 6 → ℝ} (hx : x ∈ L3716Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3716TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3717 -/

def L3717Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3717Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3717Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3717Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3717Cert : NLICert6 := mkRad2Cert L3717Lo L3717Hi L3717Cq L3717Wq

def L3717W : Fin 6 → PInt := rad2W L3717Cert

theorem L3717W_le : ∀ i, (L3717Cert.wq i).toQ ≤ (L3717W i).toQ := rad2W_le _

theorem L3717W_nonneg : ∀ i, 0 ≤ (L3717Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3717Wq i).toQ := by fin_cases i <;> norm_num [L3717Wq, QR.toQ]
  exact h

theorem L3717Shape : L3717Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3717Hlo : ∀ i, ((L3717Lo i).toQ : ℝ) ≤ ((L3717Cq i).toQ : ℝ) := by
  intro i
  have h : (L3717Lo i).toQ ≤ (L3717Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3717Hhi : ∀ i, ((L3717Cq i).toQ : ℝ) ≤ ((L3717Hi i).toQ : ℝ) := by
  intro i
  have h : (L3717Cq i).toQ ≤ (L3717Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3717Hwlo : ∀ i, ((L3717Cq i).toQ : ℝ) - ((L3717Lo i).toQ : ℝ) ≤ ((L3717Wq i).toQ : ℝ) := by
  intro i
  have h : (L3717Cq i).toQ - (L3717Lo i).toQ ≤ (L3717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3717Hwhi : ∀ i, ((L3717Hi i).toQ : ℝ) - ((L3717Cq i).toQ : ℝ) ≤ ((L3717Wq i).toQ : ℝ) := by
  intro i
  have h : (L3717Hi i).toQ - (L3717Cq i).toQ ≤ (L3717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3717Ctx : NLCtx L3717Cert :=
  mkCtx L3717Cert L3717Hlo L3717Hhi L3717Hwlo L3717Hwhi

/-- **The packed terminal accepts `L3717`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3717Term : pCheckTerm L3717W L3717Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3717TermPos : ∀ x ∈ L3717Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3717Ctx) L3717W_le L3717W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3717Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3717Shape pshapes_len)
    L3717Shape hpos hfoldPS L3717Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3717Bank {x : Fin 6 → ℝ} (hx : x ∈ L3717Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3717TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3718 -/

def L3718Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3718Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3718Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3718Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3718Cert : NLICert6 := mkRad2Cert L3718Lo L3718Hi L3718Cq L3718Wq

def L3718W : Fin 6 → PInt := rad2W L3718Cert

theorem L3718W_le : ∀ i, (L3718Cert.wq i).toQ ≤ (L3718W i).toQ := rad2W_le _

theorem L3718W_nonneg : ∀ i, 0 ≤ (L3718Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3718Wq i).toQ := by fin_cases i <;> norm_num [L3718Wq, QR.toQ]
  exact h

theorem L3718Shape : L3718Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3718Hlo : ∀ i, ((L3718Lo i).toQ : ℝ) ≤ ((L3718Cq i).toQ : ℝ) := by
  intro i
  have h : (L3718Lo i).toQ ≤ (L3718Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3718Hhi : ∀ i, ((L3718Cq i).toQ : ℝ) ≤ ((L3718Hi i).toQ : ℝ) := by
  intro i
  have h : (L3718Cq i).toQ ≤ (L3718Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3718Hwlo : ∀ i, ((L3718Cq i).toQ : ℝ) - ((L3718Lo i).toQ : ℝ) ≤ ((L3718Wq i).toQ : ℝ) := by
  intro i
  have h : (L3718Cq i).toQ - (L3718Lo i).toQ ≤ (L3718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3718Hwhi : ∀ i, ((L3718Hi i).toQ : ℝ) - ((L3718Cq i).toQ : ℝ) ≤ ((L3718Wq i).toQ : ℝ) := by
  intro i
  have h : (L3718Hi i).toQ - (L3718Cq i).toQ ≤ (L3718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3718Ctx : NLCtx L3718Cert :=
  mkCtx L3718Cert L3718Hlo L3718Hhi L3718Hwlo L3718Hwhi

/-- **The packed terminal accepts `L3718`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3718Term : pCheckTerm L3718W L3718Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3718TermPos : ∀ x ∈ L3718Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3718Ctx) L3718W_le L3718W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3718Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3718Shape pshapes_len)
    L3718Shape hpos hfoldPS L3718Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3718Bank {x : Fin 6 → ℝ} (hx : x ∈ L3718Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3718TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3719 -/

def L3719Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3719Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(58691 : Int), 24999⟩]
def L3719Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L3719Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3719Cert : NLICert6 := mkRad2Cert L3719Lo L3719Hi L3719Cq L3719Wq

def L3719W : Fin 6 → PInt := rad2W L3719Cert

theorem L3719W_le : ∀ i, (L3719Cert.wq i).toQ ≤ (L3719W i).toQ := rad2W_le _

theorem L3719W_nonneg : ∀ i, 0 ≤ (L3719Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3719Wq i).toQ := by fin_cases i <;> norm_num [L3719Wq, QR.toQ]
  exact h

theorem L3719Shape : L3719Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3719Hlo : ∀ i, ((L3719Lo i).toQ : ℝ) ≤ ((L3719Cq i).toQ : ℝ) := by
  intro i
  have h : (L3719Lo i).toQ ≤ (L3719Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3719Hhi : ∀ i, ((L3719Cq i).toQ : ℝ) ≤ ((L3719Hi i).toQ : ℝ) := by
  intro i
  have h : (L3719Cq i).toQ ≤ (L3719Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3719Hwlo : ∀ i, ((L3719Cq i).toQ : ℝ) - ((L3719Lo i).toQ : ℝ) ≤ ((L3719Wq i).toQ : ℝ) := by
  intro i
  have h : (L3719Cq i).toQ - (L3719Lo i).toQ ≤ (L3719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3719Hwhi : ∀ i, ((L3719Hi i).toQ : ℝ) - ((L3719Cq i).toQ : ℝ) ≤ ((L3719Wq i).toQ : ℝ) := by
  intro i
  have h : (L3719Hi i).toQ - (L3719Cq i).toQ ≤ (L3719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3719Ctx : NLCtx L3719Cert :=
  mkCtx L3719Cert L3719Hlo L3719Hhi L3719Hwlo L3719Hwhi

/-- **The packed terminal accepts `L3719`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3719Term : pCheckTerm L3719W L3719Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3719TermPos : ∀ x ∈ L3719Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3719Ctx) L3719W_le L3719W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3719Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3719Shape pshapes_len)
    L3719Shape hpos hfoldPS L3719Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3719Bank {x : Fin 6 → ℝ} (hx : x ∈ L3719Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3719TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3720 -/

def L3720Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3720Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3720Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3720Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3720Cert : NLICert6 := mkRad2Cert L3720Lo L3720Hi L3720Cq L3720Wq

def L3720W : Fin 6 → PInt := rad2W L3720Cert

theorem L3720W_le : ∀ i, (L3720Cert.wq i).toQ ≤ (L3720W i).toQ := rad2W_le _

theorem L3720W_nonneg : ∀ i, 0 ≤ (L3720Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3720Wq i).toQ := by fin_cases i <;> norm_num [L3720Wq, QR.toQ]
  exact h

theorem L3720Shape : L3720Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3720Hlo : ∀ i, ((L3720Lo i).toQ : ℝ) ≤ ((L3720Cq i).toQ : ℝ) := by
  intro i
  have h : (L3720Lo i).toQ ≤ (L3720Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3720Hhi : ∀ i, ((L3720Cq i).toQ : ℝ) ≤ ((L3720Hi i).toQ : ℝ) := by
  intro i
  have h : (L3720Cq i).toQ ≤ (L3720Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3720Hwlo : ∀ i, ((L3720Cq i).toQ : ℝ) - ((L3720Lo i).toQ : ℝ) ≤ ((L3720Wq i).toQ : ℝ) := by
  intro i
  have h : (L3720Cq i).toQ - (L3720Lo i).toQ ≤ (L3720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3720Hwhi : ∀ i, ((L3720Hi i).toQ : ℝ) - ((L3720Cq i).toQ : ℝ) ≤ ((L3720Wq i).toQ : ℝ) := by
  intro i
  have h : (L3720Hi i).toQ - (L3720Cq i).toQ ≤ (L3720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3720Ctx : NLCtx L3720Cert :=
  mkCtx L3720Cert L3720Hlo L3720Hhi L3720Hwlo L3720Hwhi

/-- **The packed terminal accepts `L3720`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3720Term : pCheckTerm L3720W L3720Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3720TermPos : ∀ x ∈ L3720Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3720Ctx) L3720W_le L3720W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3720Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3720Shape pshapes_len)
    L3720Shape hpos hfoldPS L3720Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3720Bank {x : Fin 6 → ℝ} (hx : x ∈ L3720Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3720TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3721 -/

def L3721Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3721Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3721Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3721Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3721Cert : NLICert6 := mkRad2Cert L3721Lo L3721Hi L3721Cq L3721Wq

def L3721W : Fin 6 → PInt := rad2W L3721Cert

theorem L3721W_le : ∀ i, (L3721Cert.wq i).toQ ≤ (L3721W i).toQ := rad2W_le _

theorem L3721W_nonneg : ∀ i, 0 ≤ (L3721Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3721Wq i).toQ := by fin_cases i <;> norm_num [L3721Wq, QR.toQ]
  exact h

theorem L3721Shape : L3721Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3721Hlo : ∀ i, ((L3721Lo i).toQ : ℝ) ≤ ((L3721Cq i).toQ : ℝ) := by
  intro i
  have h : (L3721Lo i).toQ ≤ (L3721Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3721Hhi : ∀ i, ((L3721Cq i).toQ : ℝ) ≤ ((L3721Hi i).toQ : ℝ) := by
  intro i
  have h : (L3721Cq i).toQ ≤ (L3721Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3721Hwlo : ∀ i, ((L3721Cq i).toQ : ℝ) - ((L3721Lo i).toQ : ℝ) ≤ ((L3721Wq i).toQ : ℝ) := by
  intro i
  have h : (L3721Cq i).toQ - (L3721Lo i).toQ ≤ (L3721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3721Hwhi : ∀ i, ((L3721Hi i).toQ : ℝ) - ((L3721Cq i).toQ : ℝ) ≤ ((L3721Wq i).toQ : ℝ) := by
  intro i
  have h : (L3721Hi i).toQ - (L3721Cq i).toQ ≤ (L3721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3721Ctx : NLCtx L3721Cert :=
  mkCtx L3721Cert L3721Hlo L3721Hhi L3721Hwlo L3721Hwhi

/-- **The packed terminal accepts `L3721`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3721Term : pCheckTerm L3721W L3721Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3721TermPos : ∀ x ∈ L3721Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3721Ctx) L3721W_le L3721W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3721Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3721Shape pshapes_len)
    L3721Shape hpos hfoldPS L3721Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3721Bank {x : Fin 6 → ℝ} (hx : x ∈ L3721Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3721TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3722 -/

def L3722Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3722Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3722Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3722Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3722Cert : NLICert6 := mkRad2Cert L3722Lo L3722Hi L3722Cq L3722Wq

def L3722W : Fin 6 → PInt := rad2W L3722Cert

theorem L3722W_le : ∀ i, (L3722Cert.wq i).toQ ≤ (L3722W i).toQ := rad2W_le _

theorem L3722W_nonneg : ∀ i, 0 ≤ (L3722Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3722Wq i).toQ := by fin_cases i <;> norm_num [L3722Wq, QR.toQ]
  exact h

theorem L3722Shape : L3722Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3722Hlo : ∀ i, ((L3722Lo i).toQ : ℝ) ≤ ((L3722Cq i).toQ : ℝ) := by
  intro i
  have h : (L3722Lo i).toQ ≤ (L3722Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3722Hhi : ∀ i, ((L3722Cq i).toQ : ℝ) ≤ ((L3722Hi i).toQ : ℝ) := by
  intro i
  have h : (L3722Cq i).toQ ≤ (L3722Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3722Hwlo : ∀ i, ((L3722Cq i).toQ : ℝ) - ((L3722Lo i).toQ : ℝ) ≤ ((L3722Wq i).toQ : ℝ) := by
  intro i
  have h : (L3722Cq i).toQ - (L3722Lo i).toQ ≤ (L3722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3722Hwhi : ∀ i, ((L3722Hi i).toQ : ℝ) - ((L3722Cq i).toQ : ℝ) ≤ ((L3722Wq i).toQ : ℝ) := by
  intro i
  have h : (L3722Hi i).toQ - (L3722Cq i).toQ ≤ (L3722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3722Ctx : NLCtx L3722Cert :=
  mkCtx L3722Cert L3722Hlo L3722Hhi L3722Hwlo L3722Hwhi

/-- **The packed terminal accepts `L3722`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3722Term : pCheckTerm L3722W L3722Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3722TermPos : ∀ x ∈ L3722Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3722Ctx) L3722W_le L3722W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3722Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3722Shape pshapes_len)
    L3722Shape hpos hfoldPS L3722Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3722Bank {x : Fin 6 → ℝ} (hx : x ∈ L3722Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3722TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3723 -/

def L3723Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3723Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3723Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3723Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3723Cert : NLICert6 := mkRad2Cert L3723Lo L3723Hi L3723Cq L3723Wq

def L3723W : Fin 6 → PInt := rad2W L3723Cert

theorem L3723W_le : ∀ i, (L3723Cert.wq i).toQ ≤ (L3723W i).toQ := rad2W_le _

theorem L3723W_nonneg : ∀ i, 0 ≤ (L3723Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3723Wq i).toQ := by fin_cases i <;> norm_num [L3723Wq, QR.toQ]
  exact h

theorem L3723Shape : L3723Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3723Hlo : ∀ i, ((L3723Lo i).toQ : ℝ) ≤ ((L3723Cq i).toQ : ℝ) := by
  intro i
  have h : (L3723Lo i).toQ ≤ (L3723Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3723Hhi : ∀ i, ((L3723Cq i).toQ : ℝ) ≤ ((L3723Hi i).toQ : ℝ) := by
  intro i
  have h : (L3723Cq i).toQ ≤ (L3723Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3723Hwlo : ∀ i, ((L3723Cq i).toQ : ℝ) - ((L3723Lo i).toQ : ℝ) ≤ ((L3723Wq i).toQ : ℝ) := by
  intro i
  have h : (L3723Cq i).toQ - (L3723Lo i).toQ ≤ (L3723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3723Hwhi : ∀ i, ((L3723Hi i).toQ : ℝ) - ((L3723Cq i).toQ : ℝ) ≤ ((L3723Wq i).toQ : ℝ) := by
  intro i
  have h : (L3723Hi i).toQ - (L3723Cq i).toQ ≤ (L3723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3723Ctx : NLCtx L3723Cert :=
  mkCtx L3723Cert L3723Hlo L3723Hhi L3723Hwlo L3723Hwhi

/-- **The packed terminal accepts `L3723`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3723Term : pCheckTerm L3723W L3723Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3723TermPos : ∀ x ∈ L3723Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3723Ctx) L3723W_le L3723W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3723Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3723Shape pshapes_len)
    L3723Shape hpos hfoldPS L3723Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3723Bank {x : Fin 6 → ℝ} (hx : x ∈ L3723Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3723TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3724 -/

def L3724Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3724Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3724Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3724Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3724Cert : NLICert6 := mkRad2Cert L3724Lo L3724Hi L3724Cq L3724Wq

def L3724W : Fin 6 → PInt := rad2W L3724Cert

theorem L3724W_le : ∀ i, (L3724Cert.wq i).toQ ≤ (L3724W i).toQ := rad2W_le _

theorem L3724W_nonneg : ∀ i, 0 ≤ (L3724Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3724Wq i).toQ := by fin_cases i <;> norm_num [L3724Wq, QR.toQ]
  exact h

theorem L3724Shape : L3724Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3724Hlo : ∀ i, ((L3724Lo i).toQ : ℝ) ≤ ((L3724Cq i).toQ : ℝ) := by
  intro i
  have h : (L3724Lo i).toQ ≤ (L3724Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3724Hhi : ∀ i, ((L3724Cq i).toQ : ℝ) ≤ ((L3724Hi i).toQ : ℝ) := by
  intro i
  have h : (L3724Cq i).toQ ≤ (L3724Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3724Hwlo : ∀ i, ((L3724Cq i).toQ : ℝ) - ((L3724Lo i).toQ : ℝ) ≤ ((L3724Wq i).toQ : ℝ) := by
  intro i
  have h : (L3724Cq i).toQ - (L3724Lo i).toQ ≤ (L3724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3724Hwhi : ∀ i, ((L3724Hi i).toQ : ℝ) - ((L3724Cq i).toQ : ℝ) ≤ ((L3724Wq i).toQ : ℝ) := by
  intro i
  have h : (L3724Hi i).toQ - (L3724Cq i).toQ ≤ (L3724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3724Ctx : NLCtx L3724Cert :=
  mkCtx L3724Cert L3724Hlo L3724Hhi L3724Hwlo L3724Hwhi

/-- **The packed terminal accepts `L3724`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3724Term : pCheckTerm L3724W L3724Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3724TermPos : ∀ x ∈ L3724Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3724Ctx) L3724W_le L3724W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3724Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3724Shape pshapes_len)
    L3724Shape hpos hfoldPS L3724Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3724Bank {x : Fin 6 → ℝ} (hx : x ∈ L3724Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3724TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3725 -/

def L3725Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3725Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3725Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3725Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3725Cert : NLICert6 := mkRad2Cert L3725Lo L3725Hi L3725Cq L3725Wq

def L3725W : Fin 6 → PInt := rad2W L3725Cert

theorem L3725W_le : ∀ i, (L3725Cert.wq i).toQ ≤ (L3725W i).toQ := rad2W_le _

theorem L3725W_nonneg : ∀ i, 0 ≤ (L3725Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3725Wq i).toQ := by fin_cases i <;> norm_num [L3725Wq, QR.toQ]
  exact h

theorem L3725Shape : L3725Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3725Hlo : ∀ i, ((L3725Lo i).toQ : ℝ) ≤ ((L3725Cq i).toQ : ℝ) := by
  intro i
  have h : (L3725Lo i).toQ ≤ (L3725Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3725Hhi : ∀ i, ((L3725Cq i).toQ : ℝ) ≤ ((L3725Hi i).toQ : ℝ) := by
  intro i
  have h : (L3725Cq i).toQ ≤ (L3725Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3725Hwlo : ∀ i, ((L3725Cq i).toQ : ℝ) - ((L3725Lo i).toQ : ℝ) ≤ ((L3725Wq i).toQ : ℝ) := by
  intro i
  have h : (L3725Cq i).toQ - (L3725Lo i).toQ ≤ (L3725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3725Hwhi : ∀ i, ((L3725Hi i).toQ : ℝ) - ((L3725Cq i).toQ : ℝ) ≤ ((L3725Wq i).toQ : ℝ) := by
  intro i
  have h : (L3725Hi i).toQ - (L3725Cq i).toQ ≤ (L3725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3725Ctx : NLCtx L3725Cert :=
  mkCtx L3725Cert L3725Hlo L3725Hhi L3725Hwlo L3725Hwhi

/-- **The packed terminal accepts `L3725`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3725Term : pCheckTerm L3725W L3725Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3725TermPos : ∀ x ∈ L3725Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3725Ctx) L3725W_le L3725W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3725Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3725Shape pshapes_len)
    L3725Shape hpos hfoldPS L3725Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3725Bank {x : Fin 6 → ℝ} (hx : x ∈ L3725Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3725TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3726 -/

def L3726Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3726Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3726Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3726Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3726Cert : NLICert6 := mkRad2Cert L3726Lo L3726Hi L3726Cq L3726Wq

def L3726W : Fin 6 → PInt := rad2W L3726Cert

theorem L3726W_le : ∀ i, (L3726Cert.wq i).toQ ≤ (L3726W i).toQ := rad2W_le _

theorem L3726W_nonneg : ∀ i, 0 ≤ (L3726Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3726Wq i).toQ := by fin_cases i <;> norm_num [L3726Wq, QR.toQ]
  exact h

theorem L3726Shape : L3726Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3726Hlo : ∀ i, ((L3726Lo i).toQ : ℝ) ≤ ((L3726Cq i).toQ : ℝ) := by
  intro i
  have h : (L3726Lo i).toQ ≤ (L3726Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3726Hhi : ∀ i, ((L3726Cq i).toQ : ℝ) ≤ ((L3726Hi i).toQ : ℝ) := by
  intro i
  have h : (L3726Cq i).toQ ≤ (L3726Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3726Hwlo : ∀ i, ((L3726Cq i).toQ : ℝ) - ((L3726Lo i).toQ : ℝ) ≤ ((L3726Wq i).toQ : ℝ) := by
  intro i
  have h : (L3726Cq i).toQ - (L3726Lo i).toQ ≤ (L3726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3726Hwhi : ∀ i, ((L3726Hi i).toQ : ℝ) - ((L3726Cq i).toQ : ℝ) ≤ ((L3726Wq i).toQ : ℝ) := by
  intro i
  have h : (L3726Hi i).toQ - (L3726Cq i).toQ ≤ (L3726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3726Ctx : NLCtx L3726Cert :=
  mkCtx L3726Cert L3726Hlo L3726Hhi L3726Hwlo L3726Hwhi

/-- **The packed terminal accepts `L3726`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3726Term : pCheckTerm L3726W L3726Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3726TermPos : ∀ x ∈ L3726Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3726Ctx) L3726W_le L3726W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3726Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3726Shape pshapes_len)
    L3726Shape hpos hfoldPS L3726Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3726Bank {x : Fin 6 → ℝ} (hx : x ∈ L3726Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3726TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3727 -/

def L3727Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3727Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(15397 : Int), 6249⟩]
def L3727Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L3727Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3727Cert : NLICert6 := mkRad2Cert L3727Lo L3727Hi L3727Cq L3727Wq

def L3727W : Fin 6 → PInt := rad2W L3727Cert

theorem L3727W_le : ∀ i, (L3727Cert.wq i).toQ ≤ (L3727W i).toQ := rad2W_le _

theorem L3727W_nonneg : ∀ i, 0 ≤ (L3727Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3727Wq i).toQ := by fin_cases i <;> norm_num [L3727Wq, QR.toQ]
  exact h

theorem L3727Shape : L3727Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3727Hlo : ∀ i, ((L3727Lo i).toQ : ℝ) ≤ ((L3727Cq i).toQ : ℝ) := by
  intro i
  have h : (L3727Lo i).toQ ≤ (L3727Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3727Hhi : ∀ i, ((L3727Cq i).toQ : ℝ) ≤ ((L3727Hi i).toQ : ℝ) := by
  intro i
  have h : (L3727Cq i).toQ ≤ (L3727Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3727Hwlo : ∀ i, ((L3727Cq i).toQ : ℝ) - ((L3727Lo i).toQ : ℝ) ≤ ((L3727Wq i).toQ : ℝ) := by
  intro i
  have h : (L3727Cq i).toQ - (L3727Lo i).toQ ≤ (L3727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3727Hwhi : ∀ i, ((L3727Hi i).toQ : ℝ) - ((L3727Cq i).toQ : ℝ) ≤ ((L3727Wq i).toQ : ℝ) := by
  intro i
  have h : (L3727Hi i).toQ - (L3727Cq i).toQ ≤ (L3727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3727Ctx : NLCtx L3727Cert :=
  mkCtx L3727Cert L3727Hlo L3727Hhi L3727Hwlo L3727Hwhi

/-- **The packed terminal accepts `L3727`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3727Term : pCheckTerm L3727W L3727Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3727TermPos : ∀ x ∈ L3727Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3727Ctx) L3727W_le L3727W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3727Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3727Shape pshapes_len)
    L3727Shape hpos hfoldPS L3727Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3727Bank {x : Fin 6 → ℝ} (hx : x ∈ L3727Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3727TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
