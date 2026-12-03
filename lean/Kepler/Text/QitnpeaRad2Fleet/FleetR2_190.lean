/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_190 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3040 -/

def L3040Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3040Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3040Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3040Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3040Cert : NLICert6 := mkRad2Cert L3040Lo L3040Hi L3040Cq L3040Wq

def L3040W : Fin 6 → PInt := rad2W L3040Cert

theorem L3040W_le : ∀ i, (L3040Cert.wq i).toQ ≤ (L3040W i).toQ := rad2W_le _

theorem L3040W_nonneg : ∀ i, 0 ≤ (L3040Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3040Wq i).toQ := by fin_cases i <;> norm_num [L3040Wq, QR.toQ]
  exact h

theorem L3040Shape : L3040Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3040Hlo : ∀ i, ((L3040Lo i).toQ : ℝ) ≤ ((L3040Cq i).toQ : ℝ) := by
  intro i
  have h : (L3040Lo i).toQ ≤ (L3040Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3040Hhi : ∀ i, ((L3040Cq i).toQ : ℝ) ≤ ((L3040Hi i).toQ : ℝ) := by
  intro i
  have h : (L3040Cq i).toQ ≤ (L3040Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3040Hwlo : ∀ i, ((L3040Cq i).toQ : ℝ) - ((L3040Lo i).toQ : ℝ) ≤ ((L3040Wq i).toQ : ℝ) := by
  intro i
  have h : (L3040Cq i).toQ - (L3040Lo i).toQ ≤ (L3040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3040Hwhi : ∀ i, ((L3040Hi i).toQ : ℝ) - ((L3040Cq i).toQ : ℝ) ≤ ((L3040Wq i).toQ : ℝ) := by
  intro i
  have h : (L3040Hi i).toQ - (L3040Cq i).toQ ≤ (L3040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3040Ctx : NLCtx L3040Cert :=
  mkCtx L3040Cert L3040Hlo L3040Hhi L3040Hwlo L3040Hwhi

/-- **The packed terminal accepts `L3040`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3040Term : pCheckTerm L3040W L3040Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3040TermPos : ∀ x ∈ L3040Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3040Ctx) L3040W_le L3040W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3040Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3040Shape pshapes_len)
    L3040Shape hpos hfoldPS L3040Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3040Bank {x : Fin 6 → ℝ} (hx : x ∈ L3040Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3040TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3041 -/

def L3041Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3041Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3041Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L3041Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3041Cert : NLICert6 := mkRad2Cert L3041Lo L3041Hi L3041Cq L3041Wq

def L3041W : Fin 6 → PInt := rad2W L3041Cert

theorem L3041W_le : ∀ i, (L3041Cert.wq i).toQ ≤ (L3041W i).toQ := rad2W_le _

theorem L3041W_nonneg : ∀ i, 0 ≤ (L3041Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3041Wq i).toQ := by fin_cases i <;> norm_num [L3041Wq, QR.toQ]
  exact h

theorem L3041Shape : L3041Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3041Hlo : ∀ i, ((L3041Lo i).toQ : ℝ) ≤ ((L3041Cq i).toQ : ℝ) := by
  intro i
  have h : (L3041Lo i).toQ ≤ (L3041Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3041Hhi : ∀ i, ((L3041Cq i).toQ : ℝ) ≤ ((L3041Hi i).toQ : ℝ) := by
  intro i
  have h : (L3041Cq i).toQ ≤ (L3041Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3041Hwlo : ∀ i, ((L3041Cq i).toQ : ℝ) - ((L3041Lo i).toQ : ℝ) ≤ ((L3041Wq i).toQ : ℝ) := by
  intro i
  have h : (L3041Cq i).toQ - (L3041Lo i).toQ ≤ (L3041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3041Hwhi : ∀ i, ((L3041Hi i).toQ : ℝ) - ((L3041Cq i).toQ : ℝ) ≤ ((L3041Wq i).toQ : ℝ) := by
  intro i
  have h : (L3041Hi i).toQ - (L3041Cq i).toQ ≤ (L3041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3041Ctx : NLCtx L3041Cert :=
  mkCtx L3041Cert L3041Hlo L3041Hhi L3041Hwlo L3041Hwhi

/-- **The packed terminal accepts `L3041`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3041Term : pCheckTerm L3041W L3041Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3041TermPos : ∀ x ∈ L3041Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3041Ctx) L3041W_le L3041W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3041Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3041Shape pshapes_len)
    L3041Shape hpos hfoldPS L3041Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3041Bank {x : Fin 6 → ℝ} (hx : x ∈ L3041Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3041TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3042 -/

def L3042Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3042Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3042Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3042Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3042Cert : NLICert6 := mkRad2Cert L3042Lo L3042Hi L3042Cq L3042Wq

def L3042W : Fin 6 → PInt := rad2W L3042Cert

theorem L3042W_le : ∀ i, (L3042Cert.wq i).toQ ≤ (L3042W i).toQ := rad2W_le _

theorem L3042W_nonneg : ∀ i, 0 ≤ (L3042Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3042Wq i).toQ := by fin_cases i <;> norm_num [L3042Wq, QR.toQ]
  exact h

theorem L3042Shape : L3042Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3042Hlo : ∀ i, ((L3042Lo i).toQ : ℝ) ≤ ((L3042Cq i).toQ : ℝ) := by
  intro i
  have h : (L3042Lo i).toQ ≤ (L3042Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3042Hhi : ∀ i, ((L3042Cq i).toQ : ℝ) ≤ ((L3042Hi i).toQ : ℝ) := by
  intro i
  have h : (L3042Cq i).toQ ≤ (L3042Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3042Hwlo : ∀ i, ((L3042Cq i).toQ : ℝ) - ((L3042Lo i).toQ : ℝ) ≤ ((L3042Wq i).toQ : ℝ) := by
  intro i
  have h : (L3042Cq i).toQ - (L3042Lo i).toQ ≤ (L3042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3042Hwhi : ∀ i, ((L3042Hi i).toQ : ℝ) - ((L3042Cq i).toQ : ℝ) ≤ ((L3042Wq i).toQ : ℝ) := by
  intro i
  have h : (L3042Hi i).toQ - (L3042Cq i).toQ ≤ (L3042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3042Ctx : NLCtx L3042Cert :=
  mkCtx L3042Cert L3042Hlo L3042Hhi L3042Hwlo L3042Hwhi

/-- **The packed terminal accepts `L3042`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3042Term : pCheckTerm L3042W L3042Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3042TermPos : ∀ x ∈ L3042Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3042Ctx) L3042W_le L3042W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3042Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3042Shape pshapes_len)
    L3042Shape hpos hfoldPS L3042Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3042Bank {x : Fin 6 → ℝ} (hx : x ∈ L3042Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3042TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3043 -/

def L3043Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3043Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3043Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3043Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3043Cert : NLICert6 := mkRad2Cert L3043Lo L3043Hi L3043Cq L3043Wq

def L3043W : Fin 6 → PInt := rad2W L3043Cert

theorem L3043W_le : ∀ i, (L3043Cert.wq i).toQ ≤ (L3043W i).toQ := rad2W_le _

theorem L3043W_nonneg : ∀ i, 0 ≤ (L3043Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3043Wq i).toQ := by fin_cases i <;> norm_num [L3043Wq, QR.toQ]
  exact h

theorem L3043Shape : L3043Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3043Hlo : ∀ i, ((L3043Lo i).toQ : ℝ) ≤ ((L3043Cq i).toQ : ℝ) := by
  intro i
  have h : (L3043Lo i).toQ ≤ (L3043Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3043Hhi : ∀ i, ((L3043Cq i).toQ : ℝ) ≤ ((L3043Hi i).toQ : ℝ) := by
  intro i
  have h : (L3043Cq i).toQ ≤ (L3043Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3043Hwlo : ∀ i, ((L3043Cq i).toQ : ℝ) - ((L3043Lo i).toQ : ℝ) ≤ ((L3043Wq i).toQ : ℝ) := by
  intro i
  have h : (L3043Cq i).toQ - (L3043Lo i).toQ ≤ (L3043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3043Hwhi : ∀ i, ((L3043Hi i).toQ : ℝ) - ((L3043Cq i).toQ : ℝ) ≤ ((L3043Wq i).toQ : ℝ) := by
  intro i
  have h : (L3043Hi i).toQ - (L3043Cq i).toQ ≤ (L3043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3043Ctx : NLCtx L3043Cert :=
  mkCtx L3043Cert L3043Hlo L3043Hhi L3043Hwlo L3043Hwhi

/-- **The packed terminal accepts `L3043`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3043Term : pCheckTerm L3043W L3043Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3043TermPos : ∀ x ∈ L3043Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3043Ctx) L3043W_le L3043W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3043Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3043Shape pshapes_len)
    L3043Shape hpos hfoldPS L3043Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3043Bank {x : Fin 6 → ℝ} (hx : x ∈ L3043Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3043TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3044 -/

def L3044Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3044Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3044Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3044Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3044Cert : NLICert6 := mkRad2Cert L3044Lo L3044Hi L3044Cq L3044Wq

def L3044W : Fin 6 → PInt := rad2W L3044Cert

theorem L3044W_le : ∀ i, (L3044Cert.wq i).toQ ≤ (L3044W i).toQ := rad2W_le _

theorem L3044W_nonneg : ∀ i, 0 ≤ (L3044Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3044Wq i).toQ := by fin_cases i <;> norm_num [L3044Wq, QR.toQ]
  exact h

theorem L3044Shape : L3044Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3044Hlo : ∀ i, ((L3044Lo i).toQ : ℝ) ≤ ((L3044Cq i).toQ : ℝ) := by
  intro i
  have h : (L3044Lo i).toQ ≤ (L3044Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3044Hhi : ∀ i, ((L3044Cq i).toQ : ℝ) ≤ ((L3044Hi i).toQ : ℝ) := by
  intro i
  have h : (L3044Cq i).toQ ≤ (L3044Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3044Hwlo : ∀ i, ((L3044Cq i).toQ : ℝ) - ((L3044Lo i).toQ : ℝ) ≤ ((L3044Wq i).toQ : ℝ) := by
  intro i
  have h : (L3044Cq i).toQ - (L3044Lo i).toQ ≤ (L3044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3044Hwhi : ∀ i, ((L3044Hi i).toQ : ℝ) - ((L3044Cq i).toQ : ℝ) ≤ ((L3044Wq i).toQ : ℝ) := by
  intro i
  have h : (L3044Hi i).toQ - (L3044Cq i).toQ ≤ (L3044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3044Ctx : NLCtx L3044Cert :=
  mkCtx L3044Cert L3044Hlo L3044Hhi L3044Hwlo L3044Hwhi

/-- **The packed terminal accepts `L3044`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3044Term : pCheckTerm L3044W L3044Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3044TermPos : ∀ x ∈ L3044Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3044Ctx) L3044W_le L3044W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3044Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3044Shape pshapes_len)
    L3044Shape hpos hfoldPS L3044Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3044Bank {x : Fin 6 → ℝ} (hx : x ∈ L3044Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3044TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3045 -/

def L3045Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3045Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3045Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3045Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3045Cert : NLICert6 := mkRad2Cert L3045Lo L3045Hi L3045Cq L3045Wq

def L3045W : Fin 6 → PInt := rad2W L3045Cert

theorem L3045W_le : ∀ i, (L3045Cert.wq i).toQ ≤ (L3045W i).toQ := rad2W_le _

theorem L3045W_nonneg : ∀ i, 0 ≤ (L3045Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3045Wq i).toQ := by fin_cases i <;> norm_num [L3045Wq, QR.toQ]
  exact h

theorem L3045Shape : L3045Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3045Hlo : ∀ i, ((L3045Lo i).toQ : ℝ) ≤ ((L3045Cq i).toQ : ℝ) := by
  intro i
  have h : (L3045Lo i).toQ ≤ (L3045Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3045Hhi : ∀ i, ((L3045Cq i).toQ : ℝ) ≤ ((L3045Hi i).toQ : ℝ) := by
  intro i
  have h : (L3045Cq i).toQ ≤ (L3045Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3045Hwlo : ∀ i, ((L3045Cq i).toQ : ℝ) - ((L3045Lo i).toQ : ℝ) ≤ ((L3045Wq i).toQ : ℝ) := by
  intro i
  have h : (L3045Cq i).toQ - (L3045Lo i).toQ ≤ (L3045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3045Hwhi : ∀ i, ((L3045Hi i).toQ : ℝ) - ((L3045Cq i).toQ : ℝ) ≤ ((L3045Wq i).toQ : ℝ) := by
  intro i
  have h : (L3045Hi i).toQ - (L3045Cq i).toQ ≤ (L3045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3045Ctx : NLCtx L3045Cert :=
  mkCtx L3045Cert L3045Hlo L3045Hhi L3045Hwlo L3045Hwhi

/-- **The packed terminal accepts `L3045`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3045Term : pCheckTerm L3045W L3045Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3045TermPos : ∀ x ∈ L3045Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3045Ctx) L3045W_le L3045W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3045Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3045Shape pshapes_len)
    L3045Shape hpos hfoldPS L3045Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3045Bank {x : Fin 6 → ℝ} (hx : x ∈ L3045Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3045TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3046 -/

def L3046Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3046Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3046Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3046Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3046Cert : NLICert6 := mkRad2Cert L3046Lo L3046Hi L3046Cq L3046Wq

def L3046W : Fin 6 → PInt := rad2W L3046Cert

theorem L3046W_le : ∀ i, (L3046Cert.wq i).toQ ≤ (L3046W i).toQ := rad2W_le _

theorem L3046W_nonneg : ∀ i, 0 ≤ (L3046Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3046Wq i).toQ := by fin_cases i <;> norm_num [L3046Wq, QR.toQ]
  exact h

theorem L3046Shape : L3046Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3046Hlo : ∀ i, ((L3046Lo i).toQ : ℝ) ≤ ((L3046Cq i).toQ : ℝ) := by
  intro i
  have h : (L3046Lo i).toQ ≤ (L3046Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3046Hhi : ∀ i, ((L3046Cq i).toQ : ℝ) ≤ ((L3046Hi i).toQ : ℝ) := by
  intro i
  have h : (L3046Cq i).toQ ≤ (L3046Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3046Hwlo : ∀ i, ((L3046Cq i).toQ : ℝ) - ((L3046Lo i).toQ : ℝ) ≤ ((L3046Wq i).toQ : ℝ) := by
  intro i
  have h : (L3046Cq i).toQ - (L3046Lo i).toQ ≤ (L3046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3046Hwhi : ∀ i, ((L3046Hi i).toQ : ℝ) - ((L3046Cq i).toQ : ℝ) ≤ ((L3046Wq i).toQ : ℝ) := by
  intro i
  have h : (L3046Hi i).toQ - (L3046Cq i).toQ ≤ (L3046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3046Ctx : NLCtx L3046Cert :=
  mkCtx L3046Cert L3046Hlo L3046Hhi L3046Hwlo L3046Hwhi

/-- **The packed terminal accepts `L3046`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3046Term : pCheckTerm L3046W L3046Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3046TermPos : ∀ x ∈ L3046Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3046Ctx) L3046W_le L3046W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3046Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3046Shape pshapes_len)
    L3046Shape hpos hfoldPS L3046Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3046Bank {x : Fin 6 → ℝ} (hx : x ∈ L3046Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3046TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3047 -/

def L3047Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3047Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3047Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3047Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3047Cert : NLICert6 := mkRad2Cert L3047Lo L3047Hi L3047Cq L3047Wq

def L3047W : Fin 6 → PInt := rad2W L3047Cert

theorem L3047W_le : ∀ i, (L3047Cert.wq i).toQ ≤ (L3047W i).toQ := rad2W_le _

theorem L3047W_nonneg : ∀ i, 0 ≤ (L3047Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3047Wq i).toQ := by fin_cases i <;> norm_num [L3047Wq, QR.toQ]
  exact h

theorem L3047Shape : L3047Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3047Hlo : ∀ i, ((L3047Lo i).toQ : ℝ) ≤ ((L3047Cq i).toQ : ℝ) := by
  intro i
  have h : (L3047Lo i).toQ ≤ (L3047Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3047Hhi : ∀ i, ((L3047Cq i).toQ : ℝ) ≤ ((L3047Hi i).toQ : ℝ) := by
  intro i
  have h : (L3047Cq i).toQ ≤ (L3047Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3047Hwlo : ∀ i, ((L3047Cq i).toQ : ℝ) - ((L3047Lo i).toQ : ℝ) ≤ ((L3047Wq i).toQ : ℝ) := by
  intro i
  have h : (L3047Cq i).toQ - (L3047Lo i).toQ ≤ (L3047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3047Hwhi : ∀ i, ((L3047Hi i).toQ : ℝ) - ((L3047Cq i).toQ : ℝ) ≤ ((L3047Wq i).toQ : ℝ) := by
  intro i
  have h : (L3047Hi i).toQ - (L3047Cq i).toQ ≤ (L3047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3047Ctx : NLCtx L3047Cert :=
  mkCtx L3047Cert L3047Hlo L3047Hhi L3047Hwlo L3047Hwhi

/-- **The packed terminal accepts `L3047`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3047Term : pCheckTerm L3047W L3047Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3047TermPos : ∀ x ∈ L3047Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3047Ctx) L3047W_le L3047W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3047Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3047Shape pshapes_len)
    L3047Shape hpos hfoldPS L3047Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3047Bank {x : Fin 6 → ℝ} (hx : x ∈ L3047Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3047TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3048 -/

def L3048Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3048Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3048Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3048Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3048Cert : NLICert6 := mkRad2Cert L3048Lo L3048Hi L3048Cq L3048Wq

def L3048W : Fin 6 → PInt := rad2W L3048Cert

theorem L3048W_le : ∀ i, (L3048Cert.wq i).toQ ≤ (L3048W i).toQ := rad2W_le _

theorem L3048W_nonneg : ∀ i, 0 ≤ (L3048Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3048Wq i).toQ := by fin_cases i <;> norm_num [L3048Wq, QR.toQ]
  exact h

theorem L3048Shape : L3048Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3048Hlo : ∀ i, ((L3048Lo i).toQ : ℝ) ≤ ((L3048Cq i).toQ : ℝ) := by
  intro i
  have h : (L3048Lo i).toQ ≤ (L3048Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3048Hhi : ∀ i, ((L3048Cq i).toQ : ℝ) ≤ ((L3048Hi i).toQ : ℝ) := by
  intro i
  have h : (L3048Cq i).toQ ≤ (L3048Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3048Hwlo : ∀ i, ((L3048Cq i).toQ : ℝ) - ((L3048Lo i).toQ : ℝ) ≤ ((L3048Wq i).toQ : ℝ) := by
  intro i
  have h : (L3048Cq i).toQ - (L3048Lo i).toQ ≤ (L3048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3048Hwhi : ∀ i, ((L3048Hi i).toQ : ℝ) - ((L3048Cq i).toQ : ℝ) ≤ ((L3048Wq i).toQ : ℝ) := by
  intro i
  have h : (L3048Hi i).toQ - (L3048Cq i).toQ ≤ (L3048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3048Ctx : NLCtx L3048Cert :=
  mkCtx L3048Cert L3048Hlo L3048Hhi L3048Hwlo L3048Hwhi

/-- **The packed terminal accepts `L3048`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3048Term : pCheckTerm L3048W L3048Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3048TermPos : ∀ x ∈ L3048Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3048Ctx) L3048W_le L3048W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3048Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3048Shape pshapes_len)
    L3048Shape hpos hfoldPS L3048Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3048Bank {x : Fin 6 → ℝ} (hx : x ∈ L3048Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3048TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3049 -/

def L3049Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3049Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3049Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3049Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3049Cert : NLICert6 := mkRad2Cert L3049Lo L3049Hi L3049Cq L3049Wq

def L3049W : Fin 6 → PInt := rad2W L3049Cert

theorem L3049W_le : ∀ i, (L3049Cert.wq i).toQ ≤ (L3049W i).toQ := rad2W_le _

theorem L3049W_nonneg : ∀ i, 0 ≤ (L3049Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3049Wq i).toQ := by fin_cases i <;> norm_num [L3049Wq, QR.toQ]
  exact h

theorem L3049Shape : L3049Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3049Hlo : ∀ i, ((L3049Lo i).toQ : ℝ) ≤ ((L3049Cq i).toQ : ℝ) := by
  intro i
  have h : (L3049Lo i).toQ ≤ (L3049Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3049Hhi : ∀ i, ((L3049Cq i).toQ : ℝ) ≤ ((L3049Hi i).toQ : ℝ) := by
  intro i
  have h : (L3049Cq i).toQ ≤ (L3049Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3049Hwlo : ∀ i, ((L3049Cq i).toQ : ℝ) - ((L3049Lo i).toQ : ℝ) ≤ ((L3049Wq i).toQ : ℝ) := by
  intro i
  have h : (L3049Cq i).toQ - (L3049Lo i).toQ ≤ (L3049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3049Hwhi : ∀ i, ((L3049Hi i).toQ : ℝ) - ((L3049Cq i).toQ : ℝ) ≤ ((L3049Wq i).toQ : ℝ) := by
  intro i
  have h : (L3049Hi i).toQ - (L3049Cq i).toQ ≤ (L3049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3049Ctx : NLCtx L3049Cert :=
  mkCtx L3049Cert L3049Hlo L3049Hhi L3049Hwlo L3049Hwhi

/-- **The packed terminal accepts `L3049`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3049Term : pCheckTerm L3049W L3049Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3049TermPos : ∀ x ∈ L3049Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3049Ctx) L3049W_le L3049W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3049Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3049Shape pshapes_len)
    L3049Shape hpos hfoldPS L3049Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3049Bank {x : Fin 6 → ℝ} (hx : x ∈ L3049Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3049TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3050 -/

def L3050Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3050Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3050Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3050Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3050Cert : NLICert6 := mkRad2Cert L3050Lo L3050Hi L3050Cq L3050Wq

def L3050W : Fin 6 → PInt := rad2W L3050Cert

theorem L3050W_le : ∀ i, (L3050Cert.wq i).toQ ≤ (L3050W i).toQ := rad2W_le _

theorem L3050W_nonneg : ∀ i, 0 ≤ (L3050Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3050Wq i).toQ := by fin_cases i <;> norm_num [L3050Wq, QR.toQ]
  exact h

theorem L3050Shape : L3050Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3050Hlo : ∀ i, ((L3050Lo i).toQ : ℝ) ≤ ((L3050Cq i).toQ : ℝ) := by
  intro i
  have h : (L3050Lo i).toQ ≤ (L3050Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3050Hhi : ∀ i, ((L3050Cq i).toQ : ℝ) ≤ ((L3050Hi i).toQ : ℝ) := by
  intro i
  have h : (L3050Cq i).toQ ≤ (L3050Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3050Hwlo : ∀ i, ((L3050Cq i).toQ : ℝ) - ((L3050Lo i).toQ : ℝ) ≤ ((L3050Wq i).toQ : ℝ) := by
  intro i
  have h : (L3050Cq i).toQ - (L3050Lo i).toQ ≤ (L3050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3050Hwhi : ∀ i, ((L3050Hi i).toQ : ℝ) - ((L3050Cq i).toQ : ℝ) ≤ ((L3050Wq i).toQ : ℝ) := by
  intro i
  have h : (L3050Hi i).toQ - (L3050Cq i).toQ ≤ (L3050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3050Ctx : NLCtx L3050Cert :=
  mkCtx L3050Cert L3050Hlo L3050Hhi L3050Hwlo L3050Hwhi

/-- **The packed terminal accepts `L3050`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3050Term : pCheckTerm L3050W L3050Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3050TermPos : ∀ x ∈ L3050Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3050Ctx) L3050W_le L3050W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3050Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3050Shape pshapes_len)
    L3050Shape hpos hfoldPS L3050Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3050Bank {x : Fin 6 → ℝ} (hx : x ∈ L3050Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3050TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3051 -/

def L3051Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3051Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3051Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3051Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3051Cert : NLICert6 := mkRad2Cert L3051Lo L3051Hi L3051Cq L3051Wq

def L3051W : Fin 6 → PInt := rad2W L3051Cert

theorem L3051W_le : ∀ i, (L3051Cert.wq i).toQ ≤ (L3051W i).toQ := rad2W_le _

theorem L3051W_nonneg : ∀ i, 0 ≤ (L3051Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3051Wq i).toQ := by fin_cases i <;> norm_num [L3051Wq, QR.toQ]
  exact h

theorem L3051Shape : L3051Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3051Hlo : ∀ i, ((L3051Lo i).toQ : ℝ) ≤ ((L3051Cq i).toQ : ℝ) := by
  intro i
  have h : (L3051Lo i).toQ ≤ (L3051Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3051Hhi : ∀ i, ((L3051Cq i).toQ : ℝ) ≤ ((L3051Hi i).toQ : ℝ) := by
  intro i
  have h : (L3051Cq i).toQ ≤ (L3051Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3051Hwlo : ∀ i, ((L3051Cq i).toQ : ℝ) - ((L3051Lo i).toQ : ℝ) ≤ ((L3051Wq i).toQ : ℝ) := by
  intro i
  have h : (L3051Cq i).toQ - (L3051Lo i).toQ ≤ (L3051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3051Hwhi : ∀ i, ((L3051Hi i).toQ : ℝ) - ((L3051Cq i).toQ : ℝ) ≤ ((L3051Wq i).toQ : ℝ) := by
  intro i
  have h : (L3051Hi i).toQ - (L3051Cq i).toQ ≤ (L3051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3051Ctx : NLCtx L3051Cert :=
  mkCtx L3051Cert L3051Hlo L3051Hhi L3051Hwlo L3051Hwhi

/-- **The packed terminal accepts `L3051`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3051Term : pCheckTerm L3051W L3051Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3051TermPos : ∀ x ∈ L3051Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3051Ctx) L3051W_le L3051W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3051Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3051Shape pshapes_len)
    L3051Shape hpos hfoldPS L3051Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3051Bank {x : Fin 6 → ℝ} (hx : x ∈ L3051Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3051TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3052 -/

def L3052Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3052Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3052Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3052Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3052Cert : NLICert6 := mkRad2Cert L3052Lo L3052Hi L3052Cq L3052Wq

def L3052W : Fin 6 → PInt := rad2W L3052Cert

theorem L3052W_le : ∀ i, (L3052Cert.wq i).toQ ≤ (L3052W i).toQ := rad2W_le _

theorem L3052W_nonneg : ∀ i, 0 ≤ (L3052Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3052Wq i).toQ := by fin_cases i <;> norm_num [L3052Wq, QR.toQ]
  exact h

theorem L3052Shape : L3052Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3052Hlo : ∀ i, ((L3052Lo i).toQ : ℝ) ≤ ((L3052Cq i).toQ : ℝ) := by
  intro i
  have h : (L3052Lo i).toQ ≤ (L3052Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3052Hhi : ∀ i, ((L3052Cq i).toQ : ℝ) ≤ ((L3052Hi i).toQ : ℝ) := by
  intro i
  have h : (L3052Cq i).toQ ≤ (L3052Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3052Hwlo : ∀ i, ((L3052Cq i).toQ : ℝ) - ((L3052Lo i).toQ : ℝ) ≤ ((L3052Wq i).toQ : ℝ) := by
  intro i
  have h : (L3052Cq i).toQ - (L3052Lo i).toQ ≤ (L3052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3052Hwhi : ∀ i, ((L3052Hi i).toQ : ℝ) - ((L3052Cq i).toQ : ℝ) ≤ ((L3052Wq i).toQ : ℝ) := by
  intro i
  have h : (L3052Hi i).toQ - (L3052Cq i).toQ ≤ (L3052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3052Ctx : NLCtx L3052Cert :=
  mkCtx L3052Cert L3052Hlo L3052Hhi L3052Hwlo L3052Hwhi

/-- **The packed terminal accepts `L3052`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3052Term : pCheckTerm L3052W L3052Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3052TermPos : ∀ x ∈ L3052Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3052Ctx) L3052W_le L3052W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3052Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3052Shape pshapes_len)
    L3052Shape hpos hfoldPS L3052Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3052Bank {x : Fin 6 → ℝ} (hx : x ∈ L3052Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3052TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3053 -/

def L3053Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3053Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3053Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3053Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3053Cert : NLICert6 := mkRad2Cert L3053Lo L3053Hi L3053Cq L3053Wq

def L3053W : Fin 6 → PInt := rad2W L3053Cert

theorem L3053W_le : ∀ i, (L3053Cert.wq i).toQ ≤ (L3053W i).toQ := rad2W_le _

theorem L3053W_nonneg : ∀ i, 0 ≤ (L3053Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3053Wq i).toQ := by fin_cases i <;> norm_num [L3053Wq, QR.toQ]
  exact h

theorem L3053Shape : L3053Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3053Hlo : ∀ i, ((L3053Lo i).toQ : ℝ) ≤ ((L3053Cq i).toQ : ℝ) := by
  intro i
  have h : (L3053Lo i).toQ ≤ (L3053Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3053Hhi : ∀ i, ((L3053Cq i).toQ : ℝ) ≤ ((L3053Hi i).toQ : ℝ) := by
  intro i
  have h : (L3053Cq i).toQ ≤ (L3053Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3053Hwlo : ∀ i, ((L3053Cq i).toQ : ℝ) - ((L3053Lo i).toQ : ℝ) ≤ ((L3053Wq i).toQ : ℝ) := by
  intro i
  have h : (L3053Cq i).toQ - (L3053Lo i).toQ ≤ (L3053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3053Hwhi : ∀ i, ((L3053Hi i).toQ : ℝ) - ((L3053Cq i).toQ : ℝ) ≤ ((L3053Wq i).toQ : ℝ) := by
  intro i
  have h : (L3053Hi i).toQ - (L3053Cq i).toQ ≤ (L3053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3053Ctx : NLCtx L3053Cert :=
  mkCtx L3053Cert L3053Hlo L3053Hhi L3053Hwlo L3053Hwhi

/-- **The packed terminal accepts `L3053`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3053Term : pCheckTerm L3053W L3053Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3053TermPos : ∀ x ∈ L3053Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3053Ctx) L3053W_le L3053W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3053Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3053Shape pshapes_len)
    L3053Shape hpos hfoldPS L3053Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3053Bank {x : Fin 6 → ℝ} (hx : x ∈ L3053Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3053TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3054 -/

def L3054Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3054Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3054Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3054Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3054Cert : NLICert6 := mkRad2Cert L3054Lo L3054Hi L3054Cq L3054Wq

def L3054W : Fin 6 → PInt := rad2W L3054Cert

theorem L3054W_le : ∀ i, (L3054Cert.wq i).toQ ≤ (L3054W i).toQ := rad2W_le _

theorem L3054W_nonneg : ∀ i, 0 ≤ (L3054Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3054Wq i).toQ := by fin_cases i <;> norm_num [L3054Wq, QR.toQ]
  exact h

theorem L3054Shape : L3054Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3054Hlo : ∀ i, ((L3054Lo i).toQ : ℝ) ≤ ((L3054Cq i).toQ : ℝ) := by
  intro i
  have h : (L3054Lo i).toQ ≤ (L3054Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3054Hhi : ∀ i, ((L3054Cq i).toQ : ℝ) ≤ ((L3054Hi i).toQ : ℝ) := by
  intro i
  have h : (L3054Cq i).toQ ≤ (L3054Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3054Hwlo : ∀ i, ((L3054Cq i).toQ : ℝ) - ((L3054Lo i).toQ : ℝ) ≤ ((L3054Wq i).toQ : ℝ) := by
  intro i
  have h : (L3054Cq i).toQ - (L3054Lo i).toQ ≤ (L3054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3054Hwhi : ∀ i, ((L3054Hi i).toQ : ℝ) - ((L3054Cq i).toQ : ℝ) ≤ ((L3054Wq i).toQ : ℝ) := by
  intro i
  have h : (L3054Hi i).toQ - (L3054Cq i).toQ ≤ (L3054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3054Ctx : NLCtx L3054Cert :=
  mkCtx L3054Cert L3054Hlo L3054Hhi L3054Hwlo L3054Hwhi

/-- **The packed terminal accepts `L3054`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3054Term : pCheckTerm L3054W L3054Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3054TermPos : ∀ x ∈ L3054Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3054Ctx) L3054W_le L3054W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3054Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3054Shape pshapes_len)
    L3054Shape hpos hfoldPS L3054Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3054Bank {x : Fin 6 → ℝ} (hx : x ∈ L3054Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3054TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3055 -/

def L3055Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3055Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3055Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L3055Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3055Cert : NLICert6 := mkRad2Cert L3055Lo L3055Hi L3055Cq L3055Wq

def L3055W : Fin 6 → PInt := rad2W L3055Cert

theorem L3055W_le : ∀ i, (L3055Cert.wq i).toQ ≤ (L3055W i).toQ := rad2W_le _

theorem L3055W_nonneg : ∀ i, 0 ≤ (L3055Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3055Wq i).toQ := by fin_cases i <;> norm_num [L3055Wq, QR.toQ]
  exact h

theorem L3055Shape : L3055Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3055Hlo : ∀ i, ((L3055Lo i).toQ : ℝ) ≤ ((L3055Cq i).toQ : ℝ) := by
  intro i
  have h : (L3055Lo i).toQ ≤ (L3055Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3055Hhi : ∀ i, ((L3055Cq i).toQ : ℝ) ≤ ((L3055Hi i).toQ : ℝ) := by
  intro i
  have h : (L3055Cq i).toQ ≤ (L3055Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3055Hwlo : ∀ i, ((L3055Cq i).toQ : ℝ) - ((L3055Lo i).toQ : ℝ) ≤ ((L3055Wq i).toQ : ℝ) := by
  intro i
  have h : (L3055Cq i).toQ - (L3055Lo i).toQ ≤ (L3055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3055Hwhi : ∀ i, ((L3055Hi i).toQ : ℝ) - ((L3055Cq i).toQ : ℝ) ≤ ((L3055Wq i).toQ : ℝ) := by
  intro i
  have h : (L3055Hi i).toQ - (L3055Cq i).toQ ≤ (L3055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3055Ctx : NLCtx L3055Cert :=
  mkCtx L3055Cert L3055Hlo L3055Hhi L3055Hwlo L3055Hwhi

/-- **The packed terminal accepts `L3055`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3055Term : pCheckTerm L3055W L3055Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3055TermPos : ∀ x ∈ L3055Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3055Ctx) L3055W_le L3055W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3055Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3055Shape pshapes_len)
    L3055Shape hpos hfoldPS L3055Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3055Bank {x : Fin 6 → ℝ} (hx : x ∈ L3055Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3055TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
