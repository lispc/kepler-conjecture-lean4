/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_076 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1216 -/

def L1216Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1216Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1216Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1216Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1216Cert : NLICert6 := mkRad2Cert L1216Lo L1216Hi L1216Cq L1216Wq

def L1216W : Fin 6 → PInt := rad2W L1216Cert

theorem L1216W_le : ∀ i, (L1216Cert.wq i).toQ ≤ (L1216W i).toQ := rad2W_le _

theorem L1216W_nonneg : ∀ i, 0 ≤ (L1216Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1216Wq i).toQ := by fin_cases i <;> norm_num [L1216Wq, QR.toQ]
  exact h

theorem L1216Shape : L1216Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1216Hlo : ∀ i, ((L1216Lo i).toQ : ℝ) ≤ ((L1216Cq i).toQ : ℝ) := by
  intro i
  have h : (L1216Lo i).toQ ≤ (L1216Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1216Hhi : ∀ i, ((L1216Cq i).toQ : ℝ) ≤ ((L1216Hi i).toQ : ℝ) := by
  intro i
  have h : (L1216Cq i).toQ ≤ (L1216Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1216Hwlo : ∀ i, ((L1216Cq i).toQ : ℝ) - ((L1216Lo i).toQ : ℝ) ≤ ((L1216Wq i).toQ : ℝ) := by
  intro i
  have h : (L1216Cq i).toQ - (L1216Lo i).toQ ≤ (L1216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1216Hwhi : ∀ i, ((L1216Hi i).toQ : ℝ) - ((L1216Cq i).toQ : ℝ) ≤ ((L1216Wq i).toQ : ℝ) := by
  intro i
  have h : (L1216Hi i).toQ - (L1216Cq i).toQ ≤ (L1216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1216Ctx : NLCtx L1216Cert :=
  mkCtx L1216Cert L1216Hlo L1216Hhi L1216Hwlo L1216Hwhi

/-- **The packed terminal accepts `L1216`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1216Term : pCheckTerm L1216W L1216Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1216TermPos : ∀ x ∈ L1216Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1216Ctx) L1216W_le L1216W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1216Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1216Shape pshapes_len)
    L1216Shape hpos hfoldPS L1216Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1216Bank {x : Fin 6 → ℝ} (hx : x ∈ L1216Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1216TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1217 -/

def L1217Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1217Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1217Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1217Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1217Cert : NLICert6 := mkRad2Cert L1217Lo L1217Hi L1217Cq L1217Wq

def L1217W : Fin 6 → PInt := rad2W L1217Cert

theorem L1217W_le : ∀ i, (L1217Cert.wq i).toQ ≤ (L1217W i).toQ := rad2W_le _

theorem L1217W_nonneg : ∀ i, 0 ≤ (L1217Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1217Wq i).toQ := by fin_cases i <;> norm_num [L1217Wq, QR.toQ]
  exact h

theorem L1217Shape : L1217Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1217Hlo : ∀ i, ((L1217Lo i).toQ : ℝ) ≤ ((L1217Cq i).toQ : ℝ) := by
  intro i
  have h : (L1217Lo i).toQ ≤ (L1217Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1217Hhi : ∀ i, ((L1217Cq i).toQ : ℝ) ≤ ((L1217Hi i).toQ : ℝ) := by
  intro i
  have h : (L1217Cq i).toQ ≤ (L1217Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1217Hwlo : ∀ i, ((L1217Cq i).toQ : ℝ) - ((L1217Lo i).toQ : ℝ) ≤ ((L1217Wq i).toQ : ℝ) := by
  intro i
  have h : (L1217Cq i).toQ - (L1217Lo i).toQ ≤ (L1217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1217Hwhi : ∀ i, ((L1217Hi i).toQ : ℝ) - ((L1217Cq i).toQ : ℝ) ≤ ((L1217Wq i).toQ : ℝ) := by
  intro i
  have h : (L1217Hi i).toQ - (L1217Cq i).toQ ≤ (L1217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1217Ctx : NLCtx L1217Cert :=
  mkCtx L1217Cert L1217Hlo L1217Hhi L1217Hwlo L1217Hwhi

/-- **The packed terminal accepts `L1217`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1217Term : pCheckTerm L1217W L1217Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1217TermPos : ∀ x ∈ L1217Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1217Ctx) L1217W_le L1217W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1217Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1217Shape pshapes_len)
    L1217Shape hpos hfoldPS L1217Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1217Bank {x : Fin 6 → ℝ} (hx : x ∈ L1217Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1217TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1218 -/

def L1218Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1218Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1218Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1218Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1218Cert : NLICert6 := mkRad2Cert L1218Lo L1218Hi L1218Cq L1218Wq

def L1218W : Fin 6 → PInt := rad2W L1218Cert

theorem L1218W_le : ∀ i, (L1218Cert.wq i).toQ ≤ (L1218W i).toQ := rad2W_le _

theorem L1218W_nonneg : ∀ i, 0 ≤ (L1218Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1218Wq i).toQ := by fin_cases i <;> norm_num [L1218Wq, QR.toQ]
  exact h

theorem L1218Shape : L1218Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1218Hlo : ∀ i, ((L1218Lo i).toQ : ℝ) ≤ ((L1218Cq i).toQ : ℝ) := by
  intro i
  have h : (L1218Lo i).toQ ≤ (L1218Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1218Hhi : ∀ i, ((L1218Cq i).toQ : ℝ) ≤ ((L1218Hi i).toQ : ℝ) := by
  intro i
  have h : (L1218Cq i).toQ ≤ (L1218Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1218Hwlo : ∀ i, ((L1218Cq i).toQ : ℝ) - ((L1218Lo i).toQ : ℝ) ≤ ((L1218Wq i).toQ : ℝ) := by
  intro i
  have h : (L1218Cq i).toQ - (L1218Lo i).toQ ≤ (L1218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1218Hwhi : ∀ i, ((L1218Hi i).toQ : ℝ) - ((L1218Cq i).toQ : ℝ) ≤ ((L1218Wq i).toQ : ℝ) := by
  intro i
  have h : (L1218Hi i).toQ - (L1218Cq i).toQ ≤ (L1218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1218Ctx : NLCtx L1218Cert :=
  mkCtx L1218Cert L1218Hlo L1218Hhi L1218Hwlo L1218Hwhi

/-- **The packed terminal accepts `L1218`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1218Term : pCheckTerm L1218W L1218Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1218TermPos : ∀ x ∈ L1218Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1218Ctx) L1218W_le L1218W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1218Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1218Shape pshapes_len)
    L1218Shape hpos hfoldPS L1218Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1218Bank {x : Fin 6 → ℝ} (hx : x ∈ L1218Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1218TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1219 -/

def L1219Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1219Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1219Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1219Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1219Cert : NLICert6 := mkRad2Cert L1219Lo L1219Hi L1219Cq L1219Wq

def L1219W : Fin 6 → PInt := rad2W L1219Cert

theorem L1219W_le : ∀ i, (L1219Cert.wq i).toQ ≤ (L1219W i).toQ := rad2W_le _

theorem L1219W_nonneg : ∀ i, 0 ≤ (L1219Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1219Wq i).toQ := by fin_cases i <;> norm_num [L1219Wq, QR.toQ]
  exact h

theorem L1219Shape : L1219Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1219Hlo : ∀ i, ((L1219Lo i).toQ : ℝ) ≤ ((L1219Cq i).toQ : ℝ) := by
  intro i
  have h : (L1219Lo i).toQ ≤ (L1219Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1219Hhi : ∀ i, ((L1219Cq i).toQ : ℝ) ≤ ((L1219Hi i).toQ : ℝ) := by
  intro i
  have h : (L1219Cq i).toQ ≤ (L1219Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1219Hwlo : ∀ i, ((L1219Cq i).toQ : ℝ) - ((L1219Lo i).toQ : ℝ) ≤ ((L1219Wq i).toQ : ℝ) := by
  intro i
  have h : (L1219Cq i).toQ - (L1219Lo i).toQ ≤ (L1219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1219Hwhi : ∀ i, ((L1219Hi i).toQ : ℝ) - ((L1219Cq i).toQ : ℝ) ≤ ((L1219Wq i).toQ : ℝ) := by
  intro i
  have h : (L1219Hi i).toQ - (L1219Cq i).toQ ≤ (L1219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1219Ctx : NLCtx L1219Cert :=
  mkCtx L1219Cert L1219Hlo L1219Hhi L1219Hwlo L1219Hwhi

/-- **The packed terminal accepts `L1219`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1219Term : pCheckTerm L1219W L1219Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1219TermPos : ∀ x ∈ L1219Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1219Ctx) L1219W_le L1219W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1219Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1219Shape pshapes_len)
    L1219Shape hpos hfoldPS L1219Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1219Bank {x : Fin 6 → ℝ} (hx : x ∈ L1219Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1219TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1220 -/

def L1220Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1220Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1220Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1220Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1220Cert : NLICert6 := mkRad2Cert L1220Lo L1220Hi L1220Cq L1220Wq

def L1220W : Fin 6 → PInt := rad2W L1220Cert

theorem L1220W_le : ∀ i, (L1220Cert.wq i).toQ ≤ (L1220W i).toQ := rad2W_le _

theorem L1220W_nonneg : ∀ i, 0 ≤ (L1220Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1220Wq i).toQ := by fin_cases i <;> norm_num [L1220Wq, QR.toQ]
  exact h

theorem L1220Shape : L1220Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1220Hlo : ∀ i, ((L1220Lo i).toQ : ℝ) ≤ ((L1220Cq i).toQ : ℝ) := by
  intro i
  have h : (L1220Lo i).toQ ≤ (L1220Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1220Hhi : ∀ i, ((L1220Cq i).toQ : ℝ) ≤ ((L1220Hi i).toQ : ℝ) := by
  intro i
  have h : (L1220Cq i).toQ ≤ (L1220Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1220Hwlo : ∀ i, ((L1220Cq i).toQ : ℝ) - ((L1220Lo i).toQ : ℝ) ≤ ((L1220Wq i).toQ : ℝ) := by
  intro i
  have h : (L1220Cq i).toQ - (L1220Lo i).toQ ≤ (L1220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1220Hwhi : ∀ i, ((L1220Hi i).toQ : ℝ) - ((L1220Cq i).toQ : ℝ) ≤ ((L1220Wq i).toQ : ℝ) := by
  intro i
  have h : (L1220Hi i).toQ - (L1220Cq i).toQ ≤ (L1220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1220Ctx : NLCtx L1220Cert :=
  mkCtx L1220Cert L1220Hlo L1220Hhi L1220Hwlo L1220Hwhi

/-- **The packed terminal accepts `L1220`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1220Term : pCheckTerm L1220W L1220Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1220TermPos : ∀ x ∈ L1220Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1220Ctx) L1220W_le L1220W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1220Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1220Shape pshapes_len)
    L1220Shape hpos hfoldPS L1220Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1220Bank {x : Fin 6 → ℝ} (hx : x ∈ L1220Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1220TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1221 -/

def L1221Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1221Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1221Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1221Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1221Cert : NLICert6 := mkRad2Cert L1221Lo L1221Hi L1221Cq L1221Wq

def L1221W : Fin 6 → PInt := rad2W L1221Cert

theorem L1221W_le : ∀ i, (L1221Cert.wq i).toQ ≤ (L1221W i).toQ := rad2W_le _

theorem L1221W_nonneg : ∀ i, 0 ≤ (L1221Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1221Wq i).toQ := by fin_cases i <;> norm_num [L1221Wq, QR.toQ]
  exact h

theorem L1221Shape : L1221Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1221Hlo : ∀ i, ((L1221Lo i).toQ : ℝ) ≤ ((L1221Cq i).toQ : ℝ) := by
  intro i
  have h : (L1221Lo i).toQ ≤ (L1221Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1221Hhi : ∀ i, ((L1221Cq i).toQ : ℝ) ≤ ((L1221Hi i).toQ : ℝ) := by
  intro i
  have h : (L1221Cq i).toQ ≤ (L1221Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1221Hwlo : ∀ i, ((L1221Cq i).toQ : ℝ) - ((L1221Lo i).toQ : ℝ) ≤ ((L1221Wq i).toQ : ℝ) := by
  intro i
  have h : (L1221Cq i).toQ - (L1221Lo i).toQ ≤ (L1221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1221Hwhi : ∀ i, ((L1221Hi i).toQ : ℝ) - ((L1221Cq i).toQ : ℝ) ≤ ((L1221Wq i).toQ : ℝ) := by
  intro i
  have h : (L1221Hi i).toQ - (L1221Cq i).toQ ≤ (L1221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1221Ctx : NLCtx L1221Cert :=
  mkCtx L1221Cert L1221Hlo L1221Hhi L1221Hwlo L1221Hwhi

/-- **The packed terminal accepts `L1221`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1221Term : pCheckTerm L1221W L1221Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1221TermPos : ∀ x ∈ L1221Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1221Ctx) L1221W_le L1221W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1221Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1221Shape pshapes_len)
    L1221Shape hpos hfoldPS L1221Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1221Bank {x : Fin 6 → ℝ} (hx : x ∈ L1221Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1221TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1222 -/

def L1222Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1222Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1222Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1222Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1222Cert : NLICert6 := mkRad2Cert L1222Lo L1222Hi L1222Cq L1222Wq

def L1222W : Fin 6 → PInt := rad2W L1222Cert

theorem L1222W_le : ∀ i, (L1222Cert.wq i).toQ ≤ (L1222W i).toQ := rad2W_le _

theorem L1222W_nonneg : ∀ i, 0 ≤ (L1222Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1222Wq i).toQ := by fin_cases i <;> norm_num [L1222Wq, QR.toQ]
  exact h

theorem L1222Shape : L1222Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1222Hlo : ∀ i, ((L1222Lo i).toQ : ℝ) ≤ ((L1222Cq i).toQ : ℝ) := by
  intro i
  have h : (L1222Lo i).toQ ≤ (L1222Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1222Hhi : ∀ i, ((L1222Cq i).toQ : ℝ) ≤ ((L1222Hi i).toQ : ℝ) := by
  intro i
  have h : (L1222Cq i).toQ ≤ (L1222Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1222Hwlo : ∀ i, ((L1222Cq i).toQ : ℝ) - ((L1222Lo i).toQ : ℝ) ≤ ((L1222Wq i).toQ : ℝ) := by
  intro i
  have h : (L1222Cq i).toQ - (L1222Lo i).toQ ≤ (L1222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1222Hwhi : ∀ i, ((L1222Hi i).toQ : ℝ) - ((L1222Cq i).toQ : ℝ) ≤ ((L1222Wq i).toQ : ℝ) := by
  intro i
  have h : (L1222Hi i).toQ - (L1222Cq i).toQ ≤ (L1222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1222Ctx : NLCtx L1222Cert :=
  mkCtx L1222Cert L1222Hlo L1222Hhi L1222Hwlo L1222Hwhi

/-- **The packed terminal accepts `L1222`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1222Term : pCheckTerm L1222W L1222Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1222TermPos : ∀ x ∈ L1222Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1222Ctx) L1222W_le L1222W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1222Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1222Shape pshapes_len)
    L1222Shape hpos hfoldPS L1222Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1222Bank {x : Fin 6 → ℝ} (hx : x ∈ L1222Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1222TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1223 -/

def L1223Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1223Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1223Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1223Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1223Cert : NLICert6 := mkRad2Cert L1223Lo L1223Hi L1223Cq L1223Wq

def L1223W : Fin 6 → PInt := rad2W L1223Cert

theorem L1223W_le : ∀ i, (L1223Cert.wq i).toQ ≤ (L1223W i).toQ := rad2W_le _

theorem L1223W_nonneg : ∀ i, 0 ≤ (L1223Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1223Wq i).toQ := by fin_cases i <;> norm_num [L1223Wq, QR.toQ]
  exact h

theorem L1223Shape : L1223Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1223Hlo : ∀ i, ((L1223Lo i).toQ : ℝ) ≤ ((L1223Cq i).toQ : ℝ) := by
  intro i
  have h : (L1223Lo i).toQ ≤ (L1223Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1223Hhi : ∀ i, ((L1223Cq i).toQ : ℝ) ≤ ((L1223Hi i).toQ : ℝ) := by
  intro i
  have h : (L1223Cq i).toQ ≤ (L1223Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1223Hwlo : ∀ i, ((L1223Cq i).toQ : ℝ) - ((L1223Lo i).toQ : ℝ) ≤ ((L1223Wq i).toQ : ℝ) := by
  intro i
  have h : (L1223Cq i).toQ - (L1223Lo i).toQ ≤ (L1223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1223Hwhi : ∀ i, ((L1223Hi i).toQ : ℝ) - ((L1223Cq i).toQ : ℝ) ≤ ((L1223Wq i).toQ : ℝ) := by
  intro i
  have h : (L1223Hi i).toQ - (L1223Cq i).toQ ≤ (L1223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1223Ctx : NLCtx L1223Cert :=
  mkCtx L1223Cert L1223Hlo L1223Hhi L1223Hwlo L1223Hwhi

/-- **The packed terminal accepts `L1223`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1223Term : pCheckTerm L1223W L1223Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1223TermPos : ∀ x ∈ L1223Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1223Ctx) L1223W_le L1223W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1223Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1223Shape pshapes_len)
    L1223Shape hpos hfoldPS L1223Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1223Bank {x : Fin 6 → ℝ} (hx : x ∈ L1223Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1223TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1224 -/

def L1224Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1224Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1224Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1224Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1224Cert : NLICert6 := mkRad2Cert L1224Lo L1224Hi L1224Cq L1224Wq

def L1224W : Fin 6 → PInt := rad2W L1224Cert

theorem L1224W_le : ∀ i, (L1224Cert.wq i).toQ ≤ (L1224W i).toQ := rad2W_le _

theorem L1224W_nonneg : ∀ i, 0 ≤ (L1224Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1224Wq i).toQ := by fin_cases i <;> norm_num [L1224Wq, QR.toQ]
  exact h

theorem L1224Shape : L1224Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1224Hlo : ∀ i, ((L1224Lo i).toQ : ℝ) ≤ ((L1224Cq i).toQ : ℝ) := by
  intro i
  have h : (L1224Lo i).toQ ≤ (L1224Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1224Hhi : ∀ i, ((L1224Cq i).toQ : ℝ) ≤ ((L1224Hi i).toQ : ℝ) := by
  intro i
  have h : (L1224Cq i).toQ ≤ (L1224Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1224Hwlo : ∀ i, ((L1224Cq i).toQ : ℝ) - ((L1224Lo i).toQ : ℝ) ≤ ((L1224Wq i).toQ : ℝ) := by
  intro i
  have h : (L1224Cq i).toQ - (L1224Lo i).toQ ≤ (L1224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1224Hwhi : ∀ i, ((L1224Hi i).toQ : ℝ) - ((L1224Cq i).toQ : ℝ) ≤ ((L1224Wq i).toQ : ℝ) := by
  intro i
  have h : (L1224Hi i).toQ - (L1224Cq i).toQ ≤ (L1224Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1224Ctx : NLCtx L1224Cert :=
  mkCtx L1224Cert L1224Hlo L1224Hhi L1224Hwlo L1224Hwhi

/-- **The packed terminal accepts `L1224`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1224Term : pCheckTerm L1224W L1224Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1224TermPos : ∀ x ∈ L1224Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1224Ctx) L1224W_le L1224W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1224Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1224Shape pshapes_len)
    L1224Shape hpos hfoldPS L1224Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1224Bank {x : Fin 6 → ℝ} (hx : x ∈ L1224Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1224TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1225 -/

def L1225Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1225Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1225Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1225Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1225Cert : NLICert6 := mkRad2Cert L1225Lo L1225Hi L1225Cq L1225Wq

def L1225W : Fin 6 → PInt := rad2W L1225Cert

theorem L1225W_le : ∀ i, (L1225Cert.wq i).toQ ≤ (L1225W i).toQ := rad2W_le _

theorem L1225W_nonneg : ∀ i, 0 ≤ (L1225Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1225Wq i).toQ := by fin_cases i <;> norm_num [L1225Wq, QR.toQ]
  exact h

theorem L1225Shape : L1225Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1225Hlo : ∀ i, ((L1225Lo i).toQ : ℝ) ≤ ((L1225Cq i).toQ : ℝ) := by
  intro i
  have h : (L1225Lo i).toQ ≤ (L1225Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1225Hhi : ∀ i, ((L1225Cq i).toQ : ℝ) ≤ ((L1225Hi i).toQ : ℝ) := by
  intro i
  have h : (L1225Cq i).toQ ≤ (L1225Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1225Hwlo : ∀ i, ((L1225Cq i).toQ : ℝ) - ((L1225Lo i).toQ : ℝ) ≤ ((L1225Wq i).toQ : ℝ) := by
  intro i
  have h : (L1225Cq i).toQ - (L1225Lo i).toQ ≤ (L1225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1225Hwhi : ∀ i, ((L1225Hi i).toQ : ℝ) - ((L1225Cq i).toQ : ℝ) ≤ ((L1225Wq i).toQ : ℝ) := by
  intro i
  have h : (L1225Hi i).toQ - (L1225Cq i).toQ ≤ (L1225Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1225Ctx : NLCtx L1225Cert :=
  mkCtx L1225Cert L1225Hlo L1225Hhi L1225Hwlo L1225Hwhi

/-- **The packed terminal accepts `L1225`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1225Term : pCheckTerm L1225W L1225Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1225TermPos : ∀ x ∈ L1225Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1225Ctx) L1225W_le L1225W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1225Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1225Shape pshapes_len)
    L1225Shape hpos hfoldPS L1225Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1225Bank {x : Fin 6 → ℝ} (hx : x ∈ L1225Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1225TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1226 -/

def L1226Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1226Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1226Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1226Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1226Cert : NLICert6 := mkRad2Cert L1226Lo L1226Hi L1226Cq L1226Wq

def L1226W : Fin 6 → PInt := rad2W L1226Cert

theorem L1226W_le : ∀ i, (L1226Cert.wq i).toQ ≤ (L1226W i).toQ := rad2W_le _

theorem L1226W_nonneg : ∀ i, 0 ≤ (L1226Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1226Wq i).toQ := by fin_cases i <;> norm_num [L1226Wq, QR.toQ]
  exact h

theorem L1226Shape : L1226Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1226Hlo : ∀ i, ((L1226Lo i).toQ : ℝ) ≤ ((L1226Cq i).toQ : ℝ) := by
  intro i
  have h : (L1226Lo i).toQ ≤ (L1226Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1226Hhi : ∀ i, ((L1226Cq i).toQ : ℝ) ≤ ((L1226Hi i).toQ : ℝ) := by
  intro i
  have h : (L1226Cq i).toQ ≤ (L1226Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1226Hwlo : ∀ i, ((L1226Cq i).toQ : ℝ) - ((L1226Lo i).toQ : ℝ) ≤ ((L1226Wq i).toQ : ℝ) := by
  intro i
  have h : (L1226Cq i).toQ - (L1226Lo i).toQ ≤ (L1226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1226Hwhi : ∀ i, ((L1226Hi i).toQ : ℝ) - ((L1226Cq i).toQ : ℝ) ≤ ((L1226Wq i).toQ : ℝ) := by
  intro i
  have h : (L1226Hi i).toQ - (L1226Cq i).toQ ≤ (L1226Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1226Ctx : NLCtx L1226Cert :=
  mkCtx L1226Cert L1226Hlo L1226Hhi L1226Hwlo L1226Hwhi

/-- **The packed terminal accepts `L1226`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1226Term : pCheckTerm L1226W L1226Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1226TermPos : ∀ x ∈ L1226Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1226Ctx) L1226W_le L1226W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1226Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1226Shape pshapes_len)
    L1226Shape hpos hfoldPS L1226Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1226Bank {x : Fin 6 → ℝ} (hx : x ∈ L1226Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1226TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1227 -/

def L1227Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1227Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1227Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1227Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1227Cert : NLICert6 := mkRad2Cert L1227Lo L1227Hi L1227Cq L1227Wq

def L1227W : Fin 6 → PInt := rad2W L1227Cert

theorem L1227W_le : ∀ i, (L1227Cert.wq i).toQ ≤ (L1227W i).toQ := rad2W_le _

theorem L1227W_nonneg : ∀ i, 0 ≤ (L1227Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1227Wq i).toQ := by fin_cases i <;> norm_num [L1227Wq, QR.toQ]
  exact h

theorem L1227Shape : L1227Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1227Hlo : ∀ i, ((L1227Lo i).toQ : ℝ) ≤ ((L1227Cq i).toQ : ℝ) := by
  intro i
  have h : (L1227Lo i).toQ ≤ (L1227Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1227Hhi : ∀ i, ((L1227Cq i).toQ : ℝ) ≤ ((L1227Hi i).toQ : ℝ) := by
  intro i
  have h : (L1227Cq i).toQ ≤ (L1227Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1227Hwlo : ∀ i, ((L1227Cq i).toQ : ℝ) - ((L1227Lo i).toQ : ℝ) ≤ ((L1227Wq i).toQ : ℝ) := by
  intro i
  have h : (L1227Cq i).toQ - (L1227Lo i).toQ ≤ (L1227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1227Hwhi : ∀ i, ((L1227Hi i).toQ : ℝ) - ((L1227Cq i).toQ : ℝ) ≤ ((L1227Wq i).toQ : ℝ) := by
  intro i
  have h : (L1227Hi i).toQ - (L1227Cq i).toQ ≤ (L1227Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1227Ctx : NLCtx L1227Cert :=
  mkCtx L1227Cert L1227Hlo L1227Hhi L1227Hwlo L1227Hwhi

/-- **The packed terminal accepts `L1227`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1227Term : pCheckTerm L1227W L1227Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1227TermPos : ∀ x ∈ L1227Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1227Ctx) L1227W_le L1227W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1227Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1227Shape pshapes_len)
    L1227Shape hpos hfoldPS L1227Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1227Bank {x : Fin 6 → ℝ} (hx : x ∈ L1227Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1227TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1228 -/

def L1228Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1228Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1228Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1228Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1228Cert : NLICert6 := mkRad2Cert L1228Lo L1228Hi L1228Cq L1228Wq

def L1228W : Fin 6 → PInt := rad2W L1228Cert

theorem L1228W_le : ∀ i, (L1228Cert.wq i).toQ ≤ (L1228W i).toQ := rad2W_le _

theorem L1228W_nonneg : ∀ i, 0 ≤ (L1228Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1228Wq i).toQ := by fin_cases i <;> norm_num [L1228Wq, QR.toQ]
  exact h

theorem L1228Shape : L1228Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1228Hlo : ∀ i, ((L1228Lo i).toQ : ℝ) ≤ ((L1228Cq i).toQ : ℝ) := by
  intro i
  have h : (L1228Lo i).toQ ≤ (L1228Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1228Hhi : ∀ i, ((L1228Cq i).toQ : ℝ) ≤ ((L1228Hi i).toQ : ℝ) := by
  intro i
  have h : (L1228Cq i).toQ ≤ (L1228Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1228Hwlo : ∀ i, ((L1228Cq i).toQ : ℝ) - ((L1228Lo i).toQ : ℝ) ≤ ((L1228Wq i).toQ : ℝ) := by
  intro i
  have h : (L1228Cq i).toQ - (L1228Lo i).toQ ≤ (L1228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1228Hwhi : ∀ i, ((L1228Hi i).toQ : ℝ) - ((L1228Cq i).toQ : ℝ) ≤ ((L1228Wq i).toQ : ℝ) := by
  intro i
  have h : (L1228Hi i).toQ - (L1228Cq i).toQ ≤ (L1228Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1228Ctx : NLCtx L1228Cert :=
  mkCtx L1228Cert L1228Hlo L1228Hhi L1228Hwlo L1228Hwhi

/-- **The packed terminal accepts `L1228`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1228Term : pCheckTerm L1228W L1228Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1228TermPos : ∀ x ∈ L1228Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1228Ctx) L1228W_le L1228W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1228Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1228Shape pshapes_len)
    L1228Shape hpos hfoldPS L1228Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1228Bank {x : Fin 6 → ℝ} (hx : x ∈ L1228Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1228TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1229 -/

def L1229Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1229Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1229Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1229Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1229Cert : NLICert6 := mkRad2Cert L1229Lo L1229Hi L1229Cq L1229Wq

def L1229W : Fin 6 → PInt := rad2W L1229Cert

theorem L1229W_le : ∀ i, (L1229Cert.wq i).toQ ≤ (L1229W i).toQ := rad2W_le _

theorem L1229W_nonneg : ∀ i, 0 ≤ (L1229Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1229Wq i).toQ := by fin_cases i <;> norm_num [L1229Wq, QR.toQ]
  exact h

theorem L1229Shape : L1229Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1229Hlo : ∀ i, ((L1229Lo i).toQ : ℝ) ≤ ((L1229Cq i).toQ : ℝ) := by
  intro i
  have h : (L1229Lo i).toQ ≤ (L1229Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1229Hhi : ∀ i, ((L1229Cq i).toQ : ℝ) ≤ ((L1229Hi i).toQ : ℝ) := by
  intro i
  have h : (L1229Cq i).toQ ≤ (L1229Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1229Hwlo : ∀ i, ((L1229Cq i).toQ : ℝ) - ((L1229Lo i).toQ : ℝ) ≤ ((L1229Wq i).toQ : ℝ) := by
  intro i
  have h : (L1229Cq i).toQ - (L1229Lo i).toQ ≤ (L1229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1229Hwhi : ∀ i, ((L1229Hi i).toQ : ℝ) - ((L1229Cq i).toQ : ℝ) ≤ ((L1229Wq i).toQ : ℝ) := by
  intro i
  have h : (L1229Hi i).toQ - (L1229Cq i).toQ ≤ (L1229Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1229Ctx : NLCtx L1229Cert :=
  mkCtx L1229Cert L1229Hlo L1229Hhi L1229Hwlo L1229Hwhi

/-- **The packed terminal accepts `L1229`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1229Term : pCheckTerm L1229W L1229Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1229TermPos : ∀ x ∈ L1229Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1229Ctx) L1229W_le L1229W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1229Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1229Shape pshapes_len)
    L1229Shape hpos hfoldPS L1229Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1229Bank {x : Fin 6 → ℝ} (hx : x ∈ L1229Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1229TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1230 -/

def L1230Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1230Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1230Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1230Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1230Cert : NLICert6 := mkRad2Cert L1230Lo L1230Hi L1230Cq L1230Wq

def L1230W : Fin 6 → PInt := rad2W L1230Cert

theorem L1230W_le : ∀ i, (L1230Cert.wq i).toQ ≤ (L1230W i).toQ := rad2W_le _

theorem L1230W_nonneg : ∀ i, 0 ≤ (L1230Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1230Wq i).toQ := by fin_cases i <;> norm_num [L1230Wq, QR.toQ]
  exact h

theorem L1230Shape : L1230Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1230Hlo : ∀ i, ((L1230Lo i).toQ : ℝ) ≤ ((L1230Cq i).toQ : ℝ) := by
  intro i
  have h : (L1230Lo i).toQ ≤ (L1230Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1230Hhi : ∀ i, ((L1230Cq i).toQ : ℝ) ≤ ((L1230Hi i).toQ : ℝ) := by
  intro i
  have h : (L1230Cq i).toQ ≤ (L1230Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1230Hwlo : ∀ i, ((L1230Cq i).toQ : ℝ) - ((L1230Lo i).toQ : ℝ) ≤ ((L1230Wq i).toQ : ℝ) := by
  intro i
  have h : (L1230Cq i).toQ - (L1230Lo i).toQ ≤ (L1230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1230Hwhi : ∀ i, ((L1230Hi i).toQ : ℝ) - ((L1230Cq i).toQ : ℝ) ≤ ((L1230Wq i).toQ : ℝ) := by
  intro i
  have h : (L1230Hi i).toQ - (L1230Cq i).toQ ≤ (L1230Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1230Ctx : NLCtx L1230Cert :=
  mkCtx L1230Cert L1230Hlo L1230Hhi L1230Hwlo L1230Hwhi

/-- **The packed terminal accepts `L1230`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1230Term : pCheckTerm L1230W L1230Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1230TermPos : ∀ x ∈ L1230Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1230Ctx) L1230W_le L1230W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1230Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1230Shape pshapes_len)
    L1230Shape hpos hfoldPS L1230Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1230Bank {x : Fin 6 → ℝ} (hx : x ∈ L1230Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1230TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1231 -/

def L1231Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1231Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1231Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1231Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1231Cert : NLICert6 := mkRad2Cert L1231Lo L1231Hi L1231Cq L1231Wq

def L1231W : Fin 6 → PInt := rad2W L1231Cert

theorem L1231W_le : ∀ i, (L1231Cert.wq i).toQ ≤ (L1231W i).toQ := rad2W_le _

theorem L1231W_nonneg : ∀ i, 0 ≤ (L1231Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1231Wq i).toQ := by fin_cases i <;> norm_num [L1231Wq, QR.toQ]
  exact h

theorem L1231Shape : L1231Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1231Hlo : ∀ i, ((L1231Lo i).toQ : ℝ) ≤ ((L1231Cq i).toQ : ℝ) := by
  intro i
  have h : (L1231Lo i).toQ ≤ (L1231Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1231Hhi : ∀ i, ((L1231Cq i).toQ : ℝ) ≤ ((L1231Hi i).toQ : ℝ) := by
  intro i
  have h : (L1231Cq i).toQ ≤ (L1231Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1231Hwlo : ∀ i, ((L1231Cq i).toQ : ℝ) - ((L1231Lo i).toQ : ℝ) ≤ ((L1231Wq i).toQ : ℝ) := by
  intro i
  have h : (L1231Cq i).toQ - (L1231Lo i).toQ ≤ (L1231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1231Hwhi : ∀ i, ((L1231Hi i).toQ : ℝ) - ((L1231Cq i).toQ : ℝ) ≤ ((L1231Wq i).toQ : ℝ) := by
  intro i
  have h : (L1231Hi i).toQ - (L1231Cq i).toQ ≤ (L1231Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1231Ctx : NLCtx L1231Cert :=
  mkCtx L1231Cert L1231Hlo L1231Hhi L1231Hwlo L1231Hwhi

/-- **The packed terminal accepts `L1231`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1231Term : pCheckTerm L1231W L1231Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1231TermPos : ∀ x ∈ L1231Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1231Ctx) L1231W_le L1231W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1231Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1231Shape pshapes_len)
    L1231Shape hpos hfoldPS L1231Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1231Bank {x : Fin 6 → ℝ} (hx : x ∈ L1231Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1231TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
