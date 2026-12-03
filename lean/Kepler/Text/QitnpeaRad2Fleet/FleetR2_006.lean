/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_006 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0096 -/

def L0096Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0096Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0096Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0096Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0096Cert : NLICert6 := mkRad2Cert L0096Lo L0096Hi L0096Cq L0096Wq

def L0096W : Fin 6 → PInt := rad2W L0096Cert

theorem L0096W_le : ∀ i, (L0096Cert.wq i).toQ ≤ (L0096W i).toQ := rad2W_le _

theorem L0096W_nonneg : ∀ i, 0 ≤ (L0096Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0096Wq i).toQ := by fin_cases i <;> norm_num [L0096Wq, QR.toQ]
  exact h

theorem L0096Shape : L0096Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0096Hlo : ∀ i, ((L0096Lo i).toQ : ℝ) ≤ ((L0096Cq i).toQ : ℝ) := by
  intro i
  have h : (L0096Lo i).toQ ≤ (L0096Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0096Hhi : ∀ i, ((L0096Cq i).toQ : ℝ) ≤ ((L0096Hi i).toQ : ℝ) := by
  intro i
  have h : (L0096Cq i).toQ ≤ (L0096Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0096Hwlo : ∀ i, ((L0096Cq i).toQ : ℝ) - ((L0096Lo i).toQ : ℝ) ≤ ((L0096Wq i).toQ : ℝ) := by
  intro i
  have h : (L0096Cq i).toQ - (L0096Lo i).toQ ≤ (L0096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0096Hwhi : ∀ i, ((L0096Hi i).toQ : ℝ) - ((L0096Cq i).toQ : ℝ) ≤ ((L0096Wq i).toQ : ℝ) := by
  intro i
  have h : (L0096Hi i).toQ - (L0096Cq i).toQ ≤ (L0096Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0096Ctx : NLCtx L0096Cert :=
  mkCtx L0096Cert L0096Hlo L0096Hhi L0096Hwlo L0096Hwhi

/-- **The packed terminal accepts `L0096`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0096Term : pCheckTerm L0096W L0096Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0096TermPos : ∀ x ∈ L0096Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0096Ctx) L0096W_le L0096W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0096Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0096Shape pshapes_len)
    L0096Shape hpos hfoldPS L0096Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0096Bank {x : Fin 6 → ℝ} (hx : x ∈ L0096Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0096TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0097 -/

def L0097Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0097Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0097Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0097Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0097Cert : NLICert6 := mkRad2Cert L0097Lo L0097Hi L0097Cq L0097Wq

def L0097W : Fin 6 → PInt := rad2W L0097Cert

theorem L0097W_le : ∀ i, (L0097Cert.wq i).toQ ≤ (L0097W i).toQ := rad2W_le _

theorem L0097W_nonneg : ∀ i, 0 ≤ (L0097Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0097Wq i).toQ := by fin_cases i <;> norm_num [L0097Wq, QR.toQ]
  exact h

theorem L0097Shape : L0097Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0097Hlo : ∀ i, ((L0097Lo i).toQ : ℝ) ≤ ((L0097Cq i).toQ : ℝ) := by
  intro i
  have h : (L0097Lo i).toQ ≤ (L0097Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0097Hhi : ∀ i, ((L0097Cq i).toQ : ℝ) ≤ ((L0097Hi i).toQ : ℝ) := by
  intro i
  have h : (L0097Cq i).toQ ≤ (L0097Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0097Hwlo : ∀ i, ((L0097Cq i).toQ : ℝ) - ((L0097Lo i).toQ : ℝ) ≤ ((L0097Wq i).toQ : ℝ) := by
  intro i
  have h : (L0097Cq i).toQ - (L0097Lo i).toQ ≤ (L0097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0097Hwhi : ∀ i, ((L0097Hi i).toQ : ℝ) - ((L0097Cq i).toQ : ℝ) ≤ ((L0097Wq i).toQ : ℝ) := by
  intro i
  have h : (L0097Hi i).toQ - (L0097Cq i).toQ ≤ (L0097Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0097Ctx : NLCtx L0097Cert :=
  mkCtx L0097Cert L0097Hlo L0097Hhi L0097Hwlo L0097Hwhi

/-- **The packed terminal accepts `L0097`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0097Term : pCheckTerm L0097W L0097Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0097TermPos : ∀ x ∈ L0097Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0097Ctx) L0097W_le L0097W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0097Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0097Shape pshapes_len)
    L0097Shape hpos hfoldPS L0097Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0097Bank {x : Fin 6 → ℝ} (hx : x ∈ L0097Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0097TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0098 -/

def L0098Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0098Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0098Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0098Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0098Cert : NLICert6 := mkRad2Cert L0098Lo L0098Hi L0098Cq L0098Wq

def L0098W : Fin 6 → PInt := rad2W L0098Cert

theorem L0098W_le : ∀ i, (L0098Cert.wq i).toQ ≤ (L0098W i).toQ := rad2W_le _

theorem L0098W_nonneg : ∀ i, 0 ≤ (L0098Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0098Wq i).toQ := by fin_cases i <;> norm_num [L0098Wq, QR.toQ]
  exact h

theorem L0098Shape : L0098Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0098Hlo : ∀ i, ((L0098Lo i).toQ : ℝ) ≤ ((L0098Cq i).toQ : ℝ) := by
  intro i
  have h : (L0098Lo i).toQ ≤ (L0098Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0098Hhi : ∀ i, ((L0098Cq i).toQ : ℝ) ≤ ((L0098Hi i).toQ : ℝ) := by
  intro i
  have h : (L0098Cq i).toQ ≤ (L0098Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0098Hwlo : ∀ i, ((L0098Cq i).toQ : ℝ) - ((L0098Lo i).toQ : ℝ) ≤ ((L0098Wq i).toQ : ℝ) := by
  intro i
  have h : (L0098Cq i).toQ - (L0098Lo i).toQ ≤ (L0098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0098Hwhi : ∀ i, ((L0098Hi i).toQ : ℝ) - ((L0098Cq i).toQ : ℝ) ≤ ((L0098Wq i).toQ : ℝ) := by
  intro i
  have h : (L0098Hi i).toQ - (L0098Cq i).toQ ≤ (L0098Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0098Ctx : NLCtx L0098Cert :=
  mkCtx L0098Cert L0098Hlo L0098Hhi L0098Hwlo L0098Hwhi

/-- **The packed terminal accepts `L0098`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0098Term : pCheckTerm L0098W L0098Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0098TermPos : ∀ x ∈ L0098Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0098Ctx) L0098W_le L0098W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0098Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0098Shape pshapes_len)
    L0098Shape hpos hfoldPS L0098Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0098Bank {x : Fin 6 → ℝ} (hx : x ∈ L0098Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0098TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0099 -/

def L0099Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0099Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0099Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0099Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0099Cert : NLICert6 := mkRad2Cert L0099Lo L0099Hi L0099Cq L0099Wq

def L0099W : Fin 6 → PInt := rad2W L0099Cert

theorem L0099W_le : ∀ i, (L0099Cert.wq i).toQ ≤ (L0099W i).toQ := rad2W_le _

theorem L0099W_nonneg : ∀ i, 0 ≤ (L0099Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0099Wq i).toQ := by fin_cases i <;> norm_num [L0099Wq, QR.toQ]
  exact h

theorem L0099Shape : L0099Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0099Hlo : ∀ i, ((L0099Lo i).toQ : ℝ) ≤ ((L0099Cq i).toQ : ℝ) := by
  intro i
  have h : (L0099Lo i).toQ ≤ (L0099Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0099Hhi : ∀ i, ((L0099Cq i).toQ : ℝ) ≤ ((L0099Hi i).toQ : ℝ) := by
  intro i
  have h : (L0099Cq i).toQ ≤ (L0099Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0099Hwlo : ∀ i, ((L0099Cq i).toQ : ℝ) - ((L0099Lo i).toQ : ℝ) ≤ ((L0099Wq i).toQ : ℝ) := by
  intro i
  have h : (L0099Cq i).toQ - (L0099Lo i).toQ ≤ (L0099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0099Hwhi : ∀ i, ((L0099Hi i).toQ : ℝ) - ((L0099Cq i).toQ : ℝ) ≤ ((L0099Wq i).toQ : ℝ) := by
  intro i
  have h : (L0099Hi i).toQ - (L0099Cq i).toQ ≤ (L0099Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0099Ctx : NLCtx L0099Cert :=
  mkCtx L0099Cert L0099Hlo L0099Hhi L0099Hwlo L0099Hwhi

/-- **The packed terminal accepts `L0099`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0099Term : pCheckTerm L0099W L0099Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0099TermPos : ∀ x ∈ L0099Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0099Ctx) L0099W_le L0099W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0099Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0099Shape pshapes_len)
    L0099Shape hpos hfoldPS L0099Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0099Bank {x : Fin 6 → ℝ} (hx : x ∈ L0099Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0099TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0100 -/

def L0100Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0100Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0100Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0100Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0100Cert : NLICert6 := mkRad2Cert L0100Lo L0100Hi L0100Cq L0100Wq

def L0100W : Fin 6 → PInt := rad2W L0100Cert

theorem L0100W_le : ∀ i, (L0100Cert.wq i).toQ ≤ (L0100W i).toQ := rad2W_le _

theorem L0100W_nonneg : ∀ i, 0 ≤ (L0100Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0100Wq i).toQ := by fin_cases i <;> norm_num [L0100Wq, QR.toQ]
  exact h

theorem L0100Shape : L0100Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0100Hlo : ∀ i, ((L0100Lo i).toQ : ℝ) ≤ ((L0100Cq i).toQ : ℝ) := by
  intro i
  have h : (L0100Lo i).toQ ≤ (L0100Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0100Hhi : ∀ i, ((L0100Cq i).toQ : ℝ) ≤ ((L0100Hi i).toQ : ℝ) := by
  intro i
  have h : (L0100Cq i).toQ ≤ (L0100Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0100Hwlo : ∀ i, ((L0100Cq i).toQ : ℝ) - ((L0100Lo i).toQ : ℝ) ≤ ((L0100Wq i).toQ : ℝ) := by
  intro i
  have h : (L0100Cq i).toQ - (L0100Lo i).toQ ≤ (L0100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0100Hwhi : ∀ i, ((L0100Hi i).toQ : ℝ) - ((L0100Cq i).toQ : ℝ) ≤ ((L0100Wq i).toQ : ℝ) := by
  intro i
  have h : (L0100Hi i).toQ - (L0100Cq i).toQ ≤ (L0100Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0100Ctx : NLCtx L0100Cert :=
  mkCtx L0100Cert L0100Hlo L0100Hhi L0100Hwlo L0100Hwhi

/-- **The packed terminal accepts `L0100`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0100Term : pCheckTerm L0100W L0100Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0100TermPos : ∀ x ∈ L0100Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0100Ctx) L0100W_le L0100W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0100Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0100Shape pshapes_len)
    L0100Shape hpos hfoldPS L0100Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0100Bank {x : Fin 6 → ℝ} (hx : x ∈ L0100Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0100TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0101 -/

def L0101Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0101Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0101Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0101Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0101Cert : NLICert6 := mkRad2Cert L0101Lo L0101Hi L0101Cq L0101Wq

def L0101W : Fin 6 → PInt := rad2W L0101Cert

theorem L0101W_le : ∀ i, (L0101Cert.wq i).toQ ≤ (L0101W i).toQ := rad2W_le _

theorem L0101W_nonneg : ∀ i, 0 ≤ (L0101Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0101Wq i).toQ := by fin_cases i <;> norm_num [L0101Wq, QR.toQ]
  exact h

theorem L0101Shape : L0101Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0101Hlo : ∀ i, ((L0101Lo i).toQ : ℝ) ≤ ((L0101Cq i).toQ : ℝ) := by
  intro i
  have h : (L0101Lo i).toQ ≤ (L0101Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0101Hhi : ∀ i, ((L0101Cq i).toQ : ℝ) ≤ ((L0101Hi i).toQ : ℝ) := by
  intro i
  have h : (L0101Cq i).toQ ≤ (L0101Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0101Hwlo : ∀ i, ((L0101Cq i).toQ : ℝ) - ((L0101Lo i).toQ : ℝ) ≤ ((L0101Wq i).toQ : ℝ) := by
  intro i
  have h : (L0101Cq i).toQ - (L0101Lo i).toQ ≤ (L0101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0101Hwhi : ∀ i, ((L0101Hi i).toQ : ℝ) - ((L0101Cq i).toQ : ℝ) ≤ ((L0101Wq i).toQ : ℝ) := by
  intro i
  have h : (L0101Hi i).toQ - (L0101Cq i).toQ ≤ (L0101Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0101Ctx : NLCtx L0101Cert :=
  mkCtx L0101Cert L0101Hlo L0101Hhi L0101Hwlo L0101Hwhi

/-- **The packed terminal accepts `L0101`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0101Term : pCheckTerm L0101W L0101Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0101TermPos : ∀ x ∈ L0101Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0101Ctx) L0101W_le L0101W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0101Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0101Shape pshapes_len)
    L0101Shape hpos hfoldPS L0101Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0101Bank {x : Fin 6 → ℝ} (hx : x ∈ L0101Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0101TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0102 -/

def L0102Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0102Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0102Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0102Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0102Cert : NLICert6 := mkRad2Cert L0102Lo L0102Hi L0102Cq L0102Wq

def L0102W : Fin 6 → PInt := rad2W L0102Cert

theorem L0102W_le : ∀ i, (L0102Cert.wq i).toQ ≤ (L0102W i).toQ := rad2W_le _

theorem L0102W_nonneg : ∀ i, 0 ≤ (L0102Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0102Wq i).toQ := by fin_cases i <;> norm_num [L0102Wq, QR.toQ]
  exact h

theorem L0102Shape : L0102Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0102Hlo : ∀ i, ((L0102Lo i).toQ : ℝ) ≤ ((L0102Cq i).toQ : ℝ) := by
  intro i
  have h : (L0102Lo i).toQ ≤ (L0102Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0102Hhi : ∀ i, ((L0102Cq i).toQ : ℝ) ≤ ((L0102Hi i).toQ : ℝ) := by
  intro i
  have h : (L0102Cq i).toQ ≤ (L0102Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0102Hwlo : ∀ i, ((L0102Cq i).toQ : ℝ) - ((L0102Lo i).toQ : ℝ) ≤ ((L0102Wq i).toQ : ℝ) := by
  intro i
  have h : (L0102Cq i).toQ - (L0102Lo i).toQ ≤ (L0102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0102Hwhi : ∀ i, ((L0102Hi i).toQ : ℝ) - ((L0102Cq i).toQ : ℝ) ≤ ((L0102Wq i).toQ : ℝ) := by
  intro i
  have h : (L0102Hi i).toQ - (L0102Cq i).toQ ≤ (L0102Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0102Ctx : NLCtx L0102Cert :=
  mkCtx L0102Cert L0102Hlo L0102Hhi L0102Hwlo L0102Hwhi

/-- **The packed terminal accepts `L0102`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0102Term : pCheckTerm L0102W L0102Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0102TermPos : ∀ x ∈ L0102Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0102Ctx) L0102W_le L0102W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0102Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0102Shape pshapes_len)
    L0102Shape hpos hfoldPS L0102Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0102Bank {x : Fin 6 → ℝ} (hx : x ∈ L0102Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0102TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0103 -/

def L0103Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0103Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0103Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0103Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0103Cert : NLICert6 := mkRad2Cert L0103Lo L0103Hi L0103Cq L0103Wq

def L0103W : Fin 6 → PInt := rad2W L0103Cert

theorem L0103W_le : ∀ i, (L0103Cert.wq i).toQ ≤ (L0103W i).toQ := rad2W_le _

theorem L0103W_nonneg : ∀ i, 0 ≤ (L0103Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0103Wq i).toQ := by fin_cases i <;> norm_num [L0103Wq, QR.toQ]
  exact h

theorem L0103Shape : L0103Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0103Hlo : ∀ i, ((L0103Lo i).toQ : ℝ) ≤ ((L0103Cq i).toQ : ℝ) := by
  intro i
  have h : (L0103Lo i).toQ ≤ (L0103Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0103Hhi : ∀ i, ((L0103Cq i).toQ : ℝ) ≤ ((L0103Hi i).toQ : ℝ) := by
  intro i
  have h : (L0103Cq i).toQ ≤ (L0103Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0103Hwlo : ∀ i, ((L0103Cq i).toQ : ℝ) - ((L0103Lo i).toQ : ℝ) ≤ ((L0103Wq i).toQ : ℝ) := by
  intro i
  have h : (L0103Cq i).toQ - (L0103Lo i).toQ ≤ (L0103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0103Hwhi : ∀ i, ((L0103Hi i).toQ : ℝ) - ((L0103Cq i).toQ : ℝ) ≤ ((L0103Wq i).toQ : ℝ) := by
  intro i
  have h : (L0103Hi i).toQ - (L0103Cq i).toQ ≤ (L0103Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0103Ctx : NLCtx L0103Cert :=
  mkCtx L0103Cert L0103Hlo L0103Hhi L0103Hwlo L0103Hwhi

/-- **The packed terminal accepts `L0103`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0103Term : pCheckTerm L0103W L0103Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0103TermPos : ∀ x ∈ L0103Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0103Ctx) L0103W_le L0103W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0103Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0103Shape pshapes_len)
    L0103Shape hpos hfoldPS L0103Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0103Bank {x : Fin 6 → ℝ} (hx : x ∈ L0103Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0103TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0104 -/

def L0104Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0104Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0104Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0104Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0104Cert : NLICert6 := mkRad2Cert L0104Lo L0104Hi L0104Cq L0104Wq

def L0104W : Fin 6 → PInt := rad2W L0104Cert

theorem L0104W_le : ∀ i, (L0104Cert.wq i).toQ ≤ (L0104W i).toQ := rad2W_le _

theorem L0104W_nonneg : ∀ i, 0 ≤ (L0104Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0104Wq i).toQ := by fin_cases i <;> norm_num [L0104Wq, QR.toQ]
  exact h

theorem L0104Shape : L0104Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0104Hlo : ∀ i, ((L0104Lo i).toQ : ℝ) ≤ ((L0104Cq i).toQ : ℝ) := by
  intro i
  have h : (L0104Lo i).toQ ≤ (L0104Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0104Hhi : ∀ i, ((L0104Cq i).toQ : ℝ) ≤ ((L0104Hi i).toQ : ℝ) := by
  intro i
  have h : (L0104Cq i).toQ ≤ (L0104Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0104Hwlo : ∀ i, ((L0104Cq i).toQ : ℝ) - ((L0104Lo i).toQ : ℝ) ≤ ((L0104Wq i).toQ : ℝ) := by
  intro i
  have h : (L0104Cq i).toQ - (L0104Lo i).toQ ≤ (L0104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0104Hwhi : ∀ i, ((L0104Hi i).toQ : ℝ) - ((L0104Cq i).toQ : ℝ) ≤ ((L0104Wq i).toQ : ℝ) := by
  intro i
  have h : (L0104Hi i).toQ - (L0104Cq i).toQ ≤ (L0104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0104Ctx : NLCtx L0104Cert :=
  mkCtx L0104Cert L0104Hlo L0104Hhi L0104Hwlo L0104Hwhi

/-- **The packed terminal accepts `L0104`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0104Term : pCheckTerm L0104W L0104Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0104TermPos : ∀ x ∈ L0104Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0104Ctx) L0104W_le L0104W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0104Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0104Shape pshapes_len)
    L0104Shape hpos hfoldPS L0104Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0104Bank {x : Fin 6 → ℝ} (hx : x ∈ L0104Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0104TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0105 -/

def L0105Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0105Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0105Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0105Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0105Cert : NLICert6 := mkRad2Cert L0105Lo L0105Hi L0105Cq L0105Wq

def L0105W : Fin 6 → PInt := rad2W L0105Cert

theorem L0105W_le : ∀ i, (L0105Cert.wq i).toQ ≤ (L0105W i).toQ := rad2W_le _

theorem L0105W_nonneg : ∀ i, 0 ≤ (L0105Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0105Wq i).toQ := by fin_cases i <;> norm_num [L0105Wq, QR.toQ]
  exact h

theorem L0105Shape : L0105Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0105Hlo : ∀ i, ((L0105Lo i).toQ : ℝ) ≤ ((L0105Cq i).toQ : ℝ) := by
  intro i
  have h : (L0105Lo i).toQ ≤ (L0105Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0105Hhi : ∀ i, ((L0105Cq i).toQ : ℝ) ≤ ((L0105Hi i).toQ : ℝ) := by
  intro i
  have h : (L0105Cq i).toQ ≤ (L0105Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0105Hwlo : ∀ i, ((L0105Cq i).toQ : ℝ) - ((L0105Lo i).toQ : ℝ) ≤ ((L0105Wq i).toQ : ℝ) := by
  intro i
  have h : (L0105Cq i).toQ - (L0105Lo i).toQ ≤ (L0105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0105Hwhi : ∀ i, ((L0105Hi i).toQ : ℝ) - ((L0105Cq i).toQ : ℝ) ≤ ((L0105Wq i).toQ : ℝ) := by
  intro i
  have h : (L0105Hi i).toQ - (L0105Cq i).toQ ≤ (L0105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0105Ctx : NLCtx L0105Cert :=
  mkCtx L0105Cert L0105Hlo L0105Hhi L0105Hwlo L0105Hwhi

/-- **The packed terminal accepts `L0105`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0105Term : pCheckTerm L0105W L0105Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0105TermPos : ∀ x ∈ L0105Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0105Ctx) L0105W_le L0105W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0105Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0105Shape pshapes_len)
    L0105Shape hpos hfoldPS L0105Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0105Bank {x : Fin 6 → ℝ} (hx : x ∈ L0105Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0105TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0106 -/

def L0106Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0106Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0106Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0106Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0106Cert : NLICert6 := mkRad2Cert L0106Lo L0106Hi L0106Cq L0106Wq

def L0106W : Fin 6 → PInt := rad2W L0106Cert

theorem L0106W_le : ∀ i, (L0106Cert.wq i).toQ ≤ (L0106W i).toQ := rad2W_le _

theorem L0106W_nonneg : ∀ i, 0 ≤ (L0106Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0106Wq i).toQ := by fin_cases i <;> norm_num [L0106Wq, QR.toQ]
  exact h

theorem L0106Shape : L0106Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0106Hlo : ∀ i, ((L0106Lo i).toQ : ℝ) ≤ ((L0106Cq i).toQ : ℝ) := by
  intro i
  have h : (L0106Lo i).toQ ≤ (L0106Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0106Hhi : ∀ i, ((L0106Cq i).toQ : ℝ) ≤ ((L0106Hi i).toQ : ℝ) := by
  intro i
  have h : (L0106Cq i).toQ ≤ (L0106Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0106Hwlo : ∀ i, ((L0106Cq i).toQ : ℝ) - ((L0106Lo i).toQ : ℝ) ≤ ((L0106Wq i).toQ : ℝ) := by
  intro i
  have h : (L0106Cq i).toQ - (L0106Lo i).toQ ≤ (L0106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0106Hwhi : ∀ i, ((L0106Hi i).toQ : ℝ) - ((L0106Cq i).toQ : ℝ) ≤ ((L0106Wq i).toQ : ℝ) := by
  intro i
  have h : (L0106Hi i).toQ - (L0106Cq i).toQ ≤ (L0106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0106Ctx : NLCtx L0106Cert :=
  mkCtx L0106Cert L0106Hlo L0106Hhi L0106Hwlo L0106Hwhi

/-- **The packed terminal accepts `L0106`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0106Term : pCheckTerm L0106W L0106Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0106TermPos : ∀ x ∈ L0106Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0106Ctx) L0106W_le L0106W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0106Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0106Shape pshapes_len)
    L0106Shape hpos hfoldPS L0106Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0106Bank {x : Fin 6 → ℝ} (hx : x ∈ L0106Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0106TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0107 -/

def L0107Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0107Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0107Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0107Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0107Cert : NLICert6 := mkRad2Cert L0107Lo L0107Hi L0107Cq L0107Wq

def L0107W : Fin 6 → PInt := rad2W L0107Cert

theorem L0107W_le : ∀ i, (L0107Cert.wq i).toQ ≤ (L0107W i).toQ := rad2W_le _

theorem L0107W_nonneg : ∀ i, 0 ≤ (L0107Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0107Wq i).toQ := by fin_cases i <;> norm_num [L0107Wq, QR.toQ]
  exact h

theorem L0107Shape : L0107Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0107Hlo : ∀ i, ((L0107Lo i).toQ : ℝ) ≤ ((L0107Cq i).toQ : ℝ) := by
  intro i
  have h : (L0107Lo i).toQ ≤ (L0107Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0107Hhi : ∀ i, ((L0107Cq i).toQ : ℝ) ≤ ((L0107Hi i).toQ : ℝ) := by
  intro i
  have h : (L0107Cq i).toQ ≤ (L0107Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0107Hwlo : ∀ i, ((L0107Cq i).toQ : ℝ) - ((L0107Lo i).toQ : ℝ) ≤ ((L0107Wq i).toQ : ℝ) := by
  intro i
  have h : (L0107Cq i).toQ - (L0107Lo i).toQ ≤ (L0107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0107Hwhi : ∀ i, ((L0107Hi i).toQ : ℝ) - ((L0107Cq i).toQ : ℝ) ≤ ((L0107Wq i).toQ : ℝ) := by
  intro i
  have h : (L0107Hi i).toQ - (L0107Cq i).toQ ≤ (L0107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0107Ctx : NLCtx L0107Cert :=
  mkCtx L0107Cert L0107Hlo L0107Hhi L0107Hwlo L0107Hwhi

/-- **The packed terminal accepts `L0107`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0107Term : pCheckTerm L0107W L0107Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0107TermPos : ∀ x ∈ L0107Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0107Ctx) L0107W_le L0107W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0107Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0107Shape pshapes_len)
    L0107Shape hpos hfoldPS L0107Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0107Bank {x : Fin 6 → ℝ} (hx : x ∈ L0107Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0107TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0108 -/

def L0108Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0108Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0108Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0108Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0108Cert : NLICert6 := mkRad2Cert L0108Lo L0108Hi L0108Cq L0108Wq

def L0108W : Fin 6 → PInt := rad2W L0108Cert

theorem L0108W_le : ∀ i, (L0108Cert.wq i).toQ ≤ (L0108W i).toQ := rad2W_le _

theorem L0108W_nonneg : ∀ i, 0 ≤ (L0108Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0108Wq i).toQ := by fin_cases i <;> norm_num [L0108Wq, QR.toQ]
  exact h

theorem L0108Shape : L0108Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0108Hlo : ∀ i, ((L0108Lo i).toQ : ℝ) ≤ ((L0108Cq i).toQ : ℝ) := by
  intro i
  have h : (L0108Lo i).toQ ≤ (L0108Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0108Hhi : ∀ i, ((L0108Cq i).toQ : ℝ) ≤ ((L0108Hi i).toQ : ℝ) := by
  intro i
  have h : (L0108Cq i).toQ ≤ (L0108Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0108Hwlo : ∀ i, ((L0108Cq i).toQ : ℝ) - ((L0108Lo i).toQ : ℝ) ≤ ((L0108Wq i).toQ : ℝ) := by
  intro i
  have h : (L0108Cq i).toQ - (L0108Lo i).toQ ≤ (L0108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0108Hwhi : ∀ i, ((L0108Hi i).toQ : ℝ) - ((L0108Cq i).toQ : ℝ) ≤ ((L0108Wq i).toQ : ℝ) := by
  intro i
  have h : (L0108Hi i).toQ - (L0108Cq i).toQ ≤ (L0108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0108Ctx : NLCtx L0108Cert :=
  mkCtx L0108Cert L0108Hlo L0108Hhi L0108Hwlo L0108Hwhi

/-- **The packed terminal accepts `L0108`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0108Term : pCheckTerm L0108W L0108Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0108TermPos : ∀ x ∈ L0108Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0108Ctx) L0108W_le L0108W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0108Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0108Shape pshapes_len)
    L0108Shape hpos hfoldPS L0108Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0108Bank {x : Fin 6 → ℝ} (hx : x ∈ L0108Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0108TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0109 -/

def L0109Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0109Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0109Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0109Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0109Cert : NLICert6 := mkRad2Cert L0109Lo L0109Hi L0109Cq L0109Wq

def L0109W : Fin 6 → PInt := rad2W L0109Cert

theorem L0109W_le : ∀ i, (L0109Cert.wq i).toQ ≤ (L0109W i).toQ := rad2W_le _

theorem L0109W_nonneg : ∀ i, 0 ≤ (L0109Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0109Wq i).toQ := by fin_cases i <;> norm_num [L0109Wq, QR.toQ]
  exact h

theorem L0109Shape : L0109Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0109Hlo : ∀ i, ((L0109Lo i).toQ : ℝ) ≤ ((L0109Cq i).toQ : ℝ) := by
  intro i
  have h : (L0109Lo i).toQ ≤ (L0109Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0109Hhi : ∀ i, ((L0109Cq i).toQ : ℝ) ≤ ((L0109Hi i).toQ : ℝ) := by
  intro i
  have h : (L0109Cq i).toQ ≤ (L0109Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0109Hwlo : ∀ i, ((L0109Cq i).toQ : ℝ) - ((L0109Lo i).toQ : ℝ) ≤ ((L0109Wq i).toQ : ℝ) := by
  intro i
  have h : (L0109Cq i).toQ - (L0109Lo i).toQ ≤ (L0109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0109Hwhi : ∀ i, ((L0109Hi i).toQ : ℝ) - ((L0109Cq i).toQ : ℝ) ≤ ((L0109Wq i).toQ : ℝ) := by
  intro i
  have h : (L0109Hi i).toQ - (L0109Cq i).toQ ≤ (L0109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0109Ctx : NLCtx L0109Cert :=
  mkCtx L0109Cert L0109Hlo L0109Hhi L0109Hwlo L0109Hwhi

/-- **The packed terminal accepts `L0109`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0109Term : pCheckTerm L0109W L0109Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0109TermPos : ∀ x ∈ L0109Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0109Ctx) L0109W_le L0109W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0109Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0109Shape pshapes_len)
    L0109Shape hpos hfoldPS L0109Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0109Bank {x : Fin 6 → ℝ} (hx : x ∈ L0109Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0109TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0110 -/

def L0110Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0110Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0110Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0110Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0110Cert : NLICert6 := mkRad2Cert L0110Lo L0110Hi L0110Cq L0110Wq

def L0110W : Fin 6 → PInt := rad2W L0110Cert

theorem L0110W_le : ∀ i, (L0110Cert.wq i).toQ ≤ (L0110W i).toQ := rad2W_le _

theorem L0110W_nonneg : ∀ i, 0 ≤ (L0110Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0110Wq i).toQ := by fin_cases i <;> norm_num [L0110Wq, QR.toQ]
  exact h

theorem L0110Shape : L0110Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0110Hlo : ∀ i, ((L0110Lo i).toQ : ℝ) ≤ ((L0110Cq i).toQ : ℝ) := by
  intro i
  have h : (L0110Lo i).toQ ≤ (L0110Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0110Hhi : ∀ i, ((L0110Cq i).toQ : ℝ) ≤ ((L0110Hi i).toQ : ℝ) := by
  intro i
  have h : (L0110Cq i).toQ ≤ (L0110Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0110Hwlo : ∀ i, ((L0110Cq i).toQ : ℝ) - ((L0110Lo i).toQ : ℝ) ≤ ((L0110Wq i).toQ : ℝ) := by
  intro i
  have h : (L0110Cq i).toQ - (L0110Lo i).toQ ≤ (L0110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0110Hwhi : ∀ i, ((L0110Hi i).toQ : ℝ) - ((L0110Cq i).toQ : ℝ) ≤ ((L0110Wq i).toQ : ℝ) := by
  intro i
  have h : (L0110Hi i).toQ - (L0110Cq i).toQ ≤ (L0110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0110Ctx : NLCtx L0110Cert :=
  mkCtx L0110Cert L0110Hlo L0110Hhi L0110Hwlo L0110Hwhi

/-- **The packed terminal accepts `L0110`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0110Term : pCheckTerm L0110W L0110Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0110TermPos : ∀ x ∈ L0110Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0110Ctx) L0110W_le L0110W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0110Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0110Shape pshapes_len)
    L0110Shape hpos hfoldPS L0110Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0110Bank {x : Fin 6 → ℝ} (hx : x ∈ L0110Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0110TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0111 -/

def L0111Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0111Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0111Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0111Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0111Cert : NLICert6 := mkRad2Cert L0111Lo L0111Hi L0111Cq L0111Wq

def L0111W : Fin 6 → PInt := rad2W L0111Cert

theorem L0111W_le : ∀ i, (L0111Cert.wq i).toQ ≤ (L0111W i).toQ := rad2W_le _

theorem L0111W_nonneg : ∀ i, 0 ≤ (L0111Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0111Wq i).toQ := by fin_cases i <;> norm_num [L0111Wq, QR.toQ]
  exact h

theorem L0111Shape : L0111Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0111Hlo : ∀ i, ((L0111Lo i).toQ : ℝ) ≤ ((L0111Cq i).toQ : ℝ) := by
  intro i
  have h : (L0111Lo i).toQ ≤ (L0111Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0111Hhi : ∀ i, ((L0111Cq i).toQ : ℝ) ≤ ((L0111Hi i).toQ : ℝ) := by
  intro i
  have h : (L0111Cq i).toQ ≤ (L0111Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0111Hwlo : ∀ i, ((L0111Cq i).toQ : ℝ) - ((L0111Lo i).toQ : ℝ) ≤ ((L0111Wq i).toQ : ℝ) := by
  intro i
  have h : (L0111Cq i).toQ - (L0111Lo i).toQ ≤ (L0111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0111Hwhi : ∀ i, ((L0111Hi i).toQ : ℝ) - ((L0111Cq i).toQ : ℝ) ≤ ((L0111Wq i).toQ : ℝ) := by
  intro i
  have h : (L0111Hi i).toQ - (L0111Cq i).toQ ≤ (L0111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0111Ctx : NLCtx L0111Cert :=
  mkCtx L0111Cert L0111Hlo L0111Hhi L0111Hwlo L0111Hwhi

/-- **The packed terminal accepts `L0111`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0111Term : pCheckTerm L0111W L0111Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0111TermPos : ∀ x ∈ L0111Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0111Ctx) L0111W_le L0111W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0111Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0111Shape pshapes_len)
    L0111Shape hpos hfoldPS L0111Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0111Bank {x : Fin 6 → ℝ} (hx : x ∈ L0111Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0111TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
