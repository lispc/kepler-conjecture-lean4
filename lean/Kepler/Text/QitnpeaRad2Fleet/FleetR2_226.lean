/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_226 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3616 -/

def L3616Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3616Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3616Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3616Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3616Cert : NLICert6 := mkRad2Cert L3616Lo L3616Hi L3616Cq L3616Wq

def L3616W : Fin 6 → PInt := rad2W L3616Cert

theorem L3616W_le : ∀ i, (L3616Cert.wq i).toQ ≤ (L3616W i).toQ := rad2W_le _

theorem L3616W_nonneg : ∀ i, 0 ≤ (L3616Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3616Wq i).toQ := by fin_cases i <;> norm_num [L3616Wq, QR.toQ]
  exact h

theorem L3616Shape : L3616Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3616Hlo : ∀ i, ((L3616Lo i).toQ : ℝ) ≤ ((L3616Cq i).toQ : ℝ) := by
  intro i
  have h : (L3616Lo i).toQ ≤ (L3616Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3616Hhi : ∀ i, ((L3616Cq i).toQ : ℝ) ≤ ((L3616Hi i).toQ : ℝ) := by
  intro i
  have h : (L3616Cq i).toQ ≤ (L3616Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3616Hwlo : ∀ i, ((L3616Cq i).toQ : ℝ) - ((L3616Lo i).toQ : ℝ) ≤ ((L3616Wq i).toQ : ℝ) := by
  intro i
  have h : (L3616Cq i).toQ - (L3616Lo i).toQ ≤ (L3616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3616Hwhi : ∀ i, ((L3616Hi i).toQ : ℝ) - ((L3616Cq i).toQ : ℝ) ≤ ((L3616Wq i).toQ : ℝ) := by
  intro i
  have h : (L3616Hi i).toQ - (L3616Cq i).toQ ≤ (L3616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3616Ctx : NLCtx L3616Cert :=
  mkCtx L3616Cert L3616Hlo L3616Hhi L3616Hwlo L3616Hwhi

/-- **The packed terminal accepts `L3616`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3616Term : pCheckTerm L3616W L3616Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3616TermPos : ∀ x ∈ L3616Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3616Ctx) L3616W_le L3616W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3616Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3616Shape pshapes_len)
    L3616Shape hpos hfoldPS L3616Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3616Bank {x : Fin 6 → ℝ} (hx : x ∈ L3616Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3616TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3617 -/

def L3617Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3617Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3617Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3617Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3617Cert : NLICert6 := mkRad2Cert L3617Lo L3617Hi L3617Cq L3617Wq

def L3617W : Fin 6 → PInt := rad2W L3617Cert

theorem L3617W_le : ∀ i, (L3617Cert.wq i).toQ ≤ (L3617W i).toQ := rad2W_le _

theorem L3617W_nonneg : ∀ i, 0 ≤ (L3617Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3617Wq i).toQ := by fin_cases i <;> norm_num [L3617Wq, QR.toQ]
  exact h

theorem L3617Shape : L3617Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3617Hlo : ∀ i, ((L3617Lo i).toQ : ℝ) ≤ ((L3617Cq i).toQ : ℝ) := by
  intro i
  have h : (L3617Lo i).toQ ≤ (L3617Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3617Hhi : ∀ i, ((L3617Cq i).toQ : ℝ) ≤ ((L3617Hi i).toQ : ℝ) := by
  intro i
  have h : (L3617Cq i).toQ ≤ (L3617Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3617Hwlo : ∀ i, ((L3617Cq i).toQ : ℝ) - ((L3617Lo i).toQ : ℝ) ≤ ((L3617Wq i).toQ : ℝ) := by
  intro i
  have h : (L3617Cq i).toQ - (L3617Lo i).toQ ≤ (L3617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3617Hwhi : ∀ i, ((L3617Hi i).toQ : ℝ) - ((L3617Cq i).toQ : ℝ) ≤ ((L3617Wq i).toQ : ℝ) := by
  intro i
  have h : (L3617Hi i).toQ - (L3617Cq i).toQ ≤ (L3617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3617Ctx : NLCtx L3617Cert :=
  mkCtx L3617Cert L3617Hlo L3617Hhi L3617Hwlo L3617Hwhi

/-- **The packed terminal accepts `L3617`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3617Term : pCheckTerm L3617W L3617Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3617TermPos : ∀ x ∈ L3617Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3617Ctx) L3617W_le L3617W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3617Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3617Shape pshapes_len)
    L3617Shape hpos hfoldPS L3617Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3617Bank {x : Fin 6 → ℝ} (hx : x ∈ L3617Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3617TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3618 -/

def L3618Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3618Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3618Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3618Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3618Cert : NLICert6 := mkRad2Cert L3618Lo L3618Hi L3618Cq L3618Wq

def L3618W : Fin 6 → PInt := rad2W L3618Cert

theorem L3618W_le : ∀ i, (L3618Cert.wq i).toQ ≤ (L3618W i).toQ := rad2W_le _

theorem L3618W_nonneg : ∀ i, 0 ≤ (L3618Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3618Wq i).toQ := by fin_cases i <;> norm_num [L3618Wq, QR.toQ]
  exact h

theorem L3618Shape : L3618Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3618Hlo : ∀ i, ((L3618Lo i).toQ : ℝ) ≤ ((L3618Cq i).toQ : ℝ) := by
  intro i
  have h : (L3618Lo i).toQ ≤ (L3618Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3618Hhi : ∀ i, ((L3618Cq i).toQ : ℝ) ≤ ((L3618Hi i).toQ : ℝ) := by
  intro i
  have h : (L3618Cq i).toQ ≤ (L3618Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3618Hwlo : ∀ i, ((L3618Cq i).toQ : ℝ) - ((L3618Lo i).toQ : ℝ) ≤ ((L3618Wq i).toQ : ℝ) := by
  intro i
  have h : (L3618Cq i).toQ - (L3618Lo i).toQ ≤ (L3618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3618Hwhi : ∀ i, ((L3618Hi i).toQ : ℝ) - ((L3618Cq i).toQ : ℝ) ≤ ((L3618Wq i).toQ : ℝ) := by
  intro i
  have h : (L3618Hi i).toQ - (L3618Cq i).toQ ≤ (L3618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3618Ctx : NLCtx L3618Cert :=
  mkCtx L3618Cert L3618Hlo L3618Hhi L3618Hwlo L3618Hwhi

/-- **The packed terminal accepts `L3618`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3618Term : pCheckTerm L3618W L3618Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3618TermPos : ∀ x ∈ L3618Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3618Ctx) L3618W_le L3618W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3618Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3618Shape pshapes_len)
    L3618Shape hpos hfoldPS L3618Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3618Bank {x : Fin 6 → ℝ} (hx : x ∈ L3618Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3618TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3619 -/

def L3619Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3619Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3619Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3619Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3619Cert : NLICert6 := mkRad2Cert L3619Lo L3619Hi L3619Cq L3619Wq

def L3619W : Fin 6 → PInt := rad2W L3619Cert

theorem L3619W_le : ∀ i, (L3619Cert.wq i).toQ ≤ (L3619W i).toQ := rad2W_le _

theorem L3619W_nonneg : ∀ i, 0 ≤ (L3619Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3619Wq i).toQ := by fin_cases i <;> norm_num [L3619Wq, QR.toQ]
  exact h

theorem L3619Shape : L3619Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3619Hlo : ∀ i, ((L3619Lo i).toQ : ℝ) ≤ ((L3619Cq i).toQ : ℝ) := by
  intro i
  have h : (L3619Lo i).toQ ≤ (L3619Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3619Hhi : ∀ i, ((L3619Cq i).toQ : ℝ) ≤ ((L3619Hi i).toQ : ℝ) := by
  intro i
  have h : (L3619Cq i).toQ ≤ (L3619Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3619Hwlo : ∀ i, ((L3619Cq i).toQ : ℝ) - ((L3619Lo i).toQ : ℝ) ≤ ((L3619Wq i).toQ : ℝ) := by
  intro i
  have h : (L3619Cq i).toQ - (L3619Lo i).toQ ≤ (L3619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3619Hwhi : ∀ i, ((L3619Hi i).toQ : ℝ) - ((L3619Cq i).toQ : ℝ) ≤ ((L3619Wq i).toQ : ℝ) := by
  intro i
  have h : (L3619Hi i).toQ - (L3619Cq i).toQ ≤ (L3619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3619Ctx : NLCtx L3619Cert :=
  mkCtx L3619Cert L3619Hlo L3619Hhi L3619Hwlo L3619Hwhi

/-- **The packed terminal accepts `L3619`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3619Term : pCheckTerm L3619W L3619Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3619TermPos : ∀ x ∈ L3619Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3619Ctx) L3619W_le L3619W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3619Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3619Shape pshapes_len)
    L3619Shape hpos hfoldPS L3619Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3619Bank {x : Fin 6 → ℝ} (hx : x ∈ L3619Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3619TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3620 -/

def L3620Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3620Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3620Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3620Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3620Cert : NLICert6 := mkRad2Cert L3620Lo L3620Hi L3620Cq L3620Wq

def L3620W : Fin 6 → PInt := rad2W L3620Cert

theorem L3620W_le : ∀ i, (L3620Cert.wq i).toQ ≤ (L3620W i).toQ := rad2W_le _

theorem L3620W_nonneg : ∀ i, 0 ≤ (L3620Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3620Wq i).toQ := by fin_cases i <;> norm_num [L3620Wq, QR.toQ]
  exact h

theorem L3620Shape : L3620Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3620Hlo : ∀ i, ((L3620Lo i).toQ : ℝ) ≤ ((L3620Cq i).toQ : ℝ) := by
  intro i
  have h : (L3620Lo i).toQ ≤ (L3620Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3620Hhi : ∀ i, ((L3620Cq i).toQ : ℝ) ≤ ((L3620Hi i).toQ : ℝ) := by
  intro i
  have h : (L3620Cq i).toQ ≤ (L3620Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3620Hwlo : ∀ i, ((L3620Cq i).toQ : ℝ) - ((L3620Lo i).toQ : ℝ) ≤ ((L3620Wq i).toQ : ℝ) := by
  intro i
  have h : (L3620Cq i).toQ - (L3620Lo i).toQ ≤ (L3620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3620Hwhi : ∀ i, ((L3620Hi i).toQ : ℝ) - ((L3620Cq i).toQ : ℝ) ≤ ((L3620Wq i).toQ : ℝ) := by
  intro i
  have h : (L3620Hi i).toQ - (L3620Cq i).toQ ≤ (L3620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3620Ctx : NLCtx L3620Cert :=
  mkCtx L3620Cert L3620Hlo L3620Hhi L3620Hwlo L3620Hwhi

/-- **The packed terminal accepts `L3620`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3620Term : pCheckTerm L3620W L3620Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3620TermPos : ∀ x ∈ L3620Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3620Ctx) L3620W_le L3620W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3620Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3620Shape pshapes_len)
    L3620Shape hpos hfoldPS L3620Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3620Bank {x : Fin 6 → ℝ} (hx : x ∈ L3620Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3620TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3621 -/

def L3621Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3621Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3621Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3621Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3621Cert : NLICert6 := mkRad2Cert L3621Lo L3621Hi L3621Cq L3621Wq

def L3621W : Fin 6 → PInt := rad2W L3621Cert

theorem L3621W_le : ∀ i, (L3621Cert.wq i).toQ ≤ (L3621W i).toQ := rad2W_le _

theorem L3621W_nonneg : ∀ i, 0 ≤ (L3621Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3621Wq i).toQ := by fin_cases i <;> norm_num [L3621Wq, QR.toQ]
  exact h

theorem L3621Shape : L3621Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3621Hlo : ∀ i, ((L3621Lo i).toQ : ℝ) ≤ ((L3621Cq i).toQ : ℝ) := by
  intro i
  have h : (L3621Lo i).toQ ≤ (L3621Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3621Hhi : ∀ i, ((L3621Cq i).toQ : ℝ) ≤ ((L3621Hi i).toQ : ℝ) := by
  intro i
  have h : (L3621Cq i).toQ ≤ (L3621Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3621Hwlo : ∀ i, ((L3621Cq i).toQ : ℝ) - ((L3621Lo i).toQ : ℝ) ≤ ((L3621Wq i).toQ : ℝ) := by
  intro i
  have h : (L3621Cq i).toQ - (L3621Lo i).toQ ≤ (L3621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3621Hwhi : ∀ i, ((L3621Hi i).toQ : ℝ) - ((L3621Cq i).toQ : ℝ) ≤ ((L3621Wq i).toQ : ℝ) := by
  intro i
  have h : (L3621Hi i).toQ - (L3621Cq i).toQ ≤ (L3621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3621Ctx : NLCtx L3621Cert :=
  mkCtx L3621Cert L3621Hlo L3621Hhi L3621Hwlo L3621Hwhi

/-- **The packed terminal accepts `L3621`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3621Term : pCheckTerm L3621W L3621Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3621TermPos : ∀ x ∈ L3621Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3621Ctx) L3621W_le L3621W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3621Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3621Shape pshapes_len)
    L3621Shape hpos hfoldPS L3621Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3621Bank {x : Fin 6 → ℝ} (hx : x ∈ L3621Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3621TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3622 -/

def L3622Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3622Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3622Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3622Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3622Cert : NLICert6 := mkRad2Cert L3622Lo L3622Hi L3622Cq L3622Wq

def L3622W : Fin 6 → PInt := rad2W L3622Cert

theorem L3622W_le : ∀ i, (L3622Cert.wq i).toQ ≤ (L3622W i).toQ := rad2W_le _

theorem L3622W_nonneg : ∀ i, 0 ≤ (L3622Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3622Wq i).toQ := by fin_cases i <;> norm_num [L3622Wq, QR.toQ]
  exact h

theorem L3622Shape : L3622Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3622Hlo : ∀ i, ((L3622Lo i).toQ : ℝ) ≤ ((L3622Cq i).toQ : ℝ) := by
  intro i
  have h : (L3622Lo i).toQ ≤ (L3622Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3622Hhi : ∀ i, ((L3622Cq i).toQ : ℝ) ≤ ((L3622Hi i).toQ : ℝ) := by
  intro i
  have h : (L3622Cq i).toQ ≤ (L3622Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3622Hwlo : ∀ i, ((L3622Cq i).toQ : ℝ) - ((L3622Lo i).toQ : ℝ) ≤ ((L3622Wq i).toQ : ℝ) := by
  intro i
  have h : (L3622Cq i).toQ - (L3622Lo i).toQ ≤ (L3622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3622Hwhi : ∀ i, ((L3622Hi i).toQ : ℝ) - ((L3622Cq i).toQ : ℝ) ≤ ((L3622Wq i).toQ : ℝ) := by
  intro i
  have h : (L3622Hi i).toQ - (L3622Cq i).toQ ≤ (L3622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3622Ctx : NLCtx L3622Cert :=
  mkCtx L3622Cert L3622Hlo L3622Hhi L3622Hwlo L3622Hwhi

/-- **The packed terminal accepts `L3622`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3622Term : pCheckTerm L3622W L3622Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3622TermPos : ∀ x ∈ L3622Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3622Ctx) L3622W_le L3622W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3622Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3622Shape pshapes_len)
    L3622Shape hpos hfoldPS L3622Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3622Bank {x : Fin 6 → ℝ} (hx : x ∈ L3622Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3622TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3623 -/

def L3623Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3623Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3623Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3623Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3623Cert : NLICert6 := mkRad2Cert L3623Lo L3623Hi L3623Cq L3623Wq

def L3623W : Fin 6 → PInt := rad2W L3623Cert

theorem L3623W_le : ∀ i, (L3623Cert.wq i).toQ ≤ (L3623W i).toQ := rad2W_le _

theorem L3623W_nonneg : ∀ i, 0 ≤ (L3623Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3623Wq i).toQ := by fin_cases i <;> norm_num [L3623Wq, QR.toQ]
  exact h

theorem L3623Shape : L3623Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3623Hlo : ∀ i, ((L3623Lo i).toQ : ℝ) ≤ ((L3623Cq i).toQ : ℝ) := by
  intro i
  have h : (L3623Lo i).toQ ≤ (L3623Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3623Hhi : ∀ i, ((L3623Cq i).toQ : ℝ) ≤ ((L3623Hi i).toQ : ℝ) := by
  intro i
  have h : (L3623Cq i).toQ ≤ (L3623Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3623Hwlo : ∀ i, ((L3623Cq i).toQ : ℝ) - ((L3623Lo i).toQ : ℝ) ≤ ((L3623Wq i).toQ : ℝ) := by
  intro i
  have h : (L3623Cq i).toQ - (L3623Lo i).toQ ≤ (L3623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3623Hwhi : ∀ i, ((L3623Hi i).toQ : ℝ) - ((L3623Cq i).toQ : ℝ) ≤ ((L3623Wq i).toQ : ℝ) := by
  intro i
  have h : (L3623Hi i).toQ - (L3623Cq i).toQ ≤ (L3623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3623Ctx : NLCtx L3623Cert :=
  mkCtx L3623Cert L3623Hlo L3623Hhi L3623Hwlo L3623Hwhi

/-- **The packed terminal accepts `L3623`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3623Term : pCheckTerm L3623W L3623Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3623TermPos : ∀ x ∈ L3623Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3623Ctx) L3623W_le L3623W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3623Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3623Shape pshapes_len)
    L3623Shape hpos hfoldPS L3623Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3623Bank {x : Fin 6 → ℝ} (hx : x ∈ L3623Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3623TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3624 -/

def L3624Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3624Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3624Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3624Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3624Cert : NLICert6 := mkRad2Cert L3624Lo L3624Hi L3624Cq L3624Wq

def L3624W : Fin 6 → PInt := rad2W L3624Cert

theorem L3624W_le : ∀ i, (L3624Cert.wq i).toQ ≤ (L3624W i).toQ := rad2W_le _

theorem L3624W_nonneg : ∀ i, 0 ≤ (L3624Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3624Wq i).toQ := by fin_cases i <;> norm_num [L3624Wq, QR.toQ]
  exact h

theorem L3624Shape : L3624Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3624Hlo : ∀ i, ((L3624Lo i).toQ : ℝ) ≤ ((L3624Cq i).toQ : ℝ) := by
  intro i
  have h : (L3624Lo i).toQ ≤ (L3624Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3624Hhi : ∀ i, ((L3624Cq i).toQ : ℝ) ≤ ((L3624Hi i).toQ : ℝ) := by
  intro i
  have h : (L3624Cq i).toQ ≤ (L3624Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3624Hwlo : ∀ i, ((L3624Cq i).toQ : ℝ) - ((L3624Lo i).toQ : ℝ) ≤ ((L3624Wq i).toQ : ℝ) := by
  intro i
  have h : (L3624Cq i).toQ - (L3624Lo i).toQ ≤ (L3624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3624Hwhi : ∀ i, ((L3624Hi i).toQ : ℝ) - ((L3624Cq i).toQ : ℝ) ≤ ((L3624Wq i).toQ : ℝ) := by
  intro i
  have h : (L3624Hi i).toQ - (L3624Cq i).toQ ≤ (L3624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3624Ctx : NLCtx L3624Cert :=
  mkCtx L3624Cert L3624Hlo L3624Hhi L3624Hwlo L3624Hwhi

/-- **The packed terminal accepts `L3624`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3624Term : pCheckTerm L3624W L3624Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3624TermPos : ∀ x ∈ L3624Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3624Ctx) L3624W_le L3624W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3624Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3624Shape pshapes_len)
    L3624Shape hpos hfoldPS L3624Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3624Bank {x : Fin 6 → ℝ} (hx : x ∈ L3624Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3624TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3625 -/

def L3625Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3625Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3625Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3625Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3625Cert : NLICert6 := mkRad2Cert L3625Lo L3625Hi L3625Cq L3625Wq

def L3625W : Fin 6 → PInt := rad2W L3625Cert

theorem L3625W_le : ∀ i, (L3625Cert.wq i).toQ ≤ (L3625W i).toQ := rad2W_le _

theorem L3625W_nonneg : ∀ i, 0 ≤ (L3625Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3625Wq i).toQ := by fin_cases i <;> norm_num [L3625Wq, QR.toQ]
  exact h

theorem L3625Shape : L3625Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3625Hlo : ∀ i, ((L3625Lo i).toQ : ℝ) ≤ ((L3625Cq i).toQ : ℝ) := by
  intro i
  have h : (L3625Lo i).toQ ≤ (L3625Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3625Hhi : ∀ i, ((L3625Cq i).toQ : ℝ) ≤ ((L3625Hi i).toQ : ℝ) := by
  intro i
  have h : (L3625Cq i).toQ ≤ (L3625Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3625Hwlo : ∀ i, ((L3625Cq i).toQ : ℝ) - ((L3625Lo i).toQ : ℝ) ≤ ((L3625Wq i).toQ : ℝ) := by
  intro i
  have h : (L3625Cq i).toQ - (L3625Lo i).toQ ≤ (L3625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3625Hwhi : ∀ i, ((L3625Hi i).toQ : ℝ) - ((L3625Cq i).toQ : ℝ) ≤ ((L3625Wq i).toQ : ℝ) := by
  intro i
  have h : (L3625Hi i).toQ - (L3625Cq i).toQ ≤ (L3625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3625Ctx : NLCtx L3625Cert :=
  mkCtx L3625Cert L3625Hlo L3625Hhi L3625Hwlo L3625Hwhi

/-- **The packed terminal accepts `L3625`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3625Term : pCheckTerm L3625W L3625Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3625TermPos : ∀ x ∈ L3625Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3625Ctx) L3625W_le L3625W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3625Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3625Shape pshapes_len)
    L3625Shape hpos hfoldPS L3625Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3625Bank {x : Fin 6 → ℝ} (hx : x ∈ L3625Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3625TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3626 -/

def L3626Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3626Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3626Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3626Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3626Cert : NLICert6 := mkRad2Cert L3626Lo L3626Hi L3626Cq L3626Wq

def L3626W : Fin 6 → PInt := rad2W L3626Cert

theorem L3626W_le : ∀ i, (L3626Cert.wq i).toQ ≤ (L3626W i).toQ := rad2W_le _

theorem L3626W_nonneg : ∀ i, 0 ≤ (L3626Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3626Wq i).toQ := by fin_cases i <;> norm_num [L3626Wq, QR.toQ]
  exact h

theorem L3626Shape : L3626Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3626Hlo : ∀ i, ((L3626Lo i).toQ : ℝ) ≤ ((L3626Cq i).toQ : ℝ) := by
  intro i
  have h : (L3626Lo i).toQ ≤ (L3626Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3626Hhi : ∀ i, ((L3626Cq i).toQ : ℝ) ≤ ((L3626Hi i).toQ : ℝ) := by
  intro i
  have h : (L3626Cq i).toQ ≤ (L3626Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3626Hwlo : ∀ i, ((L3626Cq i).toQ : ℝ) - ((L3626Lo i).toQ : ℝ) ≤ ((L3626Wq i).toQ : ℝ) := by
  intro i
  have h : (L3626Cq i).toQ - (L3626Lo i).toQ ≤ (L3626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3626Hwhi : ∀ i, ((L3626Hi i).toQ : ℝ) - ((L3626Cq i).toQ : ℝ) ≤ ((L3626Wq i).toQ : ℝ) := by
  intro i
  have h : (L3626Hi i).toQ - (L3626Cq i).toQ ≤ (L3626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3626Ctx : NLCtx L3626Cert :=
  mkCtx L3626Cert L3626Hlo L3626Hhi L3626Hwlo L3626Hwhi

/-- **The packed terminal accepts `L3626`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3626Term : pCheckTerm L3626W L3626Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3626TermPos : ∀ x ∈ L3626Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3626Ctx) L3626W_le L3626W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3626Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3626Shape pshapes_len)
    L3626Shape hpos hfoldPS L3626Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3626Bank {x : Fin 6 → ℝ} (hx : x ∈ L3626Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3626TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3627 -/

def L3627Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3627Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3627Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3627Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3627Cert : NLICert6 := mkRad2Cert L3627Lo L3627Hi L3627Cq L3627Wq

def L3627W : Fin 6 → PInt := rad2W L3627Cert

theorem L3627W_le : ∀ i, (L3627Cert.wq i).toQ ≤ (L3627W i).toQ := rad2W_le _

theorem L3627W_nonneg : ∀ i, 0 ≤ (L3627Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3627Wq i).toQ := by fin_cases i <;> norm_num [L3627Wq, QR.toQ]
  exact h

theorem L3627Shape : L3627Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3627Hlo : ∀ i, ((L3627Lo i).toQ : ℝ) ≤ ((L3627Cq i).toQ : ℝ) := by
  intro i
  have h : (L3627Lo i).toQ ≤ (L3627Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3627Hhi : ∀ i, ((L3627Cq i).toQ : ℝ) ≤ ((L3627Hi i).toQ : ℝ) := by
  intro i
  have h : (L3627Cq i).toQ ≤ (L3627Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3627Hwlo : ∀ i, ((L3627Cq i).toQ : ℝ) - ((L3627Lo i).toQ : ℝ) ≤ ((L3627Wq i).toQ : ℝ) := by
  intro i
  have h : (L3627Cq i).toQ - (L3627Lo i).toQ ≤ (L3627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3627Hwhi : ∀ i, ((L3627Hi i).toQ : ℝ) - ((L3627Cq i).toQ : ℝ) ≤ ((L3627Wq i).toQ : ℝ) := by
  intro i
  have h : (L3627Hi i).toQ - (L3627Cq i).toQ ≤ (L3627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3627Ctx : NLCtx L3627Cert :=
  mkCtx L3627Cert L3627Hlo L3627Hhi L3627Hwlo L3627Hwhi

/-- **The packed terminal accepts `L3627`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3627Term : pCheckTerm L3627W L3627Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3627TermPos : ∀ x ∈ L3627Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3627Ctx) L3627W_le L3627W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3627Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3627Shape pshapes_len)
    L3627Shape hpos hfoldPS L3627Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3627Bank {x : Fin 6 → ℝ} (hx : x ∈ L3627Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3627TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3628 -/

def L3628Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3628Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3628Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3628Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3628Cert : NLICert6 := mkRad2Cert L3628Lo L3628Hi L3628Cq L3628Wq

def L3628W : Fin 6 → PInt := rad2W L3628Cert

theorem L3628W_le : ∀ i, (L3628Cert.wq i).toQ ≤ (L3628W i).toQ := rad2W_le _

theorem L3628W_nonneg : ∀ i, 0 ≤ (L3628Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3628Wq i).toQ := by fin_cases i <;> norm_num [L3628Wq, QR.toQ]
  exact h

theorem L3628Shape : L3628Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3628Hlo : ∀ i, ((L3628Lo i).toQ : ℝ) ≤ ((L3628Cq i).toQ : ℝ) := by
  intro i
  have h : (L3628Lo i).toQ ≤ (L3628Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3628Hhi : ∀ i, ((L3628Cq i).toQ : ℝ) ≤ ((L3628Hi i).toQ : ℝ) := by
  intro i
  have h : (L3628Cq i).toQ ≤ (L3628Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3628Hwlo : ∀ i, ((L3628Cq i).toQ : ℝ) - ((L3628Lo i).toQ : ℝ) ≤ ((L3628Wq i).toQ : ℝ) := by
  intro i
  have h : (L3628Cq i).toQ - (L3628Lo i).toQ ≤ (L3628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3628Hwhi : ∀ i, ((L3628Hi i).toQ : ℝ) - ((L3628Cq i).toQ : ℝ) ≤ ((L3628Wq i).toQ : ℝ) := by
  intro i
  have h : (L3628Hi i).toQ - (L3628Cq i).toQ ≤ (L3628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3628Ctx : NLCtx L3628Cert :=
  mkCtx L3628Cert L3628Hlo L3628Hhi L3628Hwlo L3628Hwhi

/-- **The packed terminal accepts `L3628`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3628Term : pCheckTerm L3628W L3628Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3628TermPos : ∀ x ∈ L3628Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3628Ctx) L3628W_le L3628W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3628Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3628Shape pshapes_len)
    L3628Shape hpos hfoldPS L3628Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3628Bank {x : Fin 6 → ℝ} (hx : x ∈ L3628Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3628TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3629 -/

def L3629Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3629Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3629Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3629Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3629Cert : NLICert6 := mkRad2Cert L3629Lo L3629Hi L3629Cq L3629Wq

def L3629W : Fin 6 → PInt := rad2W L3629Cert

theorem L3629W_le : ∀ i, (L3629Cert.wq i).toQ ≤ (L3629W i).toQ := rad2W_le _

theorem L3629W_nonneg : ∀ i, 0 ≤ (L3629Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3629Wq i).toQ := by fin_cases i <;> norm_num [L3629Wq, QR.toQ]
  exact h

theorem L3629Shape : L3629Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3629Hlo : ∀ i, ((L3629Lo i).toQ : ℝ) ≤ ((L3629Cq i).toQ : ℝ) := by
  intro i
  have h : (L3629Lo i).toQ ≤ (L3629Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3629Hhi : ∀ i, ((L3629Cq i).toQ : ℝ) ≤ ((L3629Hi i).toQ : ℝ) := by
  intro i
  have h : (L3629Cq i).toQ ≤ (L3629Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3629Hwlo : ∀ i, ((L3629Cq i).toQ : ℝ) - ((L3629Lo i).toQ : ℝ) ≤ ((L3629Wq i).toQ : ℝ) := by
  intro i
  have h : (L3629Cq i).toQ - (L3629Lo i).toQ ≤ (L3629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3629Hwhi : ∀ i, ((L3629Hi i).toQ : ℝ) - ((L3629Cq i).toQ : ℝ) ≤ ((L3629Wq i).toQ : ℝ) := by
  intro i
  have h : (L3629Hi i).toQ - (L3629Cq i).toQ ≤ (L3629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3629Ctx : NLCtx L3629Cert :=
  mkCtx L3629Cert L3629Hlo L3629Hhi L3629Hwlo L3629Hwhi

/-- **The packed terminal accepts `L3629`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3629Term : pCheckTerm L3629W L3629Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3629TermPos : ∀ x ∈ L3629Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3629Ctx) L3629W_le L3629W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3629Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3629Shape pshapes_len)
    L3629Shape hpos hfoldPS L3629Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3629Bank {x : Fin 6 → ℝ} (hx : x ∈ L3629Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3629TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3630 -/

def L3630Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3630Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3630Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3630Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3630Cert : NLICert6 := mkRad2Cert L3630Lo L3630Hi L3630Cq L3630Wq

def L3630W : Fin 6 → PInt := rad2W L3630Cert

theorem L3630W_le : ∀ i, (L3630Cert.wq i).toQ ≤ (L3630W i).toQ := rad2W_le _

theorem L3630W_nonneg : ∀ i, 0 ≤ (L3630Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3630Wq i).toQ := by fin_cases i <;> norm_num [L3630Wq, QR.toQ]
  exact h

theorem L3630Shape : L3630Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3630Hlo : ∀ i, ((L3630Lo i).toQ : ℝ) ≤ ((L3630Cq i).toQ : ℝ) := by
  intro i
  have h : (L3630Lo i).toQ ≤ (L3630Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3630Hhi : ∀ i, ((L3630Cq i).toQ : ℝ) ≤ ((L3630Hi i).toQ : ℝ) := by
  intro i
  have h : (L3630Cq i).toQ ≤ (L3630Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3630Hwlo : ∀ i, ((L3630Cq i).toQ : ℝ) - ((L3630Lo i).toQ : ℝ) ≤ ((L3630Wq i).toQ : ℝ) := by
  intro i
  have h : (L3630Cq i).toQ - (L3630Lo i).toQ ≤ (L3630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3630Hwhi : ∀ i, ((L3630Hi i).toQ : ℝ) - ((L3630Cq i).toQ : ℝ) ≤ ((L3630Wq i).toQ : ℝ) := by
  intro i
  have h : (L3630Hi i).toQ - (L3630Cq i).toQ ≤ (L3630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3630Ctx : NLCtx L3630Cert :=
  mkCtx L3630Cert L3630Hlo L3630Hhi L3630Hwlo L3630Hwhi

/-- **The packed terminal accepts `L3630`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3630Term : pCheckTerm L3630W L3630Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3630TermPos : ∀ x ∈ L3630Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3630Ctx) L3630W_le L3630W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3630Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3630Shape pshapes_len)
    L3630Shape hpos hfoldPS L3630Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3630Bank {x : Fin 6 → ℝ} (hx : x ∈ L3630Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3630TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3631 -/

def L3631Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L3631Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L3631Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(120279 : Int), 49999⟩]
def L3631Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L3631Cert : NLICert6 := mkRad2Cert L3631Lo L3631Hi L3631Cq L3631Wq

def L3631W : Fin 6 → PInt := rad2W L3631Cert

theorem L3631W_le : ∀ i, (L3631Cert.wq i).toQ ≤ (L3631W i).toQ := rad2W_le _

theorem L3631W_nonneg : ∀ i, 0 ≤ (L3631Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3631Wq i).toQ := by fin_cases i <;> norm_num [L3631Wq, QR.toQ]
  exact h

theorem L3631Shape : L3631Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3631Hlo : ∀ i, ((L3631Lo i).toQ : ℝ) ≤ ((L3631Cq i).toQ : ℝ) := by
  intro i
  have h : (L3631Lo i).toQ ≤ (L3631Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3631Hhi : ∀ i, ((L3631Cq i).toQ : ℝ) ≤ ((L3631Hi i).toQ : ℝ) := by
  intro i
  have h : (L3631Cq i).toQ ≤ (L3631Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3631Hwlo : ∀ i, ((L3631Cq i).toQ : ℝ) - ((L3631Lo i).toQ : ℝ) ≤ ((L3631Wq i).toQ : ℝ) := by
  intro i
  have h : (L3631Cq i).toQ - (L3631Lo i).toQ ≤ (L3631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3631Hwhi : ∀ i, ((L3631Hi i).toQ : ℝ) - ((L3631Cq i).toQ : ℝ) ≤ ((L3631Wq i).toQ : ℝ) := by
  intro i
  have h : (L3631Hi i).toQ - (L3631Cq i).toQ ≤ (L3631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3631Ctx : NLCtx L3631Cert :=
  mkCtx L3631Cert L3631Hlo L3631Hhi L3631Hwlo L3631Hwhi

/-- **The packed terminal accepts `L3631`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3631Term : pCheckTerm L3631W L3631Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3631TermPos : ∀ x ∈ L3631Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3631Ctx) L3631W_le L3631W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3631Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3631Shape pshapes_len)
    L3631Shape hpos hfoldPS L3631Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3631Bank {x : Fin 6 → ℝ} (hx : x ∈ L3631Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3631TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
