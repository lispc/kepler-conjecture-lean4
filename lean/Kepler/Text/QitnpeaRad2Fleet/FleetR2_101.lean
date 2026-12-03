/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_101 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1616 -/

def L1616Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1616Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1616Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1616Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1616Cert : NLICert6 := mkRad2Cert L1616Lo L1616Hi L1616Cq L1616Wq

def L1616W : Fin 6 → PInt := rad2W L1616Cert

theorem L1616W_le : ∀ i, (L1616Cert.wq i).toQ ≤ (L1616W i).toQ := rad2W_le _

theorem L1616W_nonneg : ∀ i, 0 ≤ (L1616Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1616Wq i).toQ := by fin_cases i <;> norm_num [L1616Wq, QR.toQ]
  exact h

theorem L1616Shape : L1616Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1616Hlo : ∀ i, ((L1616Lo i).toQ : ℝ) ≤ ((L1616Cq i).toQ : ℝ) := by
  intro i
  have h : (L1616Lo i).toQ ≤ (L1616Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1616Hhi : ∀ i, ((L1616Cq i).toQ : ℝ) ≤ ((L1616Hi i).toQ : ℝ) := by
  intro i
  have h : (L1616Cq i).toQ ≤ (L1616Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1616Hwlo : ∀ i, ((L1616Cq i).toQ : ℝ) - ((L1616Lo i).toQ : ℝ) ≤ ((L1616Wq i).toQ : ℝ) := by
  intro i
  have h : (L1616Cq i).toQ - (L1616Lo i).toQ ≤ (L1616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1616Hwhi : ∀ i, ((L1616Hi i).toQ : ℝ) - ((L1616Cq i).toQ : ℝ) ≤ ((L1616Wq i).toQ : ℝ) := by
  intro i
  have h : (L1616Hi i).toQ - (L1616Cq i).toQ ≤ (L1616Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1616Ctx : NLCtx L1616Cert :=
  mkCtx L1616Cert L1616Hlo L1616Hhi L1616Hwlo L1616Hwhi

/-- **The packed terminal accepts `L1616`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1616Term : pCheckTerm L1616W L1616Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1616TermPos : ∀ x ∈ L1616Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1616Ctx) L1616W_le L1616W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1616Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1616Shape pshapes_len)
    L1616Shape hpos hfoldPS L1616Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1616Bank {x : Fin 6 → ℝ} (hx : x ∈ L1616Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1616TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1617 -/

def L1617Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1617Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1617Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1617Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1617Cert : NLICert6 := mkRad2Cert L1617Lo L1617Hi L1617Cq L1617Wq

def L1617W : Fin 6 → PInt := rad2W L1617Cert

theorem L1617W_le : ∀ i, (L1617Cert.wq i).toQ ≤ (L1617W i).toQ := rad2W_le _

theorem L1617W_nonneg : ∀ i, 0 ≤ (L1617Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1617Wq i).toQ := by fin_cases i <;> norm_num [L1617Wq, QR.toQ]
  exact h

theorem L1617Shape : L1617Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1617Hlo : ∀ i, ((L1617Lo i).toQ : ℝ) ≤ ((L1617Cq i).toQ : ℝ) := by
  intro i
  have h : (L1617Lo i).toQ ≤ (L1617Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1617Hhi : ∀ i, ((L1617Cq i).toQ : ℝ) ≤ ((L1617Hi i).toQ : ℝ) := by
  intro i
  have h : (L1617Cq i).toQ ≤ (L1617Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1617Hwlo : ∀ i, ((L1617Cq i).toQ : ℝ) - ((L1617Lo i).toQ : ℝ) ≤ ((L1617Wq i).toQ : ℝ) := by
  intro i
  have h : (L1617Cq i).toQ - (L1617Lo i).toQ ≤ (L1617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1617Hwhi : ∀ i, ((L1617Hi i).toQ : ℝ) - ((L1617Cq i).toQ : ℝ) ≤ ((L1617Wq i).toQ : ℝ) := by
  intro i
  have h : (L1617Hi i).toQ - (L1617Cq i).toQ ≤ (L1617Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1617Ctx : NLCtx L1617Cert :=
  mkCtx L1617Cert L1617Hlo L1617Hhi L1617Hwlo L1617Hwhi

/-- **The packed terminal accepts `L1617`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1617Term : pCheckTerm L1617W L1617Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1617TermPos : ∀ x ∈ L1617Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1617Ctx) L1617W_le L1617W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1617Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1617Shape pshapes_len)
    L1617Shape hpos hfoldPS L1617Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1617Bank {x : Fin 6 → ℝ} (hx : x ∈ L1617Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1617TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1618 -/

def L1618Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1618Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1618Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1618Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1618Cert : NLICert6 := mkRad2Cert L1618Lo L1618Hi L1618Cq L1618Wq

def L1618W : Fin 6 → PInt := rad2W L1618Cert

theorem L1618W_le : ∀ i, (L1618Cert.wq i).toQ ≤ (L1618W i).toQ := rad2W_le _

theorem L1618W_nonneg : ∀ i, 0 ≤ (L1618Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1618Wq i).toQ := by fin_cases i <;> norm_num [L1618Wq, QR.toQ]
  exact h

theorem L1618Shape : L1618Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1618Hlo : ∀ i, ((L1618Lo i).toQ : ℝ) ≤ ((L1618Cq i).toQ : ℝ) := by
  intro i
  have h : (L1618Lo i).toQ ≤ (L1618Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1618Hhi : ∀ i, ((L1618Cq i).toQ : ℝ) ≤ ((L1618Hi i).toQ : ℝ) := by
  intro i
  have h : (L1618Cq i).toQ ≤ (L1618Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1618Hwlo : ∀ i, ((L1618Cq i).toQ : ℝ) - ((L1618Lo i).toQ : ℝ) ≤ ((L1618Wq i).toQ : ℝ) := by
  intro i
  have h : (L1618Cq i).toQ - (L1618Lo i).toQ ≤ (L1618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1618Hwhi : ∀ i, ((L1618Hi i).toQ : ℝ) - ((L1618Cq i).toQ : ℝ) ≤ ((L1618Wq i).toQ : ℝ) := by
  intro i
  have h : (L1618Hi i).toQ - (L1618Cq i).toQ ≤ (L1618Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1618Ctx : NLCtx L1618Cert :=
  mkCtx L1618Cert L1618Hlo L1618Hhi L1618Hwlo L1618Hwhi

/-- **The packed terminal accepts `L1618`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1618Term : pCheckTerm L1618W L1618Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1618TermPos : ∀ x ∈ L1618Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1618Ctx) L1618W_le L1618W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1618Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1618Shape pshapes_len)
    L1618Shape hpos hfoldPS L1618Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1618Bank {x : Fin 6 → ℝ} (hx : x ∈ L1618Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1618TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1619 -/

def L1619Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1619Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1619Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1619Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1619Cert : NLICert6 := mkRad2Cert L1619Lo L1619Hi L1619Cq L1619Wq

def L1619W : Fin 6 → PInt := rad2W L1619Cert

theorem L1619W_le : ∀ i, (L1619Cert.wq i).toQ ≤ (L1619W i).toQ := rad2W_le _

theorem L1619W_nonneg : ∀ i, 0 ≤ (L1619Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1619Wq i).toQ := by fin_cases i <;> norm_num [L1619Wq, QR.toQ]
  exact h

theorem L1619Shape : L1619Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1619Hlo : ∀ i, ((L1619Lo i).toQ : ℝ) ≤ ((L1619Cq i).toQ : ℝ) := by
  intro i
  have h : (L1619Lo i).toQ ≤ (L1619Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1619Hhi : ∀ i, ((L1619Cq i).toQ : ℝ) ≤ ((L1619Hi i).toQ : ℝ) := by
  intro i
  have h : (L1619Cq i).toQ ≤ (L1619Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1619Hwlo : ∀ i, ((L1619Cq i).toQ : ℝ) - ((L1619Lo i).toQ : ℝ) ≤ ((L1619Wq i).toQ : ℝ) := by
  intro i
  have h : (L1619Cq i).toQ - (L1619Lo i).toQ ≤ (L1619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1619Hwhi : ∀ i, ((L1619Hi i).toQ : ℝ) - ((L1619Cq i).toQ : ℝ) ≤ ((L1619Wq i).toQ : ℝ) := by
  intro i
  have h : (L1619Hi i).toQ - (L1619Cq i).toQ ≤ (L1619Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1619Ctx : NLCtx L1619Cert :=
  mkCtx L1619Cert L1619Hlo L1619Hhi L1619Hwlo L1619Hwhi

/-- **The packed terminal accepts `L1619`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1619Term : pCheckTerm L1619W L1619Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1619TermPos : ∀ x ∈ L1619Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1619Ctx) L1619W_le L1619W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1619Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1619Shape pshapes_len)
    L1619Shape hpos hfoldPS L1619Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1619Bank {x : Fin 6 → ℝ} (hx : x ∈ L1619Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1619TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1620 -/

def L1620Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1620Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1620Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1620Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1620Cert : NLICert6 := mkRad2Cert L1620Lo L1620Hi L1620Cq L1620Wq

def L1620W : Fin 6 → PInt := rad2W L1620Cert

theorem L1620W_le : ∀ i, (L1620Cert.wq i).toQ ≤ (L1620W i).toQ := rad2W_le _

theorem L1620W_nonneg : ∀ i, 0 ≤ (L1620Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1620Wq i).toQ := by fin_cases i <;> norm_num [L1620Wq, QR.toQ]
  exact h

theorem L1620Shape : L1620Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1620Hlo : ∀ i, ((L1620Lo i).toQ : ℝ) ≤ ((L1620Cq i).toQ : ℝ) := by
  intro i
  have h : (L1620Lo i).toQ ≤ (L1620Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1620Hhi : ∀ i, ((L1620Cq i).toQ : ℝ) ≤ ((L1620Hi i).toQ : ℝ) := by
  intro i
  have h : (L1620Cq i).toQ ≤ (L1620Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1620Hwlo : ∀ i, ((L1620Cq i).toQ : ℝ) - ((L1620Lo i).toQ : ℝ) ≤ ((L1620Wq i).toQ : ℝ) := by
  intro i
  have h : (L1620Cq i).toQ - (L1620Lo i).toQ ≤ (L1620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1620Hwhi : ∀ i, ((L1620Hi i).toQ : ℝ) - ((L1620Cq i).toQ : ℝ) ≤ ((L1620Wq i).toQ : ℝ) := by
  intro i
  have h : (L1620Hi i).toQ - (L1620Cq i).toQ ≤ (L1620Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1620Ctx : NLCtx L1620Cert :=
  mkCtx L1620Cert L1620Hlo L1620Hhi L1620Hwlo L1620Hwhi

/-- **The packed terminal accepts `L1620`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1620Term : pCheckTerm L1620W L1620Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1620TermPos : ∀ x ∈ L1620Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1620Ctx) L1620W_le L1620W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1620Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1620Shape pshapes_len)
    L1620Shape hpos hfoldPS L1620Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1620Bank {x : Fin 6 → ℝ} (hx : x ∈ L1620Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1620TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1621 -/

def L1621Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1621Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1621Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1621Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1621Cert : NLICert6 := mkRad2Cert L1621Lo L1621Hi L1621Cq L1621Wq

def L1621W : Fin 6 → PInt := rad2W L1621Cert

theorem L1621W_le : ∀ i, (L1621Cert.wq i).toQ ≤ (L1621W i).toQ := rad2W_le _

theorem L1621W_nonneg : ∀ i, 0 ≤ (L1621Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1621Wq i).toQ := by fin_cases i <;> norm_num [L1621Wq, QR.toQ]
  exact h

theorem L1621Shape : L1621Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1621Hlo : ∀ i, ((L1621Lo i).toQ : ℝ) ≤ ((L1621Cq i).toQ : ℝ) := by
  intro i
  have h : (L1621Lo i).toQ ≤ (L1621Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1621Hhi : ∀ i, ((L1621Cq i).toQ : ℝ) ≤ ((L1621Hi i).toQ : ℝ) := by
  intro i
  have h : (L1621Cq i).toQ ≤ (L1621Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1621Hwlo : ∀ i, ((L1621Cq i).toQ : ℝ) - ((L1621Lo i).toQ : ℝ) ≤ ((L1621Wq i).toQ : ℝ) := by
  intro i
  have h : (L1621Cq i).toQ - (L1621Lo i).toQ ≤ (L1621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1621Hwhi : ∀ i, ((L1621Hi i).toQ : ℝ) - ((L1621Cq i).toQ : ℝ) ≤ ((L1621Wq i).toQ : ℝ) := by
  intro i
  have h : (L1621Hi i).toQ - (L1621Cq i).toQ ≤ (L1621Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1621Ctx : NLCtx L1621Cert :=
  mkCtx L1621Cert L1621Hlo L1621Hhi L1621Hwlo L1621Hwhi

/-- **The packed terminal accepts `L1621`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1621Term : pCheckTerm L1621W L1621Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1621TermPos : ∀ x ∈ L1621Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1621Ctx) L1621W_le L1621W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1621Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1621Shape pshapes_len)
    L1621Shape hpos hfoldPS L1621Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1621Bank {x : Fin 6 → ℝ} (hx : x ∈ L1621Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1621TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1622 -/

def L1622Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1622Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1622Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1622Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1622Cert : NLICert6 := mkRad2Cert L1622Lo L1622Hi L1622Cq L1622Wq

def L1622W : Fin 6 → PInt := rad2W L1622Cert

theorem L1622W_le : ∀ i, (L1622Cert.wq i).toQ ≤ (L1622W i).toQ := rad2W_le _

theorem L1622W_nonneg : ∀ i, 0 ≤ (L1622Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1622Wq i).toQ := by fin_cases i <;> norm_num [L1622Wq, QR.toQ]
  exact h

theorem L1622Shape : L1622Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1622Hlo : ∀ i, ((L1622Lo i).toQ : ℝ) ≤ ((L1622Cq i).toQ : ℝ) := by
  intro i
  have h : (L1622Lo i).toQ ≤ (L1622Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1622Hhi : ∀ i, ((L1622Cq i).toQ : ℝ) ≤ ((L1622Hi i).toQ : ℝ) := by
  intro i
  have h : (L1622Cq i).toQ ≤ (L1622Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1622Hwlo : ∀ i, ((L1622Cq i).toQ : ℝ) - ((L1622Lo i).toQ : ℝ) ≤ ((L1622Wq i).toQ : ℝ) := by
  intro i
  have h : (L1622Cq i).toQ - (L1622Lo i).toQ ≤ (L1622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1622Hwhi : ∀ i, ((L1622Hi i).toQ : ℝ) - ((L1622Cq i).toQ : ℝ) ≤ ((L1622Wq i).toQ : ℝ) := by
  intro i
  have h : (L1622Hi i).toQ - (L1622Cq i).toQ ≤ (L1622Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1622Ctx : NLCtx L1622Cert :=
  mkCtx L1622Cert L1622Hlo L1622Hhi L1622Hwlo L1622Hwhi

/-- **The packed terminal accepts `L1622`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1622Term : pCheckTerm L1622W L1622Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1622TermPos : ∀ x ∈ L1622Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1622Ctx) L1622W_le L1622W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1622Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1622Shape pshapes_len)
    L1622Shape hpos hfoldPS L1622Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1622Bank {x : Fin 6 → ℝ} (hx : x ∈ L1622Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1622TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1623 -/

def L1623Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1623Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1623Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1623Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1623Cert : NLICert6 := mkRad2Cert L1623Lo L1623Hi L1623Cq L1623Wq

def L1623W : Fin 6 → PInt := rad2W L1623Cert

theorem L1623W_le : ∀ i, (L1623Cert.wq i).toQ ≤ (L1623W i).toQ := rad2W_le _

theorem L1623W_nonneg : ∀ i, 0 ≤ (L1623Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1623Wq i).toQ := by fin_cases i <;> norm_num [L1623Wq, QR.toQ]
  exact h

theorem L1623Shape : L1623Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1623Hlo : ∀ i, ((L1623Lo i).toQ : ℝ) ≤ ((L1623Cq i).toQ : ℝ) := by
  intro i
  have h : (L1623Lo i).toQ ≤ (L1623Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1623Hhi : ∀ i, ((L1623Cq i).toQ : ℝ) ≤ ((L1623Hi i).toQ : ℝ) := by
  intro i
  have h : (L1623Cq i).toQ ≤ (L1623Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1623Hwlo : ∀ i, ((L1623Cq i).toQ : ℝ) - ((L1623Lo i).toQ : ℝ) ≤ ((L1623Wq i).toQ : ℝ) := by
  intro i
  have h : (L1623Cq i).toQ - (L1623Lo i).toQ ≤ (L1623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1623Hwhi : ∀ i, ((L1623Hi i).toQ : ℝ) - ((L1623Cq i).toQ : ℝ) ≤ ((L1623Wq i).toQ : ℝ) := by
  intro i
  have h : (L1623Hi i).toQ - (L1623Cq i).toQ ≤ (L1623Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1623Ctx : NLCtx L1623Cert :=
  mkCtx L1623Cert L1623Hlo L1623Hhi L1623Hwlo L1623Hwhi

/-- **The packed terminal accepts `L1623`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1623Term : pCheckTerm L1623W L1623Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1623TermPos : ∀ x ∈ L1623Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1623Ctx) L1623W_le L1623W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1623Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1623Shape pshapes_len)
    L1623Shape hpos hfoldPS L1623Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1623Bank {x : Fin 6 → ℝ} (hx : x ∈ L1623Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1623TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1624 -/

def L1624Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1624Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1624Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1624Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1624Cert : NLICert6 := mkRad2Cert L1624Lo L1624Hi L1624Cq L1624Wq

def L1624W : Fin 6 → PInt := rad2W L1624Cert

theorem L1624W_le : ∀ i, (L1624Cert.wq i).toQ ≤ (L1624W i).toQ := rad2W_le _

theorem L1624W_nonneg : ∀ i, 0 ≤ (L1624Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1624Wq i).toQ := by fin_cases i <;> norm_num [L1624Wq, QR.toQ]
  exact h

theorem L1624Shape : L1624Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1624Hlo : ∀ i, ((L1624Lo i).toQ : ℝ) ≤ ((L1624Cq i).toQ : ℝ) := by
  intro i
  have h : (L1624Lo i).toQ ≤ (L1624Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1624Hhi : ∀ i, ((L1624Cq i).toQ : ℝ) ≤ ((L1624Hi i).toQ : ℝ) := by
  intro i
  have h : (L1624Cq i).toQ ≤ (L1624Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1624Hwlo : ∀ i, ((L1624Cq i).toQ : ℝ) - ((L1624Lo i).toQ : ℝ) ≤ ((L1624Wq i).toQ : ℝ) := by
  intro i
  have h : (L1624Cq i).toQ - (L1624Lo i).toQ ≤ (L1624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1624Hwhi : ∀ i, ((L1624Hi i).toQ : ℝ) - ((L1624Cq i).toQ : ℝ) ≤ ((L1624Wq i).toQ : ℝ) := by
  intro i
  have h : (L1624Hi i).toQ - (L1624Cq i).toQ ≤ (L1624Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1624Ctx : NLCtx L1624Cert :=
  mkCtx L1624Cert L1624Hlo L1624Hhi L1624Hwlo L1624Hwhi

/-- **The packed terminal accepts `L1624`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1624Term : pCheckTerm L1624W L1624Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1624TermPos : ∀ x ∈ L1624Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1624Ctx) L1624W_le L1624W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1624Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1624Shape pshapes_len)
    L1624Shape hpos hfoldPS L1624Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1624Bank {x : Fin 6 → ℝ} (hx : x ∈ L1624Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1624TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1625 -/

def L1625Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1625Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1625Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1625Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1625Cert : NLICert6 := mkRad2Cert L1625Lo L1625Hi L1625Cq L1625Wq

def L1625W : Fin 6 → PInt := rad2W L1625Cert

theorem L1625W_le : ∀ i, (L1625Cert.wq i).toQ ≤ (L1625W i).toQ := rad2W_le _

theorem L1625W_nonneg : ∀ i, 0 ≤ (L1625Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1625Wq i).toQ := by fin_cases i <;> norm_num [L1625Wq, QR.toQ]
  exact h

theorem L1625Shape : L1625Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1625Hlo : ∀ i, ((L1625Lo i).toQ : ℝ) ≤ ((L1625Cq i).toQ : ℝ) := by
  intro i
  have h : (L1625Lo i).toQ ≤ (L1625Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1625Hhi : ∀ i, ((L1625Cq i).toQ : ℝ) ≤ ((L1625Hi i).toQ : ℝ) := by
  intro i
  have h : (L1625Cq i).toQ ≤ (L1625Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1625Hwlo : ∀ i, ((L1625Cq i).toQ : ℝ) - ((L1625Lo i).toQ : ℝ) ≤ ((L1625Wq i).toQ : ℝ) := by
  intro i
  have h : (L1625Cq i).toQ - (L1625Lo i).toQ ≤ (L1625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1625Hwhi : ∀ i, ((L1625Hi i).toQ : ℝ) - ((L1625Cq i).toQ : ℝ) ≤ ((L1625Wq i).toQ : ℝ) := by
  intro i
  have h : (L1625Hi i).toQ - (L1625Cq i).toQ ≤ (L1625Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1625Ctx : NLCtx L1625Cert :=
  mkCtx L1625Cert L1625Hlo L1625Hhi L1625Hwlo L1625Hwhi

/-- **The packed terminal accepts `L1625`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1625Term : pCheckTerm L1625W L1625Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1625TermPos : ∀ x ∈ L1625Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1625Ctx) L1625W_le L1625W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1625Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1625Shape pshapes_len)
    L1625Shape hpos hfoldPS L1625Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1625Bank {x : Fin 6 → ℝ} (hx : x ∈ L1625Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1625TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1626 -/

def L1626Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1626Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1626Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1626Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1626Cert : NLICert6 := mkRad2Cert L1626Lo L1626Hi L1626Cq L1626Wq

def L1626W : Fin 6 → PInt := rad2W L1626Cert

theorem L1626W_le : ∀ i, (L1626Cert.wq i).toQ ≤ (L1626W i).toQ := rad2W_le _

theorem L1626W_nonneg : ∀ i, 0 ≤ (L1626Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1626Wq i).toQ := by fin_cases i <;> norm_num [L1626Wq, QR.toQ]
  exact h

theorem L1626Shape : L1626Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1626Hlo : ∀ i, ((L1626Lo i).toQ : ℝ) ≤ ((L1626Cq i).toQ : ℝ) := by
  intro i
  have h : (L1626Lo i).toQ ≤ (L1626Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1626Hhi : ∀ i, ((L1626Cq i).toQ : ℝ) ≤ ((L1626Hi i).toQ : ℝ) := by
  intro i
  have h : (L1626Cq i).toQ ≤ (L1626Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1626Hwlo : ∀ i, ((L1626Cq i).toQ : ℝ) - ((L1626Lo i).toQ : ℝ) ≤ ((L1626Wq i).toQ : ℝ) := by
  intro i
  have h : (L1626Cq i).toQ - (L1626Lo i).toQ ≤ (L1626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1626Hwhi : ∀ i, ((L1626Hi i).toQ : ℝ) - ((L1626Cq i).toQ : ℝ) ≤ ((L1626Wq i).toQ : ℝ) := by
  intro i
  have h : (L1626Hi i).toQ - (L1626Cq i).toQ ≤ (L1626Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1626Ctx : NLCtx L1626Cert :=
  mkCtx L1626Cert L1626Hlo L1626Hhi L1626Hwlo L1626Hwhi

/-- **The packed terminal accepts `L1626`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1626Term : pCheckTerm L1626W L1626Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1626TermPos : ∀ x ∈ L1626Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1626Ctx) L1626W_le L1626W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1626Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1626Shape pshapes_len)
    L1626Shape hpos hfoldPS L1626Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1626Bank {x : Fin 6 → ℝ} (hx : x ∈ L1626Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1626TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1627 -/

def L1627Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1627Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1627Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1627Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1627Cert : NLICert6 := mkRad2Cert L1627Lo L1627Hi L1627Cq L1627Wq

def L1627W : Fin 6 → PInt := rad2W L1627Cert

theorem L1627W_le : ∀ i, (L1627Cert.wq i).toQ ≤ (L1627W i).toQ := rad2W_le _

theorem L1627W_nonneg : ∀ i, 0 ≤ (L1627Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1627Wq i).toQ := by fin_cases i <;> norm_num [L1627Wq, QR.toQ]
  exact h

theorem L1627Shape : L1627Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1627Hlo : ∀ i, ((L1627Lo i).toQ : ℝ) ≤ ((L1627Cq i).toQ : ℝ) := by
  intro i
  have h : (L1627Lo i).toQ ≤ (L1627Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1627Hhi : ∀ i, ((L1627Cq i).toQ : ℝ) ≤ ((L1627Hi i).toQ : ℝ) := by
  intro i
  have h : (L1627Cq i).toQ ≤ (L1627Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1627Hwlo : ∀ i, ((L1627Cq i).toQ : ℝ) - ((L1627Lo i).toQ : ℝ) ≤ ((L1627Wq i).toQ : ℝ) := by
  intro i
  have h : (L1627Cq i).toQ - (L1627Lo i).toQ ≤ (L1627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1627Hwhi : ∀ i, ((L1627Hi i).toQ : ℝ) - ((L1627Cq i).toQ : ℝ) ≤ ((L1627Wq i).toQ : ℝ) := by
  intro i
  have h : (L1627Hi i).toQ - (L1627Cq i).toQ ≤ (L1627Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1627Ctx : NLCtx L1627Cert :=
  mkCtx L1627Cert L1627Hlo L1627Hhi L1627Hwlo L1627Hwhi

/-- **The packed terminal accepts `L1627`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1627Term : pCheckTerm L1627W L1627Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1627TermPos : ∀ x ∈ L1627Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1627Ctx) L1627W_le L1627W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1627Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1627Shape pshapes_len)
    L1627Shape hpos hfoldPS L1627Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1627Bank {x : Fin 6 → ℝ} (hx : x ∈ L1627Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1627TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1628 -/

def L1628Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1628Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1628Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1628Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1628Cert : NLICert6 := mkRad2Cert L1628Lo L1628Hi L1628Cq L1628Wq

def L1628W : Fin 6 → PInt := rad2W L1628Cert

theorem L1628W_le : ∀ i, (L1628Cert.wq i).toQ ≤ (L1628W i).toQ := rad2W_le _

theorem L1628W_nonneg : ∀ i, 0 ≤ (L1628Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1628Wq i).toQ := by fin_cases i <;> norm_num [L1628Wq, QR.toQ]
  exact h

theorem L1628Shape : L1628Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1628Hlo : ∀ i, ((L1628Lo i).toQ : ℝ) ≤ ((L1628Cq i).toQ : ℝ) := by
  intro i
  have h : (L1628Lo i).toQ ≤ (L1628Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1628Hhi : ∀ i, ((L1628Cq i).toQ : ℝ) ≤ ((L1628Hi i).toQ : ℝ) := by
  intro i
  have h : (L1628Cq i).toQ ≤ (L1628Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1628Hwlo : ∀ i, ((L1628Cq i).toQ : ℝ) - ((L1628Lo i).toQ : ℝ) ≤ ((L1628Wq i).toQ : ℝ) := by
  intro i
  have h : (L1628Cq i).toQ - (L1628Lo i).toQ ≤ (L1628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1628Hwhi : ∀ i, ((L1628Hi i).toQ : ℝ) - ((L1628Cq i).toQ : ℝ) ≤ ((L1628Wq i).toQ : ℝ) := by
  intro i
  have h : (L1628Hi i).toQ - (L1628Cq i).toQ ≤ (L1628Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1628Ctx : NLCtx L1628Cert :=
  mkCtx L1628Cert L1628Hlo L1628Hhi L1628Hwlo L1628Hwhi

/-- **The packed terminal accepts `L1628`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1628Term : pCheckTerm L1628W L1628Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1628TermPos : ∀ x ∈ L1628Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1628Ctx) L1628W_le L1628W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1628Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1628Shape pshapes_len)
    L1628Shape hpos hfoldPS L1628Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1628Bank {x : Fin 6 → ℝ} (hx : x ∈ L1628Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1628TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1629 -/

def L1629Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1629Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1629Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1629Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1629Cert : NLICert6 := mkRad2Cert L1629Lo L1629Hi L1629Cq L1629Wq

def L1629W : Fin 6 → PInt := rad2W L1629Cert

theorem L1629W_le : ∀ i, (L1629Cert.wq i).toQ ≤ (L1629W i).toQ := rad2W_le _

theorem L1629W_nonneg : ∀ i, 0 ≤ (L1629Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1629Wq i).toQ := by fin_cases i <;> norm_num [L1629Wq, QR.toQ]
  exact h

theorem L1629Shape : L1629Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1629Hlo : ∀ i, ((L1629Lo i).toQ : ℝ) ≤ ((L1629Cq i).toQ : ℝ) := by
  intro i
  have h : (L1629Lo i).toQ ≤ (L1629Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1629Hhi : ∀ i, ((L1629Cq i).toQ : ℝ) ≤ ((L1629Hi i).toQ : ℝ) := by
  intro i
  have h : (L1629Cq i).toQ ≤ (L1629Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1629Hwlo : ∀ i, ((L1629Cq i).toQ : ℝ) - ((L1629Lo i).toQ : ℝ) ≤ ((L1629Wq i).toQ : ℝ) := by
  intro i
  have h : (L1629Cq i).toQ - (L1629Lo i).toQ ≤ (L1629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1629Hwhi : ∀ i, ((L1629Hi i).toQ : ℝ) - ((L1629Cq i).toQ : ℝ) ≤ ((L1629Wq i).toQ : ℝ) := by
  intro i
  have h : (L1629Hi i).toQ - (L1629Cq i).toQ ≤ (L1629Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1629Ctx : NLCtx L1629Cert :=
  mkCtx L1629Cert L1629Hlo L1629Hhi L1629Hwlo L1629Hwhi

/-- **The packed terminal accepts `L1629`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1629Term : pCheckTerm L1629W L1629Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1629TermPos : ∀ x ∈ L1629Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1629Ctx) L1629W_le L1629W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1629Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1629Shape pshapes_len)
    L1629Shape hpos hfoldPS L1629Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1629Bank {x : Fin 6 → ℝ} (hx : x ∈ L1629Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1629TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1630 -/

def L1630Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1630Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1630Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1630Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1630Cert : NLICert6 := mkRad2Cert L1630Lo L1630Hi L1630Cq L1630Wq

def L1630W : Fin 6 → PInt := rad2W L1630Cert

theorem L1630W_le : ∀ i, (L1630Cert.wq i).toQ ≤ (L1630W i).toQ := rad2W_le _

theorem L1630W_nonneg : ∀ i, 0 ≤ (L1630Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1630Wq i).toQ := by fin_cases i <;> norm_num [L1630Wq, QR.toQ]
  exact h

theorem L1630Shape : L1630Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1630Hlo : ∀ i, ((L1630Lo i).toQ : ℝ) ≤ ((L1630Cq i).toQ : ℝ) := by
  intro i
  have h : (L1630Lo i).toQ ≤ (L1630Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1630Hhi : ∀ i, ((L1630Cq i).toQ : ℝ) ≤ ((L1630Hi i).toQ : ℝ) := by
  intro i
  have h : (L1630Cq i).toQ ≤ (L1630Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1630Hwlo : ∀ i, ((L1630Cq i).toQ : ℝ) - ((L1630Lo i).toQ : ℝ) ≤ ((L1630Wq i).toQ : ℝ) := by
  intro i
  have h : (L1630Cq i).toQ - (L1630Lo i).toQ ≤ (L1630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1630Hwhi : ∀ i, ((L1630Hi i).toQ : ℝ) - ((L1630Cq i).toQ : ℝ) ≤ ((L1630Wq i).toQ : ℝ) := by
  intro i
  have h : (L1630Hi i).toQ - (L1630Cq i).toQ ≤ (L1630Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1630Ctx : NLCtx L1630Cert :=
  mkCtx L1630Cert L1630Hlo L1630Hhi L1630Hwlo L1630Hwhi

/-- **The packed terminal accepts `L1630`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1630Term : pCheckTerm L1630W L1630Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1630TermPos : ∀ x ∈ L1630Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1630Ctx) L1630W_le L1630W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1630Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1630Shape pshapes_len)
    L1630Shape hpos hfoldPS L1630Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1630Bank {x : Fin 6 → ℝ} (hx : x ∈ L1630Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1630TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1631 -/

def L1631Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1631Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1631Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1631Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1631Cert : NLICert6 := mkRad2Cert L1631Lo L1631Hi L1631Cq L1631Wq

def L1631W : Fin 6 → PInt := rad2W L1631Cert

theorem L1631W_le : ∀ i, (L1631Cert.wq i).toQ ≤ (L1631W i).toQ := rad2W_le _

theorem L1631W_nonneg : ∀ i, 0 ≤ (L1631Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1631Wq i).toQ := by fin_cases i <;> norm_num [L1631Wq, QR.toQ]
  exact h

theorem L1631Shape : L1631Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1631Hlo : ∀ i, ((L1631Lo i).toQ : ℝ) ≤ ((L1631Cq i).toQ : ℝ) := by
  intro i
  have h : (L1631Lo i).toQ ≤ (L1631Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1631Hhi : ∀ i, ((L1631Cq i).toQ : ℝ) ≤ ((L1631Hi i).toQ : ℝ) := by
  intro i
  have h : (L1631Cq i).toQ ≤ (L1631Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1631Hwlo : ∀ i, ((L1631Cq i).toQ : ℝ) - ((L1631Lo i).toQ : ℝ) ≤ ((L1631Wq i).toQ : ℝ) := by
  intro i
  have h : (L1631Cq i).toQ - (L1631Lo i).toQ ≤ (L1631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1631Hwhi : ∀ i, ((L1631Hi i).toQ : ℝ) - ((L1631Cq i).toQ : ℝ) ≤ ((L1631Wq i).toQ : ℝ) := by
  intro i
  have h : (L1631Hi i).toQ - (L1631Cq i).toQ ≤ (L1631Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1631Ctx : NLCtx L1631Cert :=
  mkCtx L1631Cert L1631Hlo L1631Hhi L1631Hwlo L1631Hwhi

/-- **The packed terminal accepts `L1631`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1631Term : pCheckTerm L1631W L1631Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1631TermPos : ∀ x ∈ L1631Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1631Ctx) L1631W_le L1631W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1631Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1631Shape pshapes_len)
    L1631Shape hpos hfoldPS L1631Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1631Bank {x : Fin 6 → ℝ} (hx : x ∈ L1631Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1631TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
