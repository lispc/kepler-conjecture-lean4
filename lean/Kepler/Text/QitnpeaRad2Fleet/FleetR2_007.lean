/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_007 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0112 -/

def L0112Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0112Hi : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0112Cq : Fin 6 → QR := ![⟨(396033 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0112Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0112Cert : NLICert6 := mkRad2Cert L0112Lo L0112Hi L0112Cq L0112Wq

def L0112W : Fin 6 → PInt := rad2W L0112Cert

theorem L0112W_le : ∀ i, (L0112Cert.wq i).toQ ≤ (L0112W i).toQ := rad2W_le _

theorem L0112W_nonneg : ∀ i, 0 ≤ (L0112Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0112Wq i).toQ := by fin_cases i <;> norm_num [L0112Wq, QR.toQ]
  exact h

theorem L0112Shape : L0112Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0112Hlo : ∀ i, ((L0112Lo i).toQ : ℝ) ≤ ((L0112Cq i).toQ : ℝ) := by
  intro i
  have h : (L0112Lo i).toQ ≤ (L0112Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0112Hhi : ∀ i, ((L0112Cq i).toQ : ℝ) ≤ ((L0112Hi i).toQ : ℝ) := by
  intro i
  have h : (L0112Cq i).toQ ≤ (L0112Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0112Hwlo : ∀ i, ((L0112Cq i).toQ : ℝ) - ((L0112Lo i).toQ : ℝ) ≤ ((L0112Wq i).toQ : ℝ) := by
  intro i
  have h : (L0112Cq i).toQ - (L0112Lo i).toQ ≤ (L0112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0112Hwhi : ∀ i, ((L0112Hi i).toQ : ℝ) - ((L0112Cq i).toQ : ℝ) ≤ ((L0112Wq i).toQ : ℝ) := by
  intro i
  have h : (L0112Hi i).toQ - (L0112Cq i).toQ ≤ (L0112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0112Ctx : NLCtx L0112Cert :=
  mkCtx L0112Cert L0112Hlo L0112Hhi L0112Hwlo L0112Hwhi

/-- **The packed terminal accepts `L0112`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0112Term : pCheckTerm L0112W L0112Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0112TermPos : ∀ x ∈ L0112Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0112Ctx) L0112W_le L0112W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0112Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0112Shape pshapes_len)
    L0112Shape hpos hfoldPS L0112Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0112Bank {x : Fin 6 → ℝ} (hx : x ∈ L0112Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0112TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0113 -/

def L0113Lo : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0113Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0113Cq : Fin 6 → QR := ![⟨(399779 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0113Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0113Cert : NLICert6 := mkRad2Cert L0113Lo L0113Hi L0113Cq L0113Wq

def L0113W : Fin 6 → PInt := rad2W L0113Cert

theorem L0113W_le : ∀ i, (L0113Cert.wq i).toQ ≤ (L0113W i).toQ := rad2W_le _

theorem L0113W_nonneg : ∀ i, 0 ≤ (L0113Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0113Wq i).toQ := by fin_cases i <;> norm_num [L0113Wq, QR.toQ]
  exact h

theorem L0113Shape : L0113Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0113Hlo : ∀ i, ((L0113Lo i).toQ : ℝ) ≤ ((L0113Cq i).toQ : ℝ) := by
  intro i
  have h : (L0113Lo i).toQ ≤ (L0113Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0113Hhi : ∀ i, ((L0113Cq i).toQ : ℝ) ≤ ((L0113Hi i).toQ : ℝ) := by
  intro i
  have h : (L0113Cq i).toQ ≤ (L0113Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0113Hwlo : ∀ i, ((L0113Cq i).toQ : ℝ) - ((L0113Lo i).toQ : ℝ) ≤ ((L0113Wq i).toQ : ℝ) := by
  intro i
  have h : (L0113Cq i).toQ - (L0113Lo i).toQ ≤ (L0113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0113Hwhi : ∀ i, ((L0113Hi i).toQ : ℝ) - ((L0113Cq i).toQ : ℝ) ≤ ((L0113Wq i).toQ : ℝ) := by
  intro i
  have h : (L0113Hi i).toQ - (L0113Cq i).toQ ≤ (L0113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0113Ctx : NLCtx L0113Cert :=
  mkCtx L0113Cert L0113Hlo L0113Hhi L0113Hwlo L0113Hwhi

/-- **The packed terminal accepts `L0113`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0113Term : pCheckTerm L0113W L0113Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0113TermPos : ∀ x ∈ L0113Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0113Ctx) L0113W_le L0113W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0113Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0113Shape pshapes_len)
    L0113Shape hpos hfoldPS L0113Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0113Bank {x : Fin 6 → ℝ} (hx : x ∈ L0113Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0113TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0114 -/

def L0114Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0114Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0114Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0114Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0114Cert : NLICert6 := mkRad2Cert L0114Lo L0114Hi L0114Cq L0114Wq

def L0114W : Fin 6 → PInt := rad2W L0114Cert

theorem L0114W_le : ∀ i, (L0114Cert.wq i).toQ ≤ (L0114W i).toQ := rad2W_le _

theorem L0114W_nonneg : ∀ i, 0 ≤ (L0114Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0114Wq i).toQ := by fin_cases i <;> norm_num [L0114Wq, QR.toQ]
  exact h

theorem L0114Shape : L0114Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0114Hlo : ∀ i, ((L0114Lo i).toQ : ℝ) ≤ ((L0114Cq i).toQ : ℝ) := by
  intro i
  have h : (L0114Lo i).toQ ≤ (L0114Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0114Hhi : ∀ i, ((L0114Cq i).toQ : ℝ) ≤ ((L0114Hi i).toQ : ℝ) := by
  intro i
  have h : (L0114Cq i).toQ ≤ (L0114Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0114Hwlo : ∀ i, ((L0114Cq i).toQ : ℝ) - ((L0114Lo i).toQ : ℝ) ≤ ((L0114Wq i).toQ : ℝ) := by
  intro i
  have h : (L0114Cq i).toQ - (L0114Lo i).toQ ≤ (L0114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0114Hwhi : ∀ i, ((L0114Hi i).toQ : ℝ) - ((L0114Cq i).toQ : ℝ) ≤ ((L0114Wq i).toQ : ℝ) := by
  intro i
  have h : (L0114Hi i).toQ - (L0114Cq i).toQ ≤ (L0114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0114Ctx : NLCtx L0114Cert :=
  mkCtx L0114Cert L0114Hlo L0114Hhi L0114Hwlo L0114Hwhi

/-- **The packed terminal accepts `L0114`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0114Term : pCheckTerm L0114W L0114Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0114TermPos : ∀ x ∈ L0114Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0114Ctx) L0114W_le L0114W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0114Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0114Shape pshapes_len)
    L0114Shape hpos hfoldPS L0114Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0114Bank {x : Fin 6 → ℝ} (hx : x ∈ L0114Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0114TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0115 -/

def L0115Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0115Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0115Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0115Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0115Cert : NLICert6 := mkRad2Cert L0115Lo L0115Hi L0115Cq L0115Wq

def L0115W : Fin 6 → PInt := rad2W L0115Cert

theorem L0115W_le : ∀ i, (L0115Cert.wq i).toQ ≤ (L0115W i).toQ := rad2W_le _

theorem L0115W_nonneg : ∀ i, 0 ≤ (L0115Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0115Wq i).toQ := by fin_cases i <;> norm_num [L0115Wq, QR.toQ]
  exact h

theorem L0115Shape : L0115Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0115Hlo : ∀ i, ((L0115Lo i).toQ : ℝ) ≤ ((L0115Cq i).toQ : ℝ) := by
  intro i
  have h : (L0115Lo i).toQ ≤ (L0115Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0115Hhi : ∀ i, ((L0115Cq i).toQ : ℝ) ≤ ((L0115Hi i).toQ : ℝ) := by
  intro i
  have h : (L0115Cq i).toQ ≤ (L0115Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0115Hwlo : ∀ i, ((L0115Cq i).toQ : ℝ) - ((L0115Lo i).toQ : ℝ) ≤ ((L0115Wq i).toQ : ℝ) := by
  intro i
  have h : (L0115Cq i).toQ - (L0115Lo i).toQ ≤ (L0115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0115Hwhi : ∀ i, ((L0115Hi i).toQ : ℝ) - ((L0115Cq i).toQ : ℝ) ≤ ((L0115Wq i).toQ : ℝ) := by
  intro i
  have h : (L0115Hi i).toQ - (L0115Cq i).toQ ≤ (L0115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0115Ctx : NLCtx L0115Cert :=
  mkCtx L0115Cert L0115Hlo L0115Hhi L0115Hwlo L0115Hwhi

/-- **The packed terminal accepts `L0115`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0115Term : pCheckTerm L0115W L0115Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0115TermPos : ∀ x ∈ L0115Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0115Ctx) L0115W_le L0115W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0115Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0115Shape pshapes_len)
    L0115Shape hpos hfoldPS L0115Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0115Bank {x : Fin 6 → ℝ} (hx : x ∈ L0115Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0115TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0116 -/

def L0116Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0116Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0116Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0116Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0116Cert : NLICert6 := mkRad2Cert L0116Lo L0116Hi L0116Cq L0116Wq

def L0116W : Fin 6 → PInt := rad2W L0116Cert

theorem L0116W_le : ∀ i, (L0116Cert.wq i).toQ ≤ (L0116W i).toQ := rad2W_le _

theorem L0116W_nonneg : ∀ i, 0 ≤ (L0116Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0116Wq i).toQ := by fin_cases i <;> norm_num [L0116Wq, QR.toQ]
  exact h

theorem L0116Shape : L0116Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0116Hlo : ∀ i, ((L0116Lo i).toQ : ℝ) ≤ ((L0116Cq i).toQ : ℝ) := by
  intro i
  have h : (L0116Lo i).toQ ≤ (L0116Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0116Hhi : ∀ i, ((L0116Cq i).toQ : ℝ) ≤ ((L0116Hi i).toQ : ℝ) := by
  intro i
  have h : (L0116Cq i).toQ ≤ (L0116Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0116Hwlo : ∀ i, ((L0116Cq i).toQ : ℝ) - ((L0116Lo i).toQ : ℝ) ≤ ((L0116Wq i).toQ : ℝ) := by
  intro i
  have h : (L0116Cq i).toQ - (L0116Lo i).toQ ≤ (L0116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0116Hwhi : ∀ i, ((L0116Hi i).toQ : ℝ) - ((L0116Cq i).toQ : ℝ) ≤ ((L0116Wq i).toQ : ℝ) := by
  intro i
  have h : (L0116Hi i).toQ - (L0116Cq i).toQ ≤ (L0116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0116Ctx : NLCtx L0116Cert :=
  mkCtx L0116Cert L0116Hlo L0116Hhi L0116Hwlo L0116Hwhi

/-- **The packed terminal accepts `L0116`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0116Term : pCheckTerm L0116W L0116Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0116TermPos : ∀ x ∈ L0116Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0116Ctx) L0116W_le L0116W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0116Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0116Shape pshapes_len)
    L0116Shape hpos hfoldPS L0116Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0116Bank {x : Fin 6 → ℝ} (hx : x ∈ L0116Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0116TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0117 -/

def L0117Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0117Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0117Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0117Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0117Cert : NLICert6 := mkRad2Cert L0117Lo L0117Hi L0117Cq L0117Wq

def L0117W : Fin 6 → PInt := rad2W L0117Cert

theorem L0117W_le : ∀ i, (L0117Cert.wq i).toQ ≤ (L0117W i).toQ := rad2W_le _

theorem L0117W_nonneg : ∀ i, 0 ≤ (L0117Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0117Wq i).toQ := by fin_cases i <;> norm_num [L0117Wq, QR.toQ]
  exact h

theorem L0117Shape : L0117Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0117Hlo : ∀ i, ((L0117Lo i).toQ : ℝ) ≤ ((L0117Cq i).toQ : ℝ) := by
  intro i
  have h : (L0117Lo i).toQ ≤ (L0117Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0117Hhi : ∀ i, ((L0117Cq i).toQ : ℝ) ≤ ((L0117Hi i).toQ : ℝ) := by
  intro i
  have h : (L0117Cq i).toQ ≤ (L0117Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0117Hwlo : ∀ i, ((L0117Cq i).toQ : ℝ) - ((L0117Lo i).toQ : ℝ) ≤ ((L0117Wq i).toQ : ℝ) := by
  intro i
  have h : (L0117Cq i).toQ - (L0117Lo i).toQ ≤ (L0117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0117Hwhi : ∀ i, ((L0117Hi i).toQ : ℝ) - ((L0117Cq i).toQ : ℝ) ≤ ((L0117Wq i).toQ : ℝ) := by
  intro i
  have h : (L0117Hi i).toQ - (L0117Cq i).toQ ≤ (L0117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0117Ctx : NLCtx L0117Cert :=
  mkCtx L0117Cert L0117Hlo L0117Hhi L0117Hwlo L0117Hwhi

/-- **The packed terminal accepts `L0117`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0117Term : pCheckTerm L0117W L0117Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0117TermPos : ∀ x ∈ L0117Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0117Ctx) L0117W_le L0117W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0117Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0117Shape pshapes_len)
    L0117Shape hpos hfoldPS L0117Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0117Bank {x : Fin 6 → ℝ} (hx : x ∈ L0117Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0117TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0118 -/

def L0118Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0118Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0118Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0118Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0118Cert : NLICert6 := mkRad2Cert L0118Lo L0118Hi L0118Cq L0118Wq

def L0118W : Fin 6 → PInt := rad2W L0118Cert

theorem L0118W_le : ∀ i, (L0118Cert.wq i).toQ ≤ (L0118W i).toQ := rad2W_le _

theorem L0118W_nonneg : ∀ i, 0 ≤ (L0118Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0118Wq i).toQ := by fin_cases i <;> norm_num [L0118Wq, QR.toQ]
  exact h

theorem L0118Shape : L0118Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0118Hlo : ∀ i, ((L0118Lo i).toQ : ℝ) ≤ ((L0118Cq i).toQ : ℝ) := by
  intro i
  have h : (L0118Lo i).toQ ≤ (L0118Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0118Hhi : ∀ i, ((L0118Cq i).toQ : ℝ) ≤ ((L0118Hi i).toQ : ℝ) := by
  intro i
  have h : (L0118Cq i).toQ ≤ (L0118Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0118Hwlo : ∀ i, ((L0118Cq i).toQ : ℝ) - ((L0118Lo i).toQ : ℝ) ≤ ((L0118Wq i).toQ : ℝ) := by
  intro i
  have h : (L0118Cq i).toQ - (L0118Lo i).toQ ≤ (L0118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0118Hwhi : ∀ i, ((L0118Hi i).toQ : ℝ) - ((L0118Cq i).toQ : ℝ) ≤ ((L0118Wq i).toQ : ℝ) := by
  intro i
  have h : (L0118Hi i).toQ - (L0118Cq i).toQ ≤ (L0118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0118Ctx : NLCtx L0118Cert :=
  mkCtx L0118Cert L0118Hlo L0118Hhi L0118Hwlo L0118Hwhi

/-- **The packed terminal accepts `L0118`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0118Term : pCheckTerm L0118W L0118Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0118TermPos : ∀ x ∈ L0118Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0118Ctx) L0118W_le L0118W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0118Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0118Shape pshapes_len)
    L0118Shape hpos hfoldPS L0118Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0118Bank {x : Fin 6 → ℝ} (hx : x ∈ L0118Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0118TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0119 -/

def L0119Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0119Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0119Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0119Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0119Cert : NLICert6 := mkRad2Cert L0119Lo L0119Hi L0119Cq L0119Wq

def L0119W : Fin 6 → PInt := rad2W L0119Cert

theorem L0119W_le : ∀ i, (L0119Cert.wq i).toQ ≤ (L0119W i).toQ := rad2W_le _

theorem L0119W_nonneg : ∀ i, 0 ≤ (L0119Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0119Wq i).toQ := by fin_cases i <;> norm_num [L0119Wq, QR.toQ]
  exact h

theorem L0119Shape : L0119Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0119Hlo : ∀ i, ((L0119Lo i).toQ : ℝ) ≤ ((L0119Cq i).toQ : ℝ) := by
  intro i
  have h : (L0119Lo i).toQ ≤ (L0119Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0119Hhi : ∀ i, ((L0119Cq i).toQ : ℝ) ≤ ((L0119Hi i).toQ : ℝ) := by
  intro i
  have h : (L0119Cq i).toQ ≤ (L0119Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0119Hwlo : ∀ i, ((L0119Cq i).toQ : ℝ) - ((L0119Lo i).toQ : ℝ) ≤ ((L0119Wq i).toQ : ℝ) := by
  intro i
  have h : (L0119Cq i).toQ - (L0119Lo i).toQ ≤ (L0119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0119Hwhi : ∀ i, ((L0119Hi i).toQ : ℝ) - ((L0119Cq i).toQ : ℝ) ≤ ((L0119Wq i).toQ : ℝ) := by
  intro i
  have h : (L0119Hi i).toQ - (L0119Cq i).toQ ≤ (L0119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0119Ctx : NLCtx L0119Cert :=
  mkCtx L0119Cert L0119Hlo L0119Hhi L0119Hwlo L0119Hwhi

/-- **The packed terminal accepts `L0119`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0119Term : pCheckTerm L0119W L0119Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0119TermPos : ∀ x ∈ L0119Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0119Ctx) L0119W_le L0119W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0119Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0119Shape pshapes_len)
    L0119Shape hpos hfoldPS L0119Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0119Bank {x : Fin 6 → ℝ} (hx : x ∈ L0119Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0119TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0120 -/

def L0120Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0120Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0120Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0120Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0120Cert : NLICert6 := mkRad2Cert L0120Lo L0120Hi L0120Cq L0120Wq

def L0120W : Fin 6 → PInt := rad2W L0120Cert

theorem L0120W_le : ∀ i, (L0120Cert.wq i).toQ ≤ (L0120W i).toQ := rad2W_le _

theorem L0120W_nonneg : ∀ i, 0 ≤ (L0120Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0120Wq i).toQ := by fin_cases i <;> norm_num [L0120Wq, QR.toQ]
  exact h

theorem L0120Shape : L0120Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0120Hlo : ∀ i, ((L0120Lo i).toQ : ℝ) ≤ ((L0120Cq i).toQ : ℝ) := by
  intro i
  have h : (L0120Lo i).toQ ≤ (L0120Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0120Hhi : ∀ i, ((L0120Cq i).toQ : ℝ) ≤ ((L0120Hi i).toQ : ℝ) := by
  intro i
  have h : (L0120Cq i).toQ ≤ (L0120Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0120Hwlo : ∀ i, ((L0120Cq i).toQ : ℝ) - ((L0120Lo i).toQ : ℝ) ≤ ((L0120Wq i).toQ : ℝ) := by
  intro i
  have h : (L0120Cq i).toQ - (L0120Lo i).toQ ≤ (L0120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0120Hwhi : ∀ i, ((L0120Hi i).toQ : ℝ) - ((L0120Cq i).toQ : ℝ) ≤ ((L0120Wq i).toQ : ℝ) := by
  intro i
  have h : (L0120Hi i).toQ - (L0120Cq i).toQ ≤ (L0120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0120Ctx : NLCtx L0120Cert :=
  mkCtx L0120Cert L0120Hlo L0120Hhi L0120Hwlo L0120Hwhi

/-- **The packed terminal accepts `L0120`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0120Term : pCheckTerm L0120W L0120Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0120TermPos : ∀ x ∈ L0120Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0120Ctx) L0120W_le L0120W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0120Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0120Shape pshapes_len)
    L0120Shape hpos hfoldPS L0120Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0120Bank {x : Fin 6 → ℝ} (hx : x ∈ L0120Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0120TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0121 -/

def L0121Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0121Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0121Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0121Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0121Cert : NLICert6 := mkRad2Cert L0121Lo L0121Hi L0121Cq L0121Wq

def L0121W : Fin 6 → PInt := rad2W L0121Cert

theorem L0121W_le : ∀ i, (L0121Cert.wq i).toQ ≤ (L0121W i).toQ := rad2W_le _

theorem L0121W_nonneg : ∀ i, 0 ≤ (L0121Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0121Wq i).toQ := by fin_cases i <;> norm_num [L0121Wq, QR.toQ]
  exact h

theorem L0121Shape : L0121Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0121Hlo : ∀ i, ((L0121Lo i).toQ : ℝ) ≤ ((L0121Cq i).toQ : ℝ) := by
  intro i
  have h : (L0121Lo i).toQ ≤ (L0121Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0121Hhi : ∀ i, ((L0121Cq i).toQ : ℝ) ≤ ((L0121Hi i).toQ : ℝ) := by
  intro i
  have h : (L0121Cq i).toQ ≤ (L0121Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0121Hwlo : ∀ i, ((L0121Cq i).toQ : ℝ) - ((L0121Lo i).toQ : ℝ) ≤ ((L0121Wq i).toQ : ℝ) := by
  intro i
  have h : (L0121Cq i).toQ - (L0121Lo i).toQ ≤ (L0121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0121Hwhi : ∀ i, ((L0121Hi i).toQ : ℝ) - ((L0121Cq i).toQ : ℝ) ≤ ((L0121Wq i).toQ : ℝ) := by
  intro i
  have h : (L0121Hi i).toQ - (L0121Cq i).toQ ≤ (L0121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0121Ctx : NLCtx L0121Cert :=
  mkCtx L0121Cert L0121Hlo L0121Hhi L0121Hwlo L0121Hwhi

/-- **The packed terminal accepts `L0121`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0121Term : pCheckTerm L0121W L0121Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0121TermPos : ∀ x ∈ L0121Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0121Ctx) L0121W_le L0121W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0121Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0121Shape pshapes_len)
    L0121Shape hpos hfoldPS L0121Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0121Bank {x : Fin 6 → ℝ} (hx : x ∈ L0121Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0121TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0122 -/

def L0122Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0122Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0122Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(402897 : Int), 199999⟩]
def L0122Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0122Cert : NLICert6 := mkRad2Cert L0122Lo L0122Hi L0122Cq L0122Wq

def L0122W : Fin 6 → PInt := rad2W L0122Cert

theorem L0122W_le : ∀ i, (L0122Cert.wq i).toQ ≤ (L0122W i).toQ := rad2W_le _

theorem L0122W_nonneg : ∀ i, 0 ≤ (L0122Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0122Wq i).toQ := by fin_cases i <;> norm_num [L0122Wq, QR.toQ]
  exact h

theorem L0122Shape : L0122Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0122Hlo : ∀ i, ((L0122Lo i).toQ : ℝ) ≤ ((L0122Cq i).toQ : ℝ) := by
  intro i
  have h : (L0122Lo i).toQ ≤ (L0122Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0122Hhi : ∀ i, ((L0122Cq i).toQ : ℝ) ≤ ((L0122Hi i).toQ : ℝ) := by
  intro i
  have h : (L0122Cq i).toQ ≤ (L0122Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0122Hwlo : ∀ i, ((L0122Cq i).toQ : ℝ) - ((L0122Lo i).toQ : ℝ) ≤ ((L0122Wq i).toQ : ℝ) := by
  intro i
  have h : (L0122Cq i).toQ - (L0122Lo i).toQ ≤ (L0122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0122Hwhi : ∀ i, ((L0122Hi i).toQ : ℝ) - ((L0122Cq i).toQ : ℝ) ≤ ((L0122Wq i).toQ : ℝ) := by
  intro i
  have h : (L0122Hi i).toQ - (L0122Cq i).toQ ≤ (L0122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0122Ctx : NLCtx L0122Cert :=
  mkCtx L0122Cert L0122Hlo L0122Hhi L0122Hwlo L0122Hwhi

/-- **The packed terminal accepts `L0122`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0122Term : pCheckTerm L0122W L0122Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0122TermPos : ∀ x ∈ L0122Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0122Ctx) L0122W_le L0122W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0122Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0122Shape pshapes_len)
    L0122Shape hpos hfoldPS L0122Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0122Bank {x : Fin 6 → ℝ} (hx : x ∈ L0122Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0122TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0123 -/

def L0123Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0123Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0123Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(408691 : Int), 199999⟩]
def L0123Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0123Cert : NLICert6 := mkRad2Cert L0123Lo L0123Hi L0123Cq L0123Wq

def L0123W : Fin 6 → PInt := rad2W L0123Cert

theorem L0123W_le : ∀ i, (L0123Cert.wq i).toQ ≤ (L0123W i).toQ := rad2W_le _

theorem L0123W_nonneg : ∀ i, 0 ≤ (L0123Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0123Wq i).toQ := by fin_cases i <;> norm_num [L0123Wq, QR.toQ]
  exact h

theorem L0123Shape : L0123Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0123Hlo : ∀ i, ((L0123Lo i).toQ : ℝ) ≤ ((L0123Cq i).toQ : ℝ) := by
  intro i
  have h : (L0123Lo i).toQ ≤ (L0123Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0123Hhi : ∀ i, ((L0123Cq i).toQ : ℝ) ≤ ((L0123Hi i).toQ : ℝ) := by
  intro i
  have h : (L0123Cq i).toQ ≤ (L0123Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0123Hwlo : ∀ i, ((L0123Cq i).toQ : ℝ) - ((L0123Lo i).toQ : ℝ) ≤ ((L0123Wq i).toQ : ℝ) := by
  intro i
  have h : (L0123Cq i).toQ - (L0123Lo i).toQ ≤ (L0123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0123Hwhi : ∀ i, ((L0123Hi i).toQ : ℝ) - ((L0123Cq i).toQ : ℝ) ≤ ((L0123Wq i).toQ : ℝ) := by
  intro i
  have h : (L0123Hi i).toQ - (L0123Cq i).toQ ≤ (L0123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0123Ctx : NLCtx L0123Cert :=
  mkCtx L0123Cert L0123Hlo L0123Hhi L0123Hwlo L0123Hwhi

/-- **The packed terminal accepts `L0123`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0123Term : pCheckTerm L0123W L0123Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0123TermPos : ∀ x ∈ L0123Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0123Ctx) L0123W_le L0123W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0123Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0123Shape pshapes_len)
    L0123Shape hpos hfoldPS L0123Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0123Bank {x : Fin 6 → ℝ} (hx : x ∈ L0123Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0123TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0124 -/

def L0124Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0124Hi : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0124Cq : Fin 6 → QR := ![⟨(16141 : Int), 6399⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0124Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0124Cert : NLICert6 := mkRad2Cert L0124Lo L0124Hi L0124Cq L0124Wq

def L0124W : Fin 6 → PInt := rad2W L0124Cert

theorem L0124W_le : ∀ i, (L0124Cert.wq i).toQ ≤ (L0124W i).toQ := rad2W_le _

theorem L0124W_nonneg : ∀ i, 0 ≤ (L0124Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0124Wq i).toQ := by fin_cases i <;> norm_num [L0124Wq, QR.toQ]
  exact h

theorem L0124Shape : L0124Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0124Hlo : ∀ i, ((L0124Lo i).toQ : ℝ) ≤ ((L0124Cq i).toQ : ℝ) := by
  intro i
  have h : (L0124Lo i).toQ ≤ (L0124Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0124Hhi : ∀ i, ((L0124Cq i).toQ : ℝ) ≤ ((L0124Hi i).toQ : ℝ) := by
  intro i
  have h : (L0124Cq i).toQ ≤ (L0124Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0124Hwlo : ∀ i, ((L0124Cq i).toQ : ℝ) - ((L0124Lo i).toQ : ℝ) ≤ ((L0124Wq i).toQ : ℝ) := by
  intro i
  have h : (L0124Cq i).toQ - (L0124Lo i).toQ ≤ (L0124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0124Hwhi : ∀ i, ((L0124Hi i).toQ : ℝ) - ((L0124Cq i).toQ : ℝ) ≤ ((L0124Wq i).toQ : ℝ) := by
  intro i
  have h : (L0124Hi i).toQ - (L0124Cq i).toQ ≤ (L0124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0124Ctx : NLCtx L0124Cert :=
  mkCtx L0124Cert L0124Hlo L0124Hhi L0124Hwlo L0124Hwhi

/-- **The packed terminal accepts `L0124`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0124Term : pCheckTerm L0124W L0124Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0124TermPos : ∀ x ∈ L0124Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0124Ctx) L0124W_le L0124W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0124Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0124Shape pshapes_len)
    L0124Shape hpos hfoldPS L0124Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0124Bank {x : Fin 6 → ℝ} (hx : x ∈ L0124Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0124TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0125 -/

def L0125Lo : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0125Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0125Cq : Fin 6 → QR := ![⟨(407271 : Int), 159999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0125Wq : Fin 6 → QR := ![⟨(1873 : Int), 159999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0125Cert : NLICert6 := mkRad2Cert L0125Lo L0125Hi L0125Cq L0125Wq

def L0125W : Fin 6 → PInt := rad2W L0125Cert

theorem L0125W_le : ∀ i, (L0125Cert.wq i).toQ ≤ (L0125W i).toQ := rad2W_le _

theorem L0125W_nonneg : ∀ i, 0 ≤ (L0125Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0125Wq i).toQ := by fin_cases i <;> norm_num [L0125Wq, QR.toQ]
  exact h

theorem L0125Shape : L0125Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0125Hlo : ∀ i, ((L0125Lo i).toQ : ℝ) ≤ ((L0125Cq i).toQ : ℝ) := by
  intro i
  have h : (L0125Lo i).toQ ≤ (L0125Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0125Hhi : ∀ i, ((L0125Cq i).toQ : ℝ) ≤ ((L0125Hi i).toQ : ℝ) := by
  intro i
  have h : (L0125Cq i).toQ ≤ (L0125Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0125Hwlo : ∀ i, ((L0125Cq i).toQ : ℝ) - ((L0125Lo i).toQ : ℝ) ≤ ((L0125Wq i).toQ : ℝ) := by
  intro i
  have h : (L0125Cq i).toQ - (L0125Lo i).toQ ≤ (L0125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0125Hwhi : ∀ i, ((L0125Hi i).toQ : ℝ) - ((L0125Cq i).toQ : ℝ) ≤ ((L0125Wq i).toQ : ℝ) := by
  intro i
  have h : (L0125Hi i).toQ - (L0125Cq i).toQ ≤ (L0125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0125Ctx : NLCtx L0125Cert :=
  mkCtx L0125Cert L0125Hlo L0125Hhi L0125Hwlo L0125Hwhi

/-- **The packed terminal accepts `L0125`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0125Term : pCheckTerm L0125W L0125Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0125TermPos : ∀ x ∈ L0125Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0125Ctx) L0125W_le L0125W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0125Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0125Shape pshapes_len)
    L0125Shape hpos hfoldPS L0125Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0125Bank {x : Fin 6 → ℝ} (hx : x ∈ L0125Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0125TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0126 -/

def L0126Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(2 : Int), 0⟩]
def L0126Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L0126Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(402897 : Int), 199999⟩]
def L0126Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0126Cert : NLICert6 := mkRad2Cert L0126Lo L0126Hi L0126Cq L0126Wq

def L0126W : Fin 6 → PInt := rad2W L0126Cert

theorem L0126W_le : ∀ i, (L0126Cert.wq i).toQ ≤ (L0126W i).toQ := rad2W_le _

theorem L0126W_nonneg : ∀ i, 0 ≤ (L0126Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0126Wq i).toQ := by fin_cases i <;> norm_num [L0126Wq, QR.toQ]
  exact h

theorem L0126Shape : L0126Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0126Hlo : ∀ i, ((L0126Lo i).toQ : ℝ) ≤ ((L0126Cq i).toQ : ℝ) := by
  intro i
  have h : (L0126Lo i).toQ ≤ (L0126Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0126Hhi : ∀ i, ((L0126Cq i).toQ : ℝ) ≤ ((L0126Hi i).toQ : ℝ) := by
  intro i
  have h : (L0126Cq i).toQ ≤ (L0126Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0126Hwlo : ∀ i, ((L0126Cq i).toQ : ℝ) - ((L0126Lo i).toQ : ℝ) ≤ ((L0126Wq i).toQ : ℝ) := by
  intro i
  have h : (L0126Cq i).toQ - (L0126Lo i).toQ ≤ (L0126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0126Hwhi : ∀ i, ((L0126Hi i).toQ : ℝ) - ((L0126Cq i).toQ : ℝ) ≤ ((L0126Wq i).toQ : ℝ) := by
  intro i
  have h : (L0126Hi i).toQ - (L0126Cq i).toQ ≤ (L0126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0126Ctx : NLCtx L0126Cert :=
  mkCtx L0126Cert L0126Hlo L0126Hhi L0126Hwlo L0126Hwhi

/-- **The packed terminal accepts `L0126`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0126Term : pCheckTerm L0126W L0126Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0126TermPos : ∀ x ∈ L0126Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0126Ctx) L0126W_le L0126W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0126Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0126Shape pshapes_len)
    L0126Shape hpos hfoldPS L0126Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0126Bank {x : Fin 6 → ℝ} (hx : x ∈ L0126Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0126TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0127 -/

def L0127Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(202897 : Int), 99999⟩]
def L0127Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0127Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(408691 : Int), 199999⟩]
def L0127Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0127Cert : NLICert6 := mkRad2Cert L0127Lo L0127Hi L0127Cq L0127Wq

def L0127W : Fin 6 → PInt := rad2W L0127Cert

theorem L0127W_le : ∀ i, (L0127Cert.wq i).toQ ≤ (L0127W i).toQ := rad2W_le _

theorem L0127W_nonneg : ∀ i, 0 ≤ (L0127Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0127Wq i).toQ := by fin_cases i <;> norm_num [L0127Wq, QR.toQ]
  exact h

theorem L0127Shape : L0127Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0127Hlo : ∀ i, ((L0127Lo i).toQ : ℝ) ≤ ((L0127Cq i).toQ : ℝ) := by
  intro i
  have h : (L0127Lo i).toQ ≤ (L0127Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0127Hhi : ∀ i, ((L0127Cq i).toQ : ℝ) ≤ ((L0127Hi i).toQ : ℝ) := by
  intro i
  have h : (L0127Cq i).toQ ≤ (L0127Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0127Hwlo : ∀ i, ((L0127Cq i).toQ : ℝ) - ((L0127Lo i).toQ : ℝ) ≤ ((L0127Wq i).toQ : ℝ) := by
  intro i
  have h : (L0127Cq i).toQ - (L0127Lo i).toQ ≤ (L0127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0127Hwhi : ∀ i, ((L0127Hi i).toQ : ℝ) - ((L0127Cq i).toQ : ℝ) ≤ ((L0127Wq i).toQ : ℝ) := by
  intro i
  have h : (L0127Hi i).toQ - (L0127Cq i).toQ ≤ (L0127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0127Ctx : NLCtx L0127Cert :=
  mkCtx L0127Cert L0127Hlo L0127Hhi L0127Hwlo L0127Hwhi

/-- **The packed terminal accepts `L0127`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0127Term : pCheckTerm L0127W L0127Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0127TermPos : ∀ x ∈ L0127Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0127Ctx) L0127W_le L0127W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0127Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0127Shape pshapes_len)
    L0127Shape hpos hfoldPS L0127Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0127Bank {x : Fin 6 → ℝ} (hx : x ∈ L0127Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0127TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
