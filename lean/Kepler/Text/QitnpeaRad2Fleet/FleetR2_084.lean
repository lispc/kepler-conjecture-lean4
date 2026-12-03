/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_084 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1344 -/

def L1344Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1344Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1344Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1344Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1344Cert : NLICert6 := mkRad2Cert L1344Lo L1344Hi L1344Cq L1344Wq

def L1344W : Fin 6 → PInt := rad2W L1344Cert

theorem L1344W_le : ∀ i, (L1344Cert.wq i).toQ ≤ (L1344W i).toQ := rad2W_le _

theorem L1344W_nonneg : ∀ i, 0 ≤ (L1344Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1344Wq i).toQ := by fin_cases i <;> norm_num [L1344Wq, QR.toQ]
  exact h

theorem L1344Shape : L1344Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1344Hlo : ∀ i, ((L1344Lo i).toQ : ℝ) ≤ ((L1344Cq i).toQ : ℝ) := by
  intro i
  have h : (L1344Lo i).toQ ≤ (L1344Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1344Hhi : ∀ i, ((L1344Cq i).toQ : ℝ) ≤ ((L1344Hi i).toQ : ℝ) := by
  intro i
  have h : (L1344Cq i).toQ ≤ (L1344Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1344Hwlo : ∀ i, ((L1344Cq i).toQ : ℝ) - ((L1344Lo i).toQ : ℝ) ≤ ((L1344Wq i).toQ : ℝ) := by
  intro i
  have h : (L1344Cq i).toQ - (L1344Lo i).toQ ≤ (L1344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1344Hwhi : ∀ i, ((L1344Hi i).toQ : ℝ) - ((L1344Cq i).toQ : ℝ) ≤ ((L1344Wq i).toQ : ℝ) := by
  intro i
  have h : (L1344Hi i).toQ - (L1344Cq i).toQ ≤ (L1344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1344Ctx : NLCtx L1344Cert :=
  mkCtx L1344Cert L1344Hlo L1344Hhi L1344Hwlo L1344Hwhi

/-- **The packed terminal accepts `L1344`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1344Term : pCheckTerm L1344W L1344Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1344TermPos : ∀ x ∈ L1344Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1344Ctx) L1344W_le L1344W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1344Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1344Shape pshapes_len)
    L1344Shape hpos hfoldPS L1344Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1344Bank {x : Fin 6 → ℝ} (hx : x ∈ L1344Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1344TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1345 -/

def L1345Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1345Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1345Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1345Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1345Cert : NLICert6 := mkRad2Cert L1345Lo L1345Hi L1345Cq L1345Wq

def L1345W : Fin 6 → PInt := rad2W L1345Cert

theorem L1345W_le : ∀ i, (L1345Cert.wq i).toQ ≤ (L1345W i).toQ := rad2W_le _

theorem L1345W_nonneg : ∀ i, 0 ≤ (L1345Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1345Wq i).toQ := by fin_cases i <;> norm_num [L1345Wq, QR.toQ]
  exact h

theorem L1345Shape : L1345Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1345Hlo : ∀ i, ((L1345Lo i).toQ : ℝ) ≤ ((L1345Cq i).toQ : ℝ) := by
  intro i
  have h : (L1345Lo i).toQ ≤ (L1345Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1345Hhi : ∀ i, ((L1345Cq i).toQ : ℝ) ≤ ((L1345Hi i).toQ : ℝ) := by
  intro i
  have h : (L1345Cq i).toQ ≤ (L1345Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1345Hwlo : ∀ i, ((L1345Cq i).toQ : ℝ) - ((L1345Lo i).toQ : ℝ) ≤ ((L1345Wq i).toQ : ℝ) := by
  intro i
  have h : (L1345Cq i).toQ - (L1345Lo i).toQ ≤ (L1345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1345Hwhi : ∀ i, ((L1345Hi i).toQ : ℝ) - ((L1345Cq i).toQ : ℝ) ≤ ((L1345Wq i).toQ : ℝ) := by
  intro i
  have h : (L1345Hi i).toQ - (L1345Cq i).toQ ≤ (L1345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1345Ctx : NLCtx L1345Cert :=
  mkCtx L1345Cert L1345Hlo L1345Hhi L1345Hwlo L1345Hwhi

/-- **The packed terminal accepts `L1345`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1345Term : pCheckTerm L1345W L1345Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1345TermPos : ∀ x ∈ L1345Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1345Ctx) L1345W_le L1345W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1345Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1345Shape pshapes_len)
    L1345Shape hpos hfoldPS L1345Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1345Bank {x : Fin 6 → ℝ} (hx : x ∈ L1345Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1345TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1346 -/

def L1346Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1346Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1346Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1346Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1346Cert : NLICert6 := mkRad2Cert L1346Lo L1346Hi L1346Cq L1346Wq

def L1346W : Fin 6 → PInt := rad2W L1346Cert

theorem L1346W_le : ∀ i, (L1346Cert.wq i).toQ ≤ (L1346W i).toQ := rad2W_le _

theorem L1346W_nonneg : ∀ i, 0 ≤ (L1346Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1346Wq i).toQ := by fin_cases i <;> norm_num [L1346Wq, QR.toQ]
  exact h

theorem L1346Shape : L1346Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1346Hlo : ∀ i, ((L1346Lo i).toQ : ℝ) ≤ ((L1346Cq i).toQ : ℝ) := by
  intro i
  have h : (L1346Lo i).toQ ≤ (L1346Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1346Hhi : ∀ i, ((L1346Cq i).toQ : ℝ) ≤ ((L1346Hi i).toQ : ℝ) := by
  intro i
  have h : (L1346Cq i).toQ ≤ (L1346Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1346Hwlo : ∀ i, ((L1346Cq i).toQ : ℝ) - ((L1346Lo i).toQ : ℝ) ≤ ((L1346Wq i).toQ : ℝ) := by
  intro i
  have h : (L1346Cq i).toQ - (L1346Lo i).toQ ≤ (L1346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1346Hwhi : ∀ i, ((L1346Hi i).toQ : ℝ) - ((L1346Cq i).toQ : ℝ) ≤ ((L1346Wq i).toQ : ℝ) := by
  intro i
  have h : (L1346Hi i).toQ - (L1346Cq i).toQ ≤ (L1346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1346Ctx : NLCtx L1346Cert :=
  mkCtx L1346Cert L1346Hlo L1346Hhi L1346Hwlo L1346Hwhi

/-- **The packed terminal accepts `L1346`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1346Term : pCheckTerm L1346W L1346Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1346TermPos : ∀ x ∈ L1346Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1346Ctx) L1346W_le L1346W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1346Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1346Shape pshapes_len)
    L1346Shape hpos hfoldPS L1346Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1346Bank {x : Fin 6 → ℝ} (hx : x ∈ L1346Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1346TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1347 -/

def L1347Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1347Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1347Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1347Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1347Cert : NLICert6 := mkRad2Cert L1347Lo L1347Hi L1347Cq L1347Wq

def L1347W : Fin 6 → PInt := rad2W L1347Cert

theorem L1347W_le : ∀ i, (L1347Cert.wq i).toQ ≤ (L1347W i).toQ := rad2W_le _

theorem L1347W_nonneg : ∀ i, 0 ≤ (L1347Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1347Wq i).toQ := by fin_cases i <;> norm_num [L1347Wq, QR.toQ]
  exact h

theorem L1347Shape : L1347Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1347Hlo : ∀ i, ((L1347Lo i).toQ : ℝ) ≤ ((L1347Cq i).toQ : ℝ) := by
  intro i
  have h : (L1347Lo i).toQ ≤ (L1347Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1347Hhi : ∀ i, ((L1347Cq i).toQ : ℝ) ≤ ((L1347Hi i).toQ : ℝ) := by
  intro i
  have h : (L1347Cq i).toQ ≤ (L1347Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1347Hwlo : ∀ i, ((L1347Cq i).toQ : ℝ) - ((L1347Lo i).toQ : ℝ) ≤ ((L1347Wq i).toQ : ℝ) := by
  intro i
  have h : (L1347Cq i).toQ - (L1347Lo i).toQ ≤ (L1347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1347Hwhi : ∀ i, ((L1347Hi i).toQ : ℝ) - ((L1347Cq i).toQ : ℝ) ≤ ((L1347Wq i).toQ : ℝ) := by
  intro i
  have h : (L1347Hi i).toQ - (L1347Cq i).toQ ≤ (L1347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1347Ctx : NLCtx L1347Cert :=
  mkCtx L1347Cert L1347Hlo L1347Hhi L1347Hwlo L1347Hwhi

/-- **The packed terminal accepts `L1347`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1347Term : pCheckTerm L1347W L1347Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1347TermPos : ∀ x ∈ L1347Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1347Ctx) L1347W_le L1347W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1347Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1347Shape pshapes_len)
    L1347Shape hpos hfoldPS L1347Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1347Bank {x : Fin 6 → ℝ} (hx : x ∈ L1347Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1347TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1348 -/

def L1348Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L1348Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1348Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(402897 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(426073 : Int), 199999⟩]
def L1348Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L1348Cert : NLICert6 := mkRad2Cert L1348Lo L1348Hi L1348Cq L1348Wq

def L1348W : Fin 6 → PInt := rad2W L1348Cert

theorem L1348W_le : ∀ i, (L1348Cert.wq i).toQ ≤ (L1348W i).toQ := rad2W_le _

theorem L1348W_nonneg : ∀ i, 0 ≤ (L1348Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1348Wq i).toQ := by fin_cases i <;> norm_num [L1348Wq, QR.toQ]
  exact h

theorem L1348Shape : L1348Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1348Hlo : ∀ i, ((L1348Lo i).toQ : ℝ) ≤ ((L1348Cq i).toQ : ℝ) := by
  intro i
  have h : (L1348Lo i).toQ ≤ (L1348Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1348Hhi : ∀ i, ((L1348Cq i).toQ : ℝ) ≤ ((L1348Hi i).toQ : ℝ) := by
  intro i
  have h : (L1348Cq i).toQ ≤ (L1348Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1348Hwlo : ∀ i, ((L1348Cq i).toQ : ℝ) - ((L1348Lo i).toQ : ℝ) ≤ ((L1348Wq i).toQ : ℝ) := by
  intro i
  have h : (L1348Cq i).toQ - (L1348Lo i).toQ ≤ (L1348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1348Hwhi : ∀ i, ((L1348Hi i).toQ : ℝ) - ((L1348Cq i).toQ : ℝ) ≤ ((L1348Wq i).toQ : ℝ) := by
  intro i
  have h : (L1348Hi i).toQ - (L1348Cq i).toQ ≤ (L1348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1348Ctx : NLCtx L1348Cert :=
  mkCtx L1348Cert L1348Hlo L1348Hhi L1348Hwlo L1348Hwhi

/-- **The packed terminal accepts `L1348`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1348Term : pCheckTerm L1348W L1348Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1348TermPos : ∀ x ∈ L1348Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1348Ctx) L1348W_le L1348W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1348Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1348Shape pshapes_len)
    L1348Shape hpos hfoldPS L1348Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1348Bank {x : Fin 6 → ℝ} (hx : x ∈ L1348Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1348TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1349 -/

def L1349Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(52897 : Int), 24999⟩]
def L1349Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1349Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(408691 : Int), 199999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(426073 : Int), 199999⟩]
def L1349Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 199999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L1349Cert : NLICert6 := mkRad2Cert L1349Lo L1349Hi L1349Cq L1349Wq

def L1349W : Fin 6 → PInt := rad2W L1349Cert

theorem L1349W_le : ∀ i, (L1349Cert.wq i).toQ ≤ (L1349W i).toQ := rad2W_le _

theorem L1349W_nonneg : ∀ i, 0 ≤ (L1349Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1349Wq i).toQ := by fin_cases i <;> norm_num [L1349Wq, QR.toQ]
  exact h

theorem L1349Shape : L1349Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1349Hlo : ∀ i, ((L1349Lo i).toQ : ℝ) ≤ ((L1349Cq i).toQ : ℝ) := by
  intro i
  have h : (L1349Lo i).toQ ≤ (L1349Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1349Hhi : ∀ i, ((L1349Cq i).toQ : ℝ) ≤ ((L1349Hi i).toQ : ℝ) := by
  intro i
  have h : (L1349Cq i).toQ ≤ (L1349Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1349Hwlo : ∀ i, ((L1349Cq i).toQ : ℝ) - ((L1349Lo i).toQ : ℝ) ≤ ((L1349Wq i).toQ : ℝ) := by
  intro i
  have h : (L1349Cq i).toQ - (L1349Lo i).toQ ≤ (L1349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1349Hwhi : ∀ i, ((L1349Hi i).toQ : ℝ) - ((L1349Cq i).toQ : ℝ) ≤ ((L1349Wq i).toQ : ℝ) := by
  intro i
  have h : (L1349Hi i).toQ - (L1349Cq i).toQ ≤ (L1349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1349Ctx : NLCtx L1349Cert :=
  mkCtx L1349Cert L1349Hlo L1349Hhi L1349Hwlo L1349Hwhi

/-- **The packed terminal accepts `L1349`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1349Term : pCheckTerm L1349W L1349Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1349TermPos : ∀ x ∈ L1349Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1349Ctx) L1349W_le L1349W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1349Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1349Shape pshapes_len)
    L1349Shape hpos hfoldPS L1349Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1349Bank {x : Fin 6 → ℝ} (hx : x ∈ L1349Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1349TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1350 -/

def L1350Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1350Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1350Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(431867 : Int), 199999⟩]
def L1350Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L1350Cert : NLICert6 := mkRad2Cert L1350Lo L1350Hi L1350Cq L1350Wq

def L1350W : Fin 6 → PInt := rad2W L1350Cert

theorem L1350W_le : ∀ i, (L1350Cert.wq i).toQ ≤ (L1350W i).toQ := rad2W_le _

theorem L1350W_nonneg : ∀ i, 0 ≤ (L1350Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1350Wq i).toQ := by fin_cases i <;> norm_num [L1350Wq, QR.toQ]
  exact h

theorem L1350Shape : L1350Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1350Hlo : ∀ i, ((L1350Lo i).toQ : ℝ) ≤ ((L1350Cq i).toQ : ℝ) := by
  intro i
  have h : (L1350Lo i).toQ ≤ (L1350Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1350Hhi : ∀ i, ((L1350Cq i).toQ : ℝ) ≤ ((L1350Hi i).toQ : ℝ) := by
  intro i
  have h : (L1350Cq i).toQ ≤ (L1350Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1350Hwlo : ∀ i, ((L1350Cq i).toQ : ℝ) - ((L1350Lo i).toQ : ℝ) ≤ ((L1350Wq i).toQ : ℝ) := by
  intro i
  have h : (L1350Cq i).toQ - (L1350Lo i).toQ ≤ (L1350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1350Hwhi : ∀ i, ((L1350Hi i).toQ : ℝ) - ((L1350Cq i).toQ : ℝ) ≤ ((L1350Wq i).toQ : ℝ) := by
  intro i
  have h : (L1350Hi i).toQ - (L1350Cq i).toQ ≤ (L1350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1350Ctx : NLCtx L1350Cert :=
  mkCtx L1350Cert L1350Hlo L1350Hhi L1350Hwlo L1350Hwhi

/-- **The packed terminal accepts `L1350`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1350Term : pCheckTerm L1350W L1350Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1350TermPos : ∀ x ∈ L1350Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1350Ctx) L1350W_le L1350W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1350Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1350Shape pshapes_len)
    L1350Shape hpos hfoldPS L1350Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1350Bank {x : Fin 6 → ℝ} (hx : x ∈ L1350Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1350TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1351 -/

def L1351Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1351Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1351Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1351Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1351Cert : NLICert6 := mkRad2Cert L1351Lo L1351Hi L1351Cq L1351Wq

def L1351W : Fin 6 → PInt := rad2W L1351Cert

theorem L1351W_le : ∀ i, (L1351Cert.wq i).toQ ≤ (L1351W i).toQ := rad2W_le _

theorem L1351W_nonneg : ∀ i, 0 ≤ (L1351Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1351Wq i).toQ := by fin_cases i <;> norm_num [L1351Wq, QR.toQ]
  exact h

theorem L1351Shape : L1351Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1351Hlo : ∀ i, ((L1351Lo i).toQ : ℝ) ≤ ((L1351Cq i).toQ : ℝ) := by
  intro i
  have h : (L1351Lo i).toQ ≤ (L1351Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1351Hhi : ∀ i, ((L1351Cq i).toQ : ℝ) ≤ ((L1351Hi i).toQ : ℝ) := by
  intro i
  have h : (L1351Cq i).toQ ≤ (L1351Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1351Hwlo : ∀ i, ((L1351Cq i).toQ : ℝ) - ((L1351Lo i).toQ : ℝ) ≤ ((L1351Wq i).toQ : ℝ) := by
  intro i
  have h : (L1351Cq i).toQ - (L1351Lo i).toQ ≤ (L1351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1351Hwhi : ∀ i, ((L1351Hi i).toQ : ℝ) - ((L1351Cq i).toQ : ℝ) ≤ ((L1351Wq i).toQ : ℝ) := by
  intro i
  have h : (L1351Hi i).toQ - (L1351Cq i).toQ ≤ (L1351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1351Ctx : NLCtx L1351Cert :=
  mkCtx L1351Cert L1351Hlo L1351Hhi L1351Hwlo L1351Hwhi

/-- **The packed terminal accepts `L1351`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1351Term : pCheckTerm L1351W L1351Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1351TermPos : ∀ x ∈ L1351Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1351Ctx) L1351W_le L1351W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1351Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1351Shape pshapes_len)
    L1351Shape hpos hfoldPS L1351Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1351Bank {x : Fin 6 → ℝ} (hx : x ∈ L1351Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1351TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1352 -/

def L1352Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1352Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1352Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1352Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1352Cert : NLICert6 := mkRad2Cert L1352Lo L1352Hi L1352Cq L1352Wq

def L1352W : Fin 6 → PInt := rad2W L1352Cert

theorem L1352W_le : ∀ i, (L1352Cert.wq i).toQ ≤ (L1352W i).toQ := rad2W_le _

theorem L1352W_nonneg : ∀ i, 0 ≤ (L1352Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1352Wq i).toQ := by fin_cases i <;> norm_num [L1352Wq, QR.toQ]
  exact h

theorem L1352Shape : L1352Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1352Hlo : ∀ i, ((L1352Lo i).toQ : ℝ) ≤ ((L1352Cq i).toQ : ℝ) := by
  intro i
  have h : (L1352Lo i).toQ ≤ (L1352Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1352Hhi : ∀ i, ((L1352Cq i).toQ : ℝ) ≤ ((L1352Hi i).toQ : ℝ) := by
  intro i
  have h : (L1352Cq i).toQ ≤ (L1352Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1352Hwlo : ∀ i, ((L1352Cq i).toQ : ℝ) - ((L1352Lo i).toQ : ℝ) ≤ ((L1352Wq i).toQ : ℝ) := by
  intro i
  have h : (L1352Cq i).toQ - (L1352Lo i).toQ ≤ (L1352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1352Hwhi : ∀ i, ((L1352Hi i).toQ : ℝ) - ((L1352Cq i).toQ : ℝ) ≤ ((L1352Wq i).toQ : ℝ) := by
  intro i
  have h : (L1352Hi i).toQ - (L1352Cq i).toQ ≤ (L1352Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1352Ctx : NLCtx L1352Cert :=
  mkCtx L1352Cert L1352Hlo L1352Hhi L1352Hwlo L1352Hwhi

/-- **The packed terminal accepts `L1352`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1352Term : pCheckTerm L1352W L1352Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1352TermPos : ∀ x ∈ L1352Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1352Ctx) L1352W_le L1352W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1352Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1352Shape pshapes_len)
    L1352Shape hpos hfoldPS L1352Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1352Bank {x : Fin 6 → ℝ} (hx : x ∈ L1352Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1352TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1353 -/

def L1353Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1353Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1353Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1353Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1353Cert : NLICert6 := mkRad2Cert L1353Lo L1353Hi L1353Cq L1353Wq

def L1353W : Fin 6 → PInt := rad2W L1353Cert

theorem L1353W_le : ∀ i, (L1353Cert.wq i).toQ ≤ (L1353W i).toQ := rad2W_le _

theorem L1353W_nonneg : ∀ i, 0 ≤ (L1353Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1353Wq i).toQ := by fin_cases i <;> norm_num [L1353Wq, QR.toQ]
  exact h

theorem L1353Shape : L1353Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1353Hlo : ∀ i, ((L1353Lo i).toQ : ℝ) ≤ ((L1353Cq i).toQ : ℝ) := by
  intro i
  have h : (L1353Lo i).toQ ≤ (L1353Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1353Hhi : ∀ i, ((L1353Cq i).toQ : ℝ) ≤ ((L1353Hi i).toQ : ℝ) := by
  intro i
  have h : (L1353Cq i).toQ ≤ (L1353Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1353Hwlo : ∀ i, ((L1353Cq i).toQ : ℝ) - ((L1353Lo i).toQ : ℝ) ≤ ((L1353Wq i).toQ : ℝ) := by
  intro i
  have h : (L1353Cq i).toQ - (L1353Lo i).toQ ≤ (L1353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1353Hwhi : ∀ i, ((L1353Hi i).toQ : ℝ) - ((L1353Cq i).toQ : ℝ) ≤ ((L1353Wq i).toQ : ℝ) := by
  intro i
  have h : (L1353Hi i).toQ - (L1353Cq i).toQ ≤ (L1353Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1353Ctx : NLCtx L1353Cert :=
  mkCtx L1353Cert L1353Hlo L1353Hhi L1353Hwlo L1353Hwhi

/-- **The packed terminal accepts `L1353`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1353Term : pCheckTerm L1353W L1353Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1353TermPos : ∀ x ∈ L1353Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1353Ctx) L1353W_le L1353W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1353Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1353Shape pshapes_len)
    L1353Shape hpos hfoldPS L1353Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1353Bank {x : Fin 6 → ℝ} (hx : x ∈ L1353Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1353TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1354 -/

def L1354Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1354Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1354Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1354Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1354Cert : NLICert6 := mkRad2Cert L1354Lo L1354Hi L1354Cq L1354Wq

def L1354W : Fin 6 → PInt := rad2W L1354Cert

theorem L1354W_le : ∀ i, (L1354Cert.wq i).toQ ≤ (L1354W i).toQ := rad2W_le _

theorem L1354W_nonneg : ∀ i, 0 ≤ (L1354Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1354Wq i).toQ := by fin_cases i <;> norm_num [L1354Wq, QR.toQ]
  exact h

theorem L1354Shape : L1354Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1354Hlo : ∀ i, ((L1354Lo i).toQ : ℝ) ≤ ((L1354Cq i).toQ : ℝ) := by
  intro i
  have h : (L1354Lo i).toQ ≤ (L1354Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1354Hhi : ∀ i, ((L1354Cq i).toQ : ℝ) ≤ ((L1354Hi i).toQ : ℝ) := by
  intro i
  have h : (L1354Cq i).toQ ≤ (L1354Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1354Hwlo : ∀ i, ((L1354Cq i).toQ : ℝ) - ((L1354Lo i).toQ : ℝ) ≤ ((L1354Wq i).toQ : ℝ) := by
  intro i
  have h : (L1354Cq i).toQ - (L1354Lo i).toQ ≤ (L1354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1354Hwhi : ∀ i, ((L1354Hi i).toQ : ℝ) - ((L1354Cq i).toQ : ℝ) ≤ ((L1354Wq i).toQ : ℝ) := by
  intro i
  have h : (L1354Hi i).toQ - (L1354Cq i).toQ ≤ (L1354Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1354Ctx : NLCtx L1354Cert :=
  mkCtx L1354Cert L1354Hlo L1354Hhi L1354Hwlo L1354Hwhi

/-- **The packed terminal accepts `L1354`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1354Term : pCheckTerm L1354W L1354Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1354TermPos : ∀ x ∈ L1354Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1354Ctx) L1354W_le L1354W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1354Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1354Shape pshapes_len)
    L1354Shape hpos hfoldPS L1354Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1354Bank {x : Fin 6 → ℝ} (hx : x ∈ L1354Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1354TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1355 -/

def L1355Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1355Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(42897 : Int), 19999⟩]
def L1355Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1355Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1355Cert : NLICert6 := mkRad2Cert L1355Lo L1355Hi L1355Cq L1355Wq

def L1355W : Fin 6 → PInt := rad2W L1355Cert

theorem L1355W_le : ∀ i, (L1355Cert.wq i).toQ ≤ (L1355W i).toQ := rad2W_le _

theorem L1355W_nonneg : ∀ i, 0 ≤ (L1355Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1355Wq i).toQ := by fin_cases i <;> norm_num [L1355Wq, QR.toQ]
  exact h

theorem L1355Shape : L1355Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1355Hlo : ∀ i, ((L1355Lo i).toQ : ℝ) ≤ ((L1355Cq i).toQ : ℝ) := by
  intro i
  have h : (L1355Lo i).toQ ≤ (L1355Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1355Hhi : ∀ i, ((L1355Cq i).toQ : ℝ) ≤ ((L1355Hi i).toQ : ℝ) := by
  intro i
  have h : (L1355Cq i).toQ ≤ (L1355Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1355Hwlo : ∀ i, ((L1355Cq i).toQ : ℝ) - ((L1355Lo i).toQ : ℝ) ≤ ((L1355Wq i).toQ : ℝ) := by
  intro i
  have h : (L1355Cq i).toQ - (L1355Lo i).toQ ≤ (L1355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1355Hwhi : ∀ i, ((L1355Hi i).toQ : ℝ) - ((L1355Cq i).toQ : ℝ) ≤ ((L1355Wq i).toQ : ℝ) := by
  intro i
  have h : (L1355Hi i).toQ - (L1355Cq i).toQ ≤ (L1355Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1355Ctx : NLCtx L1355Cert :=
  mkCtx L1355Cert L1355Hlo L1355Hhi L1355Hwlo L1355Hwhi

/-- **The packed terminal accepts `L1355`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1355Term : pCheckTerm L1355W L1355Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1355TermPos : ∀ x ∈ L1355Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1355Ctx) L1355W_le L1355W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1355Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1355Shape pshapes_len)
    L1355Shape hpos hfoldPS L1355Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1355Bank {x : Fin 6 → ℝ} (hx : x ∈ L1355Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1355TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1356 -/

def L1356Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1356Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1356Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1356Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1356Cert : NLICert6 := mkRad2Cert L1356Lo L1356Hi L1356Cq L1356Wq

def L1356W : Fin 6 → PInt := rad2W L1356Cert

theorem L1356W_le : ∀ i, (L1356Cert.wq i).toQ ≤ (L1356W i).toQ := rad2W_le _

theorem L1356W_nonneg : ∀ i, 0 ≤ (L1356Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1356Wq i).toQ := by fin_cases i <;> norm_num [L1356Wq, QR.toQ]
  exact h

theorem L1356Shape : L1356Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1356Hlo : ∀ i, ((L1356Lo i).toQ : ℝ) ≤ ((L1356Cq i).toQ : ℝ) := by
  intro i
  have h : (L1356Lo i).toQ ≤ (L1356Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1356Hhi : ∀ i, ((L1356Cq i).toQ : ℝ) ≤ ((L1356Hi i).toQ : ℝ) := by
  intro i
  have h : (L1356Cq i).toQ ≤ (L1356Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1356Hwlo : ∀ i, ((L1356Cq i).toQ : ℝ) - ((L1356Lo i).toQ : ℝ) ≤ ((L1356Wq i).toQ : ℝ) := by
  intro i
  have h : (L1356Cq i).toQ - (L1356Lo i).toQ ≤ (L1356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1356Hwhi : ∀ i, ((L1356Hi i).toQ : ℝ) - ((L1356Cq i).toQ : ℝ) ≤ ((L1356Wq i).toQ : ℝ) := by
  intro i
  have h : (L1356Hi i).toQ - (L1356Cq i).toQ ≤ (L1356Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1356Ctx : NLCtx L1356Cert :=
  mkCtx L1356Cert L1356Hlo L1356Hhi L1356Hwlo L1356Hwhi

/-- **The packed terminal accepts `L1356`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1356Term : pCheckTerm L1356W L1356Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1356TermPos : ∀ x ∈ L1356Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1356Ctx) L1356W_le L1356W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1356Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1356Shape pshapes_len)
    L1356Shape hpos hfoldPS L1356Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1356Bank {x : Fin 6 → ℝ} (hx : x ∈ L1356Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1356TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1357 -/

def L1357Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1357Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1357Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1357Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1357Cert : NLICert6 := mkRad2Cert L1357Lo L1357Hi L1357Cq L1357Wq

def L1357W : Fin 6 → PInt := rad2W L1357Cert

theorem L1357W_le : ∀ i, (L1357Cert.wq i).toQ ≤ (L1357W i).toQ := rad2W_le _

theorem L1357W_nonneg : ∀ i, 0 ≤ (L1357Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1357Wq i).toQ := by fin_cases i <;> norm_num [L1357Wq, QR.toQ]
  exact h

theorem L1357Shape : L1357Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1357Hlo : ∀ i, ((L1357Lo i).toQ : ℝ) ≤ ((L1357Cq i).toQ : ℝ) := by
  intro i
  have h : (L1357Lo i).toQ ≤ (L1357Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1357Hhi : ∀ i, ((L1357Cq i).toQ : ℝ) ≤ ((L1357Hi i).toQ : ℝ) := by
  intro i
  have h : (L1357Cq i).toQ ≤ (L1357Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1357Hwlo : ∀ i, ((L1357Cq i).toQ : ℝ) - ((L1357Lo i).toQ : ℝ) ≤ ((L1357Wq i).toQ : ℝ) := by
  intro i
  have h : (L1357Cq i).toQ - (L1357Lo i).toQ ≤ (L1357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1357Hwhi : ∀ i, ((L1357Hi i).toQ : ℝ) - ((L1357Cq i).toQ : ℝ) ≤ ((L1357Wq i).toQ : ℝ) := by
  intro i
  have h : (L1357Hi i).toQ - (L1357Cq i).toQ ≤ (L1357Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1357Ctx : NLCtx L1357Cert :=
  mkCtx L1357Cert L1357Hlo L1357Hhi L1357Hwlo L1357Hwhi

/-- **The packed terminal accepts `L1357`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1357Term : pCheckTerm L1357W L1357Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1357TermPos : ∀ x ∈ L1357Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1357Ctx) L1357W_le L1357W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1357Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1357Shape pshapes_len)
    L1357Shape hpos hfoldPS L1357Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1357Bank {x : Fin 6 → ℝ} (hx : x ∈ L1357Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1357TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1358 -/

def L1358Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1358Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1358Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1358Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1358Cert : NLICert6 := mkRad2Cert L1358Lo L1358Hi L1358Cq L1358Wq

def L1358W : Fin 6 → PInt := rad2W L1358Cert

theorem L1358W_le : ∀ i, (L1358Cert.wq i).toQ ≤ (L1358W i).toQ := rad2W_le _

theorem L1358W_nonneg : ∀ i, 0 ≤ (L1358Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1358Wq i).toQ := by fin_cases i <;> norm_num [L1358Wq, QR.toQ]
  exact h

theorem L1358Shape : L1358Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1358Hlo : ∀ i, ((L1358Lo i).toQ : ℝ) ≤ ((L1358Cq i).toQ : ℝ) := by
  intro i
  have h : (L1358Lo i).toQ ≤ (L1358Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1358Hhi : ∀ i, ((L1358Cq i).toQ : ℝ) ≤ ((L1358Hi i).toQ : ℝ) := by
  intro i
  have h : (L1358Cq i).toQ ≤ (L1358Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1358Hwlo : ∀ i, ((L1358Cq i).toQ : ℝ) - ((L1358Lo i).toQ : ℝ) ≤ ((L1358Wq i).toQ : ℝ) := by
  intro i
  have h : (L1358Cq i).toQ - (L1358Lo i).toQ ≤ (L1358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1358Hwhi : ∀ i, ((L1358Hi i).toQ : ℝ) - ((L1358Cq i).toQ : ℝ) ≤ ((L1358Wq i).toQ : ℝ) := by
  intro i
  have h : (L1358Hi i).toQ - (L1358Cq i).toQ ≤ (L1358Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1358Ctx : NLCtx L1358Cert :=
  mkCtx L1358Cert L1358Hlo L1358Hhi L1358Hwlo L1358Hwhi

/-- **The packed terminal accepts `L1358`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1358Term : pCheckTerm L1358W L1358Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1358TermPos : ∀ x ∈ L1358Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1358Ctx) L1358W_le L1358W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1358Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1358Shape pshapes_len)
    L1358Shape hpos hfoldPS L1358Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1358Bank {x : Fin 6 → ℝ} (hx : x ∈ L1358Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1358TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1359 -/

def L1359Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1359Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1359Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1359Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1359Cert : NLICert6 := mkRad2Cert L1359Lo L1359Hi L1359Cq L1359Wq

def L1359W : Fin 6 → PInt := rad2W L1359Cert

theorem L1359W_le : ∀ i, (L1359Cert.wq i).toQ ≤ (L1359W i).toQ := rad2W_le _

theorem L1359W_nonneg : ∀ i, 0 ≤ (L1359Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1359Wq i).toQ := by fin_cases i <;> norm_num [L1359Wq, QR.toQ]
  exact h

theorem L1359Shape : L1359Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1359Hlo : ∀ i, ((L1359Lo i).toQ : ℝ) ≤ ((L1359Cq i).toQ : ℝ) := by
  intro i
  have h : (L1359Lo i).toQ ≤ (L1359Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1359Hhi : ∀ i, ((L1359Cq i).toQ : ℝ) ≤ ((L1359Hi i).toQ : ℝ) := by
  intro i
  have h : (L1359Cq i).toQ ≤ (L1359Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1359Hwlo : ∀ i, ((L1359Cq i).toQ : ℝ) - ((L1359Lo i).toQ : ℝ) ≤ ((L1359Wq i).toQ : ℝ) := by
  intro i
  have h : (L1359Cq i).toQ - (L1359Lo i).toQ ≤ (L1359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1359Hwhi : ∀ i, ((L1359Hi i).toQ : ℝ) - ((L1359Cq i).toQ : ℝ) ≤ ((L1359Wq i).toQ : ℝ) := by
  intro i
  have h : (L1359Hi i).toQ - (L1359Cq i).toQ ≤ (L1359Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1359Ctx : NLCtx L1359Cert :=
  mkCtx L1359Cert L1359Hlo L1359Hhi L1359Hwlo L1359Hwhi

/-- **The packed terminal accepts `L1359`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1359Term : pCheckTerm L1359W L1359Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1359TermPos : ∀ x ∈ L1359Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1359Ctx) L1359W_le L1359W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1359Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1359Shape pshapes_len)
    L1359Shape hpos hfoldPS L1359Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1359Bank {x : Fin 6 → ℝ} (hx : x ∈ L1359Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1359TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
