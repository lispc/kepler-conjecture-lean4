/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_071 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1136 -/

def L1136Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1136Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1136Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1136Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1136Cert : NLICert6 := mkRad2Cert L1136Lo L1136Hi L1136Cq L1136Wq

def L1136W : Fin 6 → PInt := rad2W L1136Cert

theorem L1136W_le : ∀ i, (L1136Cert.wq i).toQ ≤ (L1136W i).toQ := rad2W_le _

theorem L1136W_nonneg : ∀ i, 0 ≤ (L1136Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1136Wq i).toQ := by fin_cases i <;> norm_num [L1136Wq, QR.toQ]
  exact h

theorem L1136Shape : L1136Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1136Hlo : ∀ i, ((L1136Lo i).toQ : ℝ) ≤ ((L1136Cq i).toQ : ℝ) := by
  intro i
  have h : (L1136Lo i).toQ ≤ (L1136Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1136Hhi : ∀ i, ((L1136Cq i).toQ : ℝ) ≤ ((L1136Hi i).toQ : ℝ) := by
  intro i
  have h : (L1136Cq i).toQ ≤ (L1136Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1136Hwlo : ∀ i, ((L1136Cq i).toQ : ℝ) - ((L1136Lo i).toQ : ℝ) ≤ ((L1136Wq i).toQ : ℝ) := by
  intro i
  have h : (L1136Cq i).toQ - (L1136Lo i).toQ ≤ (L1136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1136Hwhi : ∀ i, ((L1136Hi i).toQ : ℝ) - ((L1136Cq i).toQ : ℝ) ≤ ((L1136Wq i).toQ : ℝ) := by
  intro i
  have h : (L1136Hi i).toQ - (L1136Cq i).toQ ≤ (L1136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1136Ctx : NLCtx L1136Cert :=
  mkCtx L1136Cert L1136Hlo L1136Hhi L1136Hwlo L1136Hwhi

/-- **The packed terminal accepts `L1136`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1136Term : pCheckTerm L1136W L1136Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1136TermPos : ∀ x ∈ L1136Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1136Ctx) L1136W_le L1136W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1136Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1136Shape pshapes_len)
    L1136Shape hpos hfoldPS L1136Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1136Bank {x : Fin 6 → ℝ} (hx : x ∈ L1136Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1136TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1137 -/

def L1137Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1137Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1137Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1137Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1137Cert : NLICert6 := mkRad2Cert L1137Lo L1137Hi L1137Cq L1137Wq

def L1137W : Fin 6 → PInt := rad2W L1137Cert

theorem L1137W_le : ∀ i, (L1137Cert.wq i).toQ ≤ (L1137W i).toQ := rad2W_le _

theorem L1137W_nonneg : ∀ i, 0 ≤ (L1137Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1137Wq i).toQ := by fin_cases i <;> norm_num [L1137Wq, QR.toQ]
  exact h

theorem L1137Shape : L1137Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1137Hlo : ∀ i, ((L1137Lo i).toQ : ℝ) ≤ ((L1137Cq i).toQ : ℝ) := by
  intro i
  have h : (L1137Lo i).toQ ≤ (L1137Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1137Hhi : ∀ i, ((L1137Cq i).toQ : ℝ) ≤ ((L1137Hi i).toQ : ℝ) := by
  intro i
  have h : (L1137Cq i).toQ ≤ (L1137Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1137Hwlo : ∀ i, ((L1137Cq i).toQ : ℝ) - ((L1137Lo i).toQ : ℝ) ≤ ((L1137Wq i).toQ : ℝ) := by
  intro i
  have h : (L1137Cq i).toQ - (L1137Lo i).toQ ≤ (L1137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1137Hwhi : ∀ i, ((L1137Hi i).toQ : ℝ) - ((L1137Cq i).toQ : ℝ) ≤ ((L1137Wq i).toQ : ℝ) := by
  intro i
  have h : (L1137Hi i).toQ - (L1137Cq i).toQ ≤ (L1137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1137Ctx : NLCtx L1137Cert :=
  mkCtx L1137Cert L1137Hlo L1137Hhi L1137Hwlo L1137Hwhi

/-- **The packed terminal accepts `L1137`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1137Term : pCheckTerm L1137W L1137Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1137TermPos : ∀ x ∈ L1137Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1137Ctx) L1137W_le L1137W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1137Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1137Shape pshapes_len)
    L1137Shape hpos hfoldPS L1137Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1137Bank {x : Fin 6 → ℝ} (hx : x ∈ L1137Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1137TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1138 -/

def L1138Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1138Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1138Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1138Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1138Cert : NLICert6 := mkRad2Cert L1138Lo L1138Hi L1138Cq L1138Wq

def L1138W : Fin 6 → PInt := rad2W L1138Cert

theorem L1138W_le : ∀ i, (L1138Cert.wq i).toQ ≤ (L1138W i).toQ := rad2W_le _

theorem L1138W_nonneg : ∀ i, 0 ≤ (L1138Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1138Wq i).toQ := by fin_cases i <;> norm_num [L1138Wq, QR.toQ]
  exact h

theorem L1138Shape : L1138Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1138Hlo : ∀ i, ((L1138Lo i).toQ : ℝ) ≤ ((L1138Cq i).toQ : ℝ) := by
  intro i
  have h : (L1138Lo i).toQ ≤ (L1138Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1138Hhi : ∀ i, ((L1138Cq i).toQ : ℝ) ≤ ((L1138Hi i).toQ : ℝ) := by
  intro i
  have h : (L1138Cq i).toQ ≤ (L1138Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1138Hwlo : ∀ i, ((L1138Cq i).toQ : ℝ) - ((L1138Lo i).toQ : ℝ) ≤ ((L1138Wq i).toQ : ℝ) := by
  intro i
  have h : (L1138Cq i).toQ - (L1138Lo i).toQ ≤ (L1138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1138Hwhi : ∀ i, ((L1138Hi i).toQ : ℝ) - ((L1138Cq i).toQ : ℝ) ≤ ((L1138Wq i).toQ : ℝ) := by
  intro i
  have h : (L1138Hi i).toQ - (L1138Cq i).toQ ≤ (L1138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1138Ctx : NLCtx L1138Cert :=
  mkCtx L1138Cert L1138Hlo L1138Hhi L1138Hwlo L1138Hwhi

/-- **The packed terminal accepts `L1138`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1138Term : pCheckTerm L1138W L1138Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1138TermPos : ∀ x ∈ L1138Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1138Ctx) L1138W_le L1138W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1138Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1138Shape pshapes_len)
    L1138Shape hpos hfoldPS L1138Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1138Bank {x : Fin 6 → ℝ} (hx : x ∈ L1138Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1138TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1139 -/

def L1139Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1139Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1139Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1139Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1139Cert : NLICert6 := mkRad2Cert L1139Lo L1139Hi L1139Cq L1139Wq

def L1139W : Fin 6 → PInt := rad2W L1139Cert

theorem L1139W_le : ∀ i, (L1139Cert.wq i).toQ ≤ (L1139W i).toQ := rad2W_le _

theorem L1139W_nonneg : ∀ i, 0 ≤ (L1139Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1139Wq i).toQ := by fin_cases i <;> norm_num [L1139Wq, QR.toQ]
  exact h

theorem L1139Shape : L1139Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1139Hlo : ∀ i, ((L1139Lo i).toQ : ℝ) ≤ ((L1139Cq i).toQ : ℝ) := by
  intro i
  have h : (L1139Lo i).toQ ≤ (L1139Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1139Hhi : ∀ i, ((L1139Cq i).toQ : ℝ) ≤ ((L1139Hi i).toQ : ℝ) := by
  intro i
  have h : (L1139Cq i).toQ ≤ (L1139Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1139Hwlo : ∀ i, ((L1139Cq i).toQ : ℝ) - ((L1139Lo i).toQ : ℝ) ≤ ((L1139Wq i).toQ : ℝ) := by
  intro i
  have h : (L1139Cq i).toQ - (L1139Lo i).toQ ≤ (L1139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1139Hwhi : ∀ i, ((L1139Hi i).toQ : ℝ) - ((L1139Cq i).toQ : ℝ) ≤ ((L1139Wq i).toQ : ℝ) := by
  intro i
  have h : (L1139Hi i).toQ - (L1139Cq i).toQ ≤ (L1139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1139Ctx : NLCtx L1139Cert :=
  mkCtx L1139Cert L1139Hlo L1139Hhi L1139Hwlo L1139Hwhi

/-- **The packed terminal accepts `L1139`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1139Term : pCheckTerm L1139W L1139Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1139TermPos : ∀ x ∈ L1139Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1139Ctx) L1139W_le L1139W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1139Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1139Shape pshapes_len)
    L1139Shape hpos hfoldPS L1139Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1139Bank {x : Fin 6 → ℝ} (hx : x ∈ L1139Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1139TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1140 -/

def L1140Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1140Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1140Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1140Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1140Cert : NLICert6 := mkRad2Cert L1140Lo L1140Hi L1140Cq L1140Wq

def L1140W : Fin 6 → PInt := rad2W L1140Cert

theorem L1140W_le : ∀ i, (L1140Cert.wq i).toQ ≤ (L1140W i).toQ := rad2W_le _

theorem L1140W_nonneg : ∀ i, 0 ≤ (L1140Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1140Wq i).toQ := by fin_cases i <;> norm_num [L1140Wq, QR.toQ]
  exact h

theorem L1140Shape : L1140Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1140Hlo : ∀ i, ((L1140Lo i).toQ : ℝ) ≤ ((L1140Cq i).toQ : ℝ) := by
  intro i
  have h : (L1140Lo i).toQ ≤ (L1140Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1140Hhi : ∀ i, ((L1140Cq i).toQ : ℝ) ≤ ((L1140Hi i).toQ : ℝ) := by
  intro i
  have h : (L1140Cq i).toQ ≤ (L1140Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1140Hwlo : ∀ i, ((L1140Cq i).toQ : ℝ) - ((L1140Lo i).toQ : ℝ) ≤ ((L1140Wq i).toQ : ℝ) := by
  intro i
  have h : (L1140Cq i).toQ - (L1140Lo i).toQ ≤ (L1140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1140Hwhi : ∀ i, ((L1140Hi i).toQ : ℝ) - ((L1140Cq i).toQ : ℝ) ≤ ((L1140Wq i).toQ : ℝ) := by
  intro i
  have h : (L1140Hi i).toQ - (L1140Cq i).toQ ≤ (L1140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1140Ctx : NLCtx L1140Cert :=
  mkCtx L1140Cert L1140Hlo L1140Hhi L1140Hwlo L1140Hwhi

/-- **The packed terminal accepts `L1140`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1140Term : pCheckTerm L1140W L1140Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1140TermPos : ∀ x ∈ L1140Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1140Ctx) L1140W_le L1140W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1140Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1140Shape pshapes_len)
    L1140Shape hpos hfoldPS L1140Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1140Bank {x : Fin 6 → ℝ} (hx : x ∈ L1140Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1140TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1141 -/

def L1141Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1141Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1141Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1141Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1141Cert : NLICert6 := mkRad2Cert L1141Lo L1141Hi L1141Cq L1141Wq

def L1141W : Fin 6 → PInt := rad2W L1141Cert

theorem L1141W_le : ∀ i, (L1141Cert.wq i).toQ ≤ (L1141W i).toQ := rad2W_le _

theorem L1141W_nonneg : ∀ i, 0 ≤ (L1141Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1141Wq i).toQ := by fin_cases i <;> norm_num [L1141Wq, QR.toQ]
  exact h

theorem L1141Shape : L1141Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1141Hlo : ∀ i, ((L1141Lo i).toQ : ℝ) ≤ ((L1141Cq i).toQ : ℝ) := by
  intro i
  have h : (L1141Lo i).toQ ≤ (L1141Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1141Hhi : ∀ i, ((L1141Cq i).toQ : ℝ) ≤ ((L1141Hi i).toQ : ℝ) := by
  intro i
  have h : (L1141Cq i).toQ ≤ (L1141Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1141Hwlo : ∀ i, ((L1141Cq i).toQ : ℝ) - ((L1141Lo i).toQ : ℝ) ≤ ((L1141Wq i).toQ : ℝ) := by
  intro i
  have h : (L1141Cq i).toQ - (L1141Lo i).toQ ≤ (L1141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1141Hwhi : ∀ i, ((L1141Hi i).toQ : ℝ) - ((L1141Cq i).toQ : ℝ) ≤ ((L1141Wq i).toQ : ℝ) := by
  intro i
  have h : (L1141Hi i).toQ - (L1141Cq i).toQ ≤ (L1141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1141Ctx : NLCtx L1141Cert :=
  mkCtx L1141Cert L1141Hlo L1141Hhi L1141Hwlo L1141Hwhi

/-- **The packed terminal accepts `L1141`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1141Term : pCheckTerm L1141W L1141Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1141TermPos : ∀ x ∈ L1141Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1141Ctx) L1141W_le L1141W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1141Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1141Shape pshapes_len)
    L1141Shape hpos hfoldPS L1141Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1141Bank {x : Fin 6 → ℝ} (hx : x ∈ L1141Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1141TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1142 -/

def L1142Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1142Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1142Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1142Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1142Cert : NLICert6 := mkRad2Cert L1142Lo L1142Hi L1142Cq L1142Wq

def L1142W : Fin 6 → PInt := rad2W L1142Cert

theorem L1142W_le : ∀ i, (L1142Cert.wq i).toQ ≤ (L1142W i).toQ := rad2W_le _

theorem L1142W_nonneg : ∀ i, 0 ≤ (L1142Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1142Wq i).toQ := by fin_cases i <;> norm_num [L1142Wq, QR.toQ]
  exact h

theorem L1142Shape : L1142Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1142Hlo : ∀ i, ((L1142Lo i).toQ : ℝ) ≤ ((L1142Cq i).toQ : ℝ) := by
  intro i
  have h : (L1142Lo i).toQ ≤ (L1142Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1142Hhi : ∀ i, ((L1142Cq i).toQ : ℝ) ≤ ((L1142Hi i).toQ : ℝ) := by
  intro i
  have h : (L1142Cq i).toQ ≤ (L1142Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1142Hwlo : ∀ i, ((L1142Cq i).toQ : ℝ) - ((L1142Lo i).toQ : ℝ) ≤ ((L1142Wq i).toQ : ℝ) := by
  intro i
  have h : (L1142Cq i).toQ - (L1142Lo i).toQ ≤ (L1142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1142Hwhi : ∀ i, ((L1142Hi i).toQ : ℝ) - ((L1142Cq i).toQ : ℝ) ≤ ((L1142Wq i).toQ : ℝ) := by
  intro i
  have h : (L1142Hi i).toQ - (L1142Cq i).toQ ≤ (L1142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1142Ctx : NLCtx L1142Cert :=
  mkCtx L1142Cert L1142Hlo L1142Hhi L1142Hwlo L1142Hwhi

/-- **The packed terminal accepts `L1142`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1142Term : pCheckTerm L1142W L1142Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1142TermPos : ∀ x ∈ L1142Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1142Ctx) L1142W_le L1142W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1142Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1142Shape pshapes_len)
    L1142Shape hpos hfoldPS L1142Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1142Bank {x : Fin 6 → ℝ} (hx : x ∈ L1142Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1142TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1143 -/

def L1143Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1143Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1143Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1143Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1143Cert : NLICert6 := mkRad2Cert L1143Lo L1143Hi L1143Cq L1143Wq

def L1143W : Fin 6 → PInt := rad2W L1143Cert

theorem L1143W_le : ∀ i, (L1143Cert.wq i).toQ ≤ (L1143W i).toQ := rad2W_le _

theorem L1143W_nonneg : ∀ i, 0 ≤ (L1143Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1143Wq i).toQ := by fin_cases i <;> norm_num [L1143Wq, QR.toQ]
  exact h

theorem L1143Shape : L1143Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1143Hlo : ∀ i, ((L1143Lo i).toQ : ℝ) ≤ ((L1143Cq i).toQ : ℝ) := by
  intro i
  have h : (L1143Lo i).toQ ≤ (L1143Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1143Hhi : ∀ i, ((L1143Cq i).toQ : ℝ) ≤ ((L1143Hi i).toQ : ℝ) := by
  intro i
  have h : (L1143Cq i).toQ ≤ (L1143Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1143Hwlo : ∀ i, ((L1143Cq i).toQ : ℝ) - ((L1143Lo i).toQ : ℝ) ≤ ((L1143Wq i).toQ : ℝ) := by
  intro i
  have h : (L1143Cq i).toQ - (L1143Lo i).toQ ≤ (L1143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1143Hwhi : ∀ i, ((L1143Hi i).toQ : ℝ) - ((L1143Cq i).toQ : ℝ) ≤ ((L1143Wq i).toQ : ℝ) := by
  intro i
  have h : (L1143Hi i).toQ - (L1143Cq i).toQ ≤ (L1143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1143Ctx : NLCtx L1143Cert :=
  mkCtx L1143Cert L1143Hlo L1143Hhi L1143Hwlo L1143Hwhi

/-- **The packed terminal accepts `L1143`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1143Term : pCheckTerm L1143W L1143Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1143TermPos : ∀ x ∈ L1143Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1143Ctx) L1143W_le L1143W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1143Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1143Shape pshapes_len)
    L1143Shape hpos hfoldPS L1143Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1143Bank {x : Fin 6 → ℝ} (hx : x ∈ L1143Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1143TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1144 -/

def L1144Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1144Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1144Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1144Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1144Cert : NLICert6 := mkRad2Cert L1144Lo L1144Hi L1144Cq L1144Wq

def L1144W : Fin 6 → PInt := rad2W L1144Cert

theorem L1144W_le : ∀ i, (L1144Cert.wq i).toQ ≤ (L1144W i).toQ := rad2W_le _

theorem L1144W_nonneg : ∀ i, 0 ≤ (L1144Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1144Wq i).toQ := by fin_cases i <;> norm_num [L1144Wq, QR.toQ]
  exact h

theorem L1144Shape : L1144Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1144Hlo : ∀ i, ((L1144Lo i).toQ : ℝ) ≤ ((L1144Cq i).toQ : ℝ) := by
  intro i
  have h : (L1144Lo i).toQ ≤ (L1144Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1144Hhi : ∀ i, ((L1144Cq i).toQ : ℝ) ≤ ((L1144Hi i).toQ : ℝ) := by
  intro i
  have h : (L1144Cq i).toQ ≤ (L1144Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1144Hwlo : ∀ i, ((L1144Cq i).toQ : ℝ) - ((L1144Lo i).toQ : ℝ) ≤ ((L1144Wq i).toQ : ℝ) := by
  intro i
  have h : (L1144Cq i).toQ - (L1144Lo i).toQ ≤ (L1144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1144Hwhi : ∀ i, ((L1144Hi i).toQ : ℝ) - ((L1144Cq i).toQ : ℝ) ≤ ((L1144Wq i).toQ : ℝ) := by
  intro i
  have h : (L1144Hi i).toQ - (L1144Cq i).toQ ≤ (L1144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1144Ctx : NLCtx L1144Cert :=
  mkCtx L1144Cert L1144Hlo L1144Hhi L1144Hwlo L1144Hwhi

/-- **The packed terminal accepts `L1144`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1144Term : pCheckTerm L1144W L1144Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1144TermPos : ∀ x ∈ L1144Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1144Ctx) L1144W_le L1144W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1144Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1144Shape pshapes_len)
    L1144Shape hpos hfoldPS L1144Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1144Bank {x : Fin 6 → ℝ} (hx : x ∈ L1144Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1144TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1145 -/

def L1145Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1145Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1145Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1145Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1145Cert : NLICert6 := mkRad2Cert L1145Lo L1145Hi L1145Cq L1145Wq

def L1145W : Fin 6 → PInt := rad2W L1145Cert

theorem L1145W_le : ∀ i, (L1145Cert.wq i).toQ ≤ (L1145W i).toQ := rad2W_le _

theorem L1145W_nonneg : ∀ i, 0 ≤ (L1145Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1145Wq i).toQ := by fin_cases i <;> norm_num [L1145Wq, QR.toQ]
  exact h

theorem L1145Shape : L1145Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1145Hlo : ∀ i, ((L1145Lo i).toQ : ℝ) ≤ ((L1145Cq i).toQ : ℝ) := by
  intro i
  have h : (L1145Lo i).toQ ≤ (L1145Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1145Hhi : ∀ i, ((L1145Cq i).toQ : ℝ) ≤ ((L1145Hi i).toQ : ℝ) := by
  intro i
  have h : (L1145Cq i).toQ ≤ (L1145Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1145Hwlo : ∀ i, ((L1145Cq i).toQ : ℝ) - ((L1145Lo i).toQ : ℝ) ≤ ((L1145Wq i).toQ : ℝ) := by
  intro i
  have h : (L1145Cq i).toQ - (L1145Lo i).toQ ≤ (L1145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1145Hwhi : ∀ i, ((L1145Hi i).toQ : ℝ) - ((L1145Cq i).toQ : ℝ) ≤ ((L1145Wq i).toQ : ℝ) := by
  intro i
  have h : (L1145Hi i).toQ - (L1145Cq i).toQ ≤ (L1145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1145Ctx : NLCtx L1145Cert :=
  mkCtx L1145Cert L1145Hlo L1145Hhi L1145Hwlo L1145Hwhi

/-- **The packed terminal accepts `L1145`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1145Term : pCheckTerm L1145W L1145Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1145TermPos : ∀ x ∈ L1145Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1145Ctx) L1145W_le L1145W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1145Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1145Shape pshapes_len)
    L1145Shape hpos hfoldPS L1145Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1145Bank {x : Fin 6 → ℝ} (hx : x ∈ L1145Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1145TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1146 -/

def L1146Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1146Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1146Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1146Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1146Cert : NLICert6 := mkRad2Cert L1146Lo L1146Hi L1146Cq L1146Wq

def L1146W : Fin 6 → PInt := rad2W L1146Cert

theorem L1146W_le : ∀ i, (L1146Cert.wq i).toQ ≤ (L1146W i).toQ := rad2W_le _

theorem L1146W_nonneg : ∀ i, 0 ≤ (L1146Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1146Wq i).toQ := by fin_cases i <;> norm_num [L1146Wq, QR.toQ]
  exact h

theorem L1146Shape : L1146Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1146Hlo : ∀ i, ((L1146Lo i).toQ : ℝ) ≤ ((L1146Cq i).toQ : ℝ) := by
  intro i
  have h : (L1146Lo i).toQ ≤ (L1146Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1146Hhi : ∀ i, ((L1146Cq i).toQ : ℝ) ≤ ((L1146Hi i).toQ : ℝ) := by
  intro i
  have h : (L1146Cq i).toQ ≤ (L1146Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1146Hwlo : ∀ i, ((L1146Cq i).toQ : ℝ) - ((L1146Lo i).toQ : ℝ) ≤ ((L1146Wq i).toQ : ℝ) := by
  intro i
  have h : (L1146Cq i).toQ - (L1146Lo i).toQ ≤ (L1146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1146Hwhi : ∀ i, ((L1146Hi i).toQ : ℝ) - ((L1146Cq i).toQ : ℝ) ≤ ((L1146Wq i).toQ : ℝ) := by
  intro i
  have h : (L1146Hi i).toQ - (L1146Cq i).toQ ≤ (L1146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1146Ctx : NLCtx L1146Cert :=
  mkCtx L1146Cert L1146Hlo L1146Hhi L1146Hwlo L1146Hwhi

/-- **The packed terminal accepts `L1146`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1146Term : pCheckTerm L1146W L1146Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1146TermPos : ∀ x ∈ L1146Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1146Ctx) L1146W_le L1146W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1146Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1146Shape pshapes_len)
    L1146Shape hpos hfoldPS L1146Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1146Bank {x : Fin 6 → ℝ} (hx : x ∈ L1146Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1146TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1147 -/

def L1147Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1147Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1147Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1147Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1147Cert : NLICert6 := mkRad2Cert L1147Lo L1147Hi L1147Cq L1147Wq

def L1147W : Fin 6 → PInt := rad2W L1147Cert

theorem L1147W_le : ∀ i, (L1147Cert.wq i).toQ ≤ (L1147W i).toQ := rad2W_le _

theorem L1147W_nonneg : ∀ i, 0 ≤ (L1147Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1147Wq i).toQ := by fin_cases i <;> norm_num [L1147Wq, QR.toQ]
  exact h

theorem L1147Shape : L1147Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1147Hlo : ∀ i, ((L1147Lo i).toQ : ℝ) ≤ ((L1147Cq i).toQ : ℝ) := by
  intro i
  have h : (L1147Lo i).toQ ≤ (L1147Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1147Hhi : ∀ i, ((L1147Cq i).toQ : ℝ) ≤ ((L1147Hi i).toQ : ℝ) := by
  intro i
  have h : (L1147Cq i).toQ ≤ (L1147Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1147Hwlo : ∀ i, ((L1147Cq i).toQ : ℝ) - ((L1147Lo i).toQ : ℝ) ≤ ((L1147Wq i).toQ : ℝ) := by
  intro i
  have h : (L1147Cq i).toQ - (L1147Lo i).toQ ≤ (L1147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1147Hwhi : ∀ i, ((L1147Hi i).toQ : ℝ) - ((L1147Cq i).toQ : ℝ) ≤ ((L1147Wq i).toQ : ℝ) := by
  intro i
  have h : (L1147Hi i).toQ - (L1147Cq i).toQ ≤ (L1147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1147Ctx : NLCtx L1147Cert :=
  mkCtx L1147Cert L1147Hlo L1147Hhi L1147Hwlo L1147Hwhi

/-- **The packed terminal accepts `L1147`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1147Term : pCheckTerm L1147W L1147Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1147TermPos : ∀ x ∈ L1147Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1147Ctx) L1147W_le L1147W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1147Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1147Shape pshapes_len)
    L1147Shape hpos hfoldPS L1147Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1147Bank {x : Fin 6 → ℝ} (hx : x ∈ L1147Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1147TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1148 -/

def L1148Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1148Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1148Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1148Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1148Cert : NLICert6 := mkRad2Cert L1148Lo L1148Hi L1148Cq L1148Wq

def L1148W : Fin 6 → PInt := rad2W L1148Cert

theorem L1148W_le : ∀ i, (L1148Cert.wq i).toQ ≤ (L1148W i).toQ := rad2W_le _

theorem L1148W_nonneg : ∀ i, 0 ≤ (L1148Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1148Wq i).toQ := by fin_cases i <;> norm_num [L1148Wq, QR.toQ]
  exact h

theorem L1148Shape : L1148Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1148Hlo : ∀ i, ((L1148Lo i).toQ : ℝ) ≤ ((L1148Cq i).toQ : ℝ) := by
  intro i
  have h : (L1148Lo i).toQ ≤ (L1148Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1148Hhi : ∀ i, ((L1148Cq i).toQ : ℝ) ≤ ((L1148Hi i).toQ : ℝ) := by
  intro i
  have h : (L1148Cq i).toQ ≤ (L1148Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1148Hwlo : ∀ i, ((L1148Cq i).toQ : ℝ) - ((L1148Lo i).toQ : ℝ) ≤ ((L1148Wq i).toQ : ℝ) := by
  intro i
  have h : (L1148Cq i).toQ - (L1148Lo i).toQ ≤ (L1148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1148Hwhi : ∀ i, ((L1148Hi i).toQ : ℝ) - ((L1148Cq i).toQ : ℝ) ≤ ((L1148Wq i).toQ : ℝ) := by
  intro i
  have h : (L1148Hi i).toQ - (L1148Cq i).toQ ≤ (L1148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1148Ctx : NLCtx L1148Cert :=
  mkCtx L1148Cert L1148Hlo L1148Hhi L1148Hwlo L1148Hwhi

/-- **The packed terminal accepts `L1148`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1148Term : pCheckTerm L1148W L1148Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1148TermPos : ∀ x ∈ L1148Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1148Ctx) L1148W_le L1148W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1148Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1148Shape pshapes_len)
    L1148Shape hpos hfoldPS L1148Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1148Bank {x : Fin 6 → ℝ} (hx : x ∈ L1148Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1148TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1149 -/

def L1149Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1149Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(202897 : Int), 99999⟩]
def L1149Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(402897 : Int), 199999⟩]
def L1149Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1149Cert : NLICert6 := mkRad2Cert L1149Lo L1149Hi L1149Cq L1149Wq

def L1149W : Fin 6 → PInt := rad2W L1149Cert

theorem L1149W_le : ∀ i, (L1149Cert.wq i).toQ ≤ (L1149W i).toQ := rad2W_le _

theorem L1149W_nonneg : ∀ i, 0 ≤ (L1149Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1149Wq i).toQ := by fin_cases i <;> norm_num [L1149Wq, QR.toQ]
  exact h

theorem L1149Shape : L1149Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1149Hlo : ∀ i, ((L1149Lo i).toQ : ℝ) ≤ ((L1149Cq i).toQ : ℝ) := by
  intro i
  have h : (L1149Lo i).toQ ≤ (L1149Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1149Hhi : ∀ i, ((L1149Cq i).toQ : ℝ) ≤ ((L1149Hi i).toQ : ℝ) := by
  intro i
  have h : (L1149Cq i).toQ ≤ (L1149Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1149Hwlo : ∀ i, ((L1149Cq i).toQ : ℝ) - ((L1149Lo i).toQ : ℝ) ≤ ((L1149Wq i).toQ : ℝ) := by
  intro i
  have h : (L1149Cq i).toQ - (L1149Lo i).toQ ≤ (L1149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1149Hwhi : ∀ i, ((L1149Hi i).toQ : ℝ) - ((L1149Cq i).toQ : ℝ) ≤ ((L1149Wq i).toQ : ℝ) := by
  intro i
  have h : (L1149Hi i).toQ - (L1149Cq i).toQ ≤ (L1149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1149Ctx : NLCtx L1149Cert :=
  mkCtx L1149Cert L1149Hlo L1149Hhi L1149Hwlo L1149Hwhi

/-- **The packed terminal accepts `L1149`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1149Term : pCheckTerm L1149W L1149Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1149TermPos : ∀ x ∈ L1149Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1149Ctx) L1149W_le L1149W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1149Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1149Shape pshapes_len)
    L1149Shape hpos hfoldPS L1149Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1149Bank {x : Fin 6 → ℝ} (hx : x ∈ L1149Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1149TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1150 -/

def L1150Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L1150Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1150Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L1150Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1150Cert : NLICert6 := mkRad2Cert L1150Lo L1150Hi L1150Cq L1150Wq

def L1150W : Fin 6 → PInt := rad2W L1150Cert

theorem L1150W_le : ∀ i, (L1150Cert.wq i).toQ ≤ (L1150W i).toQ := rad2W_le _

theorem L1150W_nonneg : ∀ i, 0 ≤ (L1150Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1150Wq i).toQ := by fin_cases i <;> norm_num [L1150Wq, QR.toQ]
  exact h

theorem L1150Shape : L1150Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1150Hlo : ∀ i, ((L1150Lo i).toQ : ℝ) ≤ ((L1150Cq i).toQ : ℝ) := by
  intro i
  have h : (L1150Lo i).toQ ≤ (L1150Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1150Hhi : ∀ i, ((L1150Cq i).toQ : ℝ) ≤ ((L1150Hi i).toQ : ℝ) := by
  intro i
  have h : (L1150Cq i).toQ ≤ (L1150Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1150Hwlo : ∀ i, ((L1150Cq i).toQ : ℝ) - ((L1150Lo i).toQ : ℝ) ≤ ((L1150Wq i).toQ : ℝ) := by
  intro i
  have h : (L1150Cq i).toQ - (L1150Lo i).toQ ≤ (L1150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1150Hwhi : ∀ i, ((L1150Hi i).toQ : ℝ) - ((L1150Cq i).toQ : ℝ) ≤ ((L1150Wq i).toQ : ℝ) := by
  intro i
  have h : (L1150Hi i).toQ - (L1150Cq i).toQ ≤ (L1150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1150Ctx : NLCtx L1150Cert :=
  mkCtx L1150Cert L1150Hlo L1150Hhi L1150Hwlo L1150Hwhi

/-- **The packed terminal accepts `L1150`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1150Term : pCheckTerm L1150W L1150Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1150TermPos : ∀ x ∈ L1150Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1150Ctx) L1150W_le L1150W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1150Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1150Shape pshapes_len)
    L1150Shape hpos hfoldPS L1150Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1150Bank {x : Fin 6 → ℝ} (hx : x ∈ L1150Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1150TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1151 -/

def L1151Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1151Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1151Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1151Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1151Cert : NLICert6 := mkRad2Cert L1151Lo L1151Hi L1151Cq L1151Wq

def L1151W : Fin 6 → PInt := rad2W L1151Cert

theorem L1151W_le : ∀ i, (L1151Cert.wq i).toQ ≤ (L1151W i).toQ := rad2W_le _

theorem L1151W_nonneg : ∀ i, 0 ≤ (L1151Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1151Wq i).toQ := by fin_cases i <;> norm_num [L1151Wq, QR.toQ]
  exact h

theorem L1151Shape : L1151Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1151Hlo : ∀ i, ((L1151Lo i).toQ : ℝ) ≤ ((L1151Cq i).toQ : ℝ) := by
  intro i
  have h : (L1151Lo i).toQ ≤ (L1151Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1151Hhi : ∀ i, ((L1151Cq i).toQ : ℝ) ≤ ((L1151Hi i).toQ : ℝ) := by
  intro i
  have h : (L1151Cq i).toQ ≤ (L1151Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1151Hwlo : ∀ i, ((L1151Cq i).toQ : ℝ) - ((L1151Lo i).toQ : ℝ) ≤ ((L1151Wq i).toQ : ℝ) := by
  intro i
  have h : (L1151Cq i).toQ - (L1151Lo i).toQ ≤ (L1151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1151Hwhi : ∀ i, ((L1151Hi i).toQ : ℝ) - ((L1151Cq i).toQ : ℝ) ≤ ((L1151Wq i).toQ : ℝ) := by
  intro i
  have h : (L1151Hi i).toQ - (L1151Cq i).toQ ≤ (L1151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1151Ctx : NLCtx L1151Cert :=
  mkCtx L1151Cert L1151Hlo L1151Hhi L1151Hwlo L1151Hwhi

/-- **The packed terminal accepts `L1151`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1151Term : pCheckTerm L1151W L1151Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1151TermPos : ∀ x ∈ L1151Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1151Ctx) L1151W_le L1151W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1151Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1151Shape pshapes_len)
    L1151Shape hpos hfoldPS L1151Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1151Bank {x : Fin 6 → ℝ} (hx : x ∈ L1151Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1151TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
