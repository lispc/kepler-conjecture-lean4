/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_069 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1104 -/

def L1104Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1104Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1104Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1104Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1104Cert : NLICert6 := mkRad2Cert L1104Lo L1104Hi L1104Cq L1104Wq

def L1104W : Fin 6 → PInt := rad2W L1104Cert

theorem L1104W_le : ∀ i, (L1104Cert.wq i).toQ ≤ (L1104W i).toQ := rad2W_le _

theorem L1104W_nonneg : ∀ i, 0 ≤ (L1104Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1104Wq i).toQ := by fin_cases i <;> norm_num [L1104Wq, QR.toQ]
  exact h

theorem L1104Shape : L1104Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1104Hlo : ∀ i, ((L1104Lo i).toQ : ℝ) ≤ ((L1104Cq i).toQ : ℝ) := by
  intro i
  have h : (L1104Lo i).toQ ≤ (L1104Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1104Hhi : ∀ i, ((L1104Cq i).toQ : ℝ) ≤ ((L1104Hi i).toQ : ℝ) := by
  intro i
  have h : (L1104Cq i).toQ ≤ (L1104Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1104Hwlo : ∀ i, ((L1104Cq i).toQ : ℝ) - ((L1104Lo i).toQ : ℝ) ≤ ((L1104Wq i).toQ : ℝ) := by
  intro i
  have h : (L1104Cq i).toQ - (L1104Lo i).toQ ≤ (L1104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1104Hwhi : ∀ i, ((L1104Hi i).toQ : ℝ) - ((L1104Cq i).toQ : ℝ) ≤ ((L1104Wq i).toQ : ℝ) := by
  intro i
  have h : (L1104Hi i).toQ - (L1104Cq i).toQ ≤ (L1104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1104Ctx : NLCtx L1104Cert :=
  mkCtx L1104Cert L1104Hlo L1104Hhi L1104Hwlo L1104Hwhi

/-- **The packed terminal accepts `L1104`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1104Term : pCheckTerm L1104W L1104Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1104TermPos : ∀ x ∈ L1104Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1104Ctx) L1104W_le L1104W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1104Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1104Shape pshapes_len)
    L1104Shape hpos hfoldPS L1104Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1104Bank {x : Fin 6 → ℝ} (hx : x ∈ L1104Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1104TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1105 -/

def L1105Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1105Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1105Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1105Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1105Cert : NLICert6 := mkRad2Cert L1105Lo L1105Hi L1105Cq L1105Wq

def L1105W : Fin 6 → PInt := rad2W L1105Cert

theorem L1105W_le : ∀ i, (L1105Cert.wq i).toQ ≤ (L1105W i).toQ := rad2W_le _

theorem L1105W_nonneg : ∀ i, 0 ≤ (L1105Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1105Wq i).toQ := by fin_cases i <;> norm_num [L1105Wq, QR.toQ]
  exact h

theorem L1105Shape : L1105Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1105Hlo : ∀ i, ((L1105Lo i).toQ : ℝ) ≤ ((L1105Cq i).toQ : ℝ) := by
  intro i
  have h : (L1105Lo i).toQ ≤ (L1105Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1105Hhi : ∀ i, ((L1105Cq i).toQ : ℝ) ≤ ((L1105Hi i).toQ : ℝ) := by
  intro i
  have h : (L1105Cq i).toQ ≤ (L1105Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1105Hwlo : ∀ i, ((L1105Cq i).toQ : ℝ) - ((L1105Lo i).toQ : ℝ) ≤ ((L1105Wq i).toQ : ℝ) := by
  intro i
  have h : (L1105Cq i).toQ - (L1105Lo i).toQ ≤ (L1105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1105Hwhi : ∀ i, ((L1105Hi i).toQ : ℝ) - ((L1105Cq i).toQ : ℝ) ≤ ((L1105Wq i).toQ : ℝ) := by
  intro i
  have h : (L1105Hi i).toQ - (L1105Cq i).toQ ≤ (L1105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1105Ctx : NLCtx L1105Cert :=
  mkCtx L1105Cert L1105Hlo L1105Hhi L1105Hwlo L1105Hwhi

/-- **The packed terminal accepts `L1105`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1105Term : pCheckTerm L1105W L1105Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1105TermPos : ∀ x ∈ L1105Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1105Ctx) L1105W_le L1105W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1105Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1105Shape pshapes_len)
    L1105Shape hpos hfoldPS L1105Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1105Bank {x : Fin 6 → ℝ} (hx : x ∈ L1105Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1105TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1106 -/

def L1106Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1106Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1106Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1106Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1106Cert : NLICert6 := mkRad2Cert L1106Lo L1106Hi L1106Cq L1106Wq

def L1106W : Fin 6 → PInt := rad2W L1106Cert

theorem L1106W_le : ∀ i, (L1106Cert.wq i).toQ ≤ (L1106W i).toQ := rad2W_le _

theorem L1106W_nonneg : ∀ i, 0 ≤ (L1106Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1106Wq i).toQ := by fin_cases i <;> norm_num [L1106Wq, QR.toQ]
  exact h

theorem L1106Shape : L1106Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1106Hlo : ∀ i, ((L1106Lo i).toQ : ℝ) ≤ ((L1106Cq i).toQ : ℝ) := by
  intro i
  have h : (L1106Lo i).toQ ≤ (L1106Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1106Hhi : ∀ i, ((L1106Cq i).toQ : ℝ) ≤ ((L1106Hi i).toQ : ℝ) := by
  intro i
  have h : (L1106Cq i).toQ ≤ (L1106Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1106Hwlo : ∀ i, ((L1106Cq i).toQ : ℝ) - ((L1106Lo i).toQ : ℝ) ≤ ((L1106Wq i).toQ : ℝ) := by
  intro i
  have h : (L1106Cq i).toQ - (L1106Lo i).toQ ≤ (L1106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1106Hwhi : ∀ i, ((L1106Hi i).toQ : ℝ) - ((L1106Cq i).toQ : ℝ) ≤ ((L1106Wq i).toQ : ℝ) := by
  intro i
  have h : (L1106Hi i).toQ - (L1106Cq i).toQ ≤ (L1106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1106Ctx : NLCtx L1106Cert :=
  mkCtx L1106Cert L1106Hlo L1106Hhi L1106Hwlo L1106Hwhi

/-- **The packed terminal accepts `L1106`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1106Term : pCheckTerm L1106W L1106Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1106TermPos : ∀ x ∈ L1106Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1106Ctx) L1106W_le L1106W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1106Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1106Shape pshapes_len)
    L1106Shape hpos hfoldPS L1106Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1106Bank {x : Fin 6 → ℝ} (hx : x ∈ L1106Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1106TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1107 -/

def L1107Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1107Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1107Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1107Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1107Cert : NLICert6 := mkRad2Cert L1107Lo L1107Hi L1107Cq L1107Wq

def L1107W : Fin 6 → PInt := rad2W L1107Cert

theorem L1107W_le : ∀ i, (L1107Cert.wq i).toQ ≤ (L1107W i).toQ := rad2W_le _

theorem L1107W_nonneg : ∀ i, 0 ≤ (L1107Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1107Wq i).toQ := by fin_cases i <;> norm_num [L1107Wq, QR.toQ]
  exact h

theorem L1107Shape : L1107Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1107Hlo : ∀ i, ((L1107Lo i).toQ : ℝ) ≤ ((L1107Cq i).toQ : ℝ) := by
  intro i
  have h : (L1107Lo i).toQ ≤ (L1107Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1107Hhi : ∀ i, ((L1107Cq i).toQ : ℝ) ≤ ((L1107Hi i).toQ : ℝ) := by
  intro i
  have h : (L1107Cq i).toQ ≤ (L1107Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1107Hwlo : ∀ i, ((L1107Cq i).toQ : ℝ) - ((L1107Lo i).toQ : ℝ) ≤ ((L1107Wq i).toQ : ℝ) := by
  intro i
  have h : (L1107Cq i).toQ - (L1107Lo i).toQ ≤ (L1107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1107Hwhi : ∀ i, ((L1107Hi i).toQ : ℝ) - ((L1107Cq i).toQ : ℝ) ≤ ((L1107Wq i).toQ : ℝ) := by
  intro i
  have h : (L1107Hi i).toQ - (L1107Cq i).toQ ≤ (L1107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1107Ctx : NLCtx L1107Cert :=
  mkCtx L1107Cert L1107Hlo L1107Hhi L1107Hwlo L1107Hwhi

/-- **The packed terminal accepts `L1107`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1107Term : pCheckTerm L1107W L1107Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1107TermPos : ∀ x ∈ L1107Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1107Ctx) L1107W_le L1107W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1107Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1107Shape pshapes_len)
    L1107Shape hpos hfoldPS L1107Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1107Bank {x : Fin 6 → ℝ} (hx : x ∈ L1107Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1107TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1108 -/

def L1108Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1108Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1108Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1108Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1108Cert : NLICert6 := mkRad2Cert L1108Lo L1108Hi L1108Cq L1108Wq

def L1108W : Fin 6 → PInt := rad2W L1108Cert

theorem L1108W_le : ∀ i, (L1108Cert.wq i).toQ ≤ (L1108W i).toQ := rad2W_le _

theorem L1108W_nonneg : ∀ i, 0 ≤ (L1108Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1108Wq i).toQ := by fin_cases i <;> norm_num [L1108Wq, QR.toQ]
  exact h

theorem L1108Shape : L1108Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1108Hlo : ∀ i, ((L1108Lo i).toQ : ℝ) ≤ ((L1108Cq i).toQ : ℝ) := by
  intro i
  have h : (L1108Lo i).toQ ≤ (L1108Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1108Hhi : ∀ i, ((L1108Cq i).toQ : ℝ) ≤ ((L1108Hi i).toQ : ℝ) := by
  intro i
  have h : (L1108Cq i).toQ ≤ (L1108Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1108Hwlo : ∀ i, ((L1108Cq i).toQ : ℝ) - ((L1108Lo i).toQ : ℝ) ≤ ((L1108Wq i).toQ : ℝ) := by
  intro i
  have h : (L1108Cq i).toQ - (L1108Lo i).toQ ≤ (L1108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1108Hwhi : ∀ i, ((L1108Hi i).toQ : ℝ) - ((L1108Cq i).toQ : ℝ) ≤ ((L1108Wq i).toQ : ℝ) := by
  intro i
  have h : (L1108Hi i).toQ - (L1108Cq i).toQ ≤ (L1108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1108Ctx : NLCtx L1108Cert :=
  mkCtx L1108Cert L1108Hlo L1108Hhi L1108Hwlo L1108Hwhi

/-- **The packed terminal accepts `L1108`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1108Term : pCheckTerm L1108W L1108Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1108TermPos : ∀ x ∈ L1108Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1108Ctx) L1108W_le L1108W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1108Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1108Shape pshapes_len)
    L1108Shape hpos hfoldPS L1108Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1108Bank {x : Fin 6 → ℝ} (hx : x ∈ L1108Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1108TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1109 -/

def L1109Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1109Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1109Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1109Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1109Cert : NLICert6 := mkRad2Cert L1109Lo L1109Hi L1109Cq L1109Wq

def L1109W : Fin 6 → PInt := rad2W L1109Cert

theorem L1109W_le : ∀ i, (L1109Cert.wq i).toQ ≤ (L1109W i).toQ := rad2W_le _

theorem L1109W_nonneg : ∀ i, 0 ≤ (L1109Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1109Wq i).toQ := by fin_cases i <;> norm_num [L1109Wq, QR.toQ]
  exact h

theorem L1109Shape : L1109Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1109Hlo : ∀ i, ((L1109Lo i).toQ : ℝ) ≤ ((L1109Cq i).toQ : ℝ) := by
  intro i
  have h : (L1109Lo i).toQ ≤ (L1109Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1109Hhi : ∀ i, ((L1109Cq i).toQ : ℝ) ≤ ((L1109Hi i).toQ : ℝ) := by
  intro i
  have h : (L1109Cq i).toQ ≤ (L1109Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1109Hwlo : ∀ i, ((L1109Cq i).toQ : ℝ) - ((L1109Lo i).toQ : ℝ) ≤ ((L1109Wq i).toQ : ℝ) := by
  intro i
  have h : (L1109Cq i).toQ - (L1109Lo i).toQ ≤ (L1109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1109Hwhi : ∀ i, ((L1109Hi i).toQ : ℝ) - ((L1109Cq i).toQ : ℝ) ≤ ((L1109Wq i).toQ : ℝ) := by
  intro i
  have h : (L1109Hi i).toQ - (L1109Cq i).toQ ≤ (L1109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1109Ctx : NLCtx L1109Cert :=
  mkCtx L1109Cert L1109Hlo L1109Hhi L1109Hwlo L1109Hwhi

/-- **The packed terminal accepts `L1109`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1109Term : pCheckTerm L1109W L1109Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1109TermPos : ∀ x ∈ L1109Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1109Ctx) L1109W_le L1109W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1109Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1109Shape pshapes_len)
    L1109Shape hpos hfoldPS L1109Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1109Bank {x : Fin 6 → ℝ} (hx : x ∈ L1109Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1109TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1110 -/

def L1110Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1110Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1110Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1110Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1110Cert : NLICert6 := mkRad2Cert L1110Lo L1110Hi L1110Cq L1110Wq

def L1110W : Fin 6 → PInt := rad2W L1110Cert

theorem L1110W_le : ∀ i, (L1110Cert.wq i).toQ ≤ (L1110W i).toQ := rad2W_le _

theorem L1110W_nonneg : ∀ i, 0 ≤ (L1110Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1110Wq i).toQ := by fin_cases i <;> norm_num [L1110Wq, QR.toQ]
  exact h

theorem L1110Shape : L1110Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1110Hlo : ∀ i, ((L1110Lo i).toQ : ℝ) ≤ ((L1110Cq i).toQ : ℝ) := by
  intro i
  have h : (L1110Lo i).toQ ≤ (L1110Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1110Hhi : ∀ i, ((L1110Cq i).toQ : ℝ) ≤ ((L1110Hi i).toQ : ℝ) := by
  intro i
  have h : (L1110Cq i).toQ ≤ (L1110Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1110Hwlo : ∀ i, ((L1110Cq i).toQ : ℝ) - ((L1110Lo i).toQ : ℝ) ≤ ((L1110Wq i).toQ : ℝ) := by
  intro i
  have h : (L1110Cq i).toQ - (L1110Lo i).toQ ≤ (L1110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1110Hwhi : ∀ i, ((L1110Hi i).toQ : ℝ) - ((L1110Cq i).toQ : ℝ) ≤ ((L1110Wq i).toQ : ℝ) := by
  intro i
  have h : (L1110Hi i).toQ - (L1110Cq i).toQ ≤ (L1110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1110Ctx : NLCtx L1110Cert :=
  mkCtx L1110Cert L1110Hlo L1110Hhi L1110Hwlo L1110Hwhi

/-- **The packed terminal accepts `L1110`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1110Term : pCheckTerm L1110W L1110Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1110TermPos : ∀ x ∈ L1110Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1110Ctx) L1110W_le L1110W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1110Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1110Shape pshapes_len)
    L1110Shape hpos hfoldPS L1110Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1110Bank {x : Fin 6 → ℝ} (hx : x ∈ L1110Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1110TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1111 -/

def L1111Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1111Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1111Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1111Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1111Cert : NLICert6 := mkRad2Cert L1111Lo L1111Hi L1111Cq L1111Wq

def L1111W : Fin 6 → PInt := rad2W L1111Cert

theorem L1111W_le : ∀ i, (L1111Cert.wq i).toQ ≤ (L1111W i).toQ := rad2W_le _

theorem L1111W_nonneg : ∀ i, 0 ≤ (L1111Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1111Wq i).toQ := by fin_cases i <;> norm_num [L1111Wq, QR.toQ]
  exact h

theorem L1111Shape : L1111Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1111Hlo : ∀ i, ((L1111Lo i).toQ : ℝ) ≤ ((L1111Cq i).toQ : ℝ) := by
  intro i
  have h : (L1111Lo i).toQ ≤ (L1111Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1111Hhi : ∀ i, ((L1111Cq i).toQ : ℝ) ≤ ((L1111Hi i).toQ : ℝ) := by
  intro i
  have h : (L1111Cq i).toQ ≤ (L1111Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1111Hwlo : ∀ i, ((L1111Cq i).toQ : ℝ) - ((L1111Lo i).toQ : ℝ) ≤ ((L1111Wq i).toQ : ℝ) := by
  intro i
  have h : (L1111Cq i).toQ - (L1111Lo i).toQ ≤ (L1111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1111Hwhi : ∀ i, ((L1111Hi i).toQ : ℝ) - ((L1111Cq i).toQ : ℝ) ≤ ((L1111Wq i).toQ : ℝ) := by
  intro i
  have h : (L1111Hi i).toQ - (L1111Cq i).toQ ≤ (L1111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1111Ctx : NLCtx L1111Cert :=
  mkCtx L1111Cert L1111Hlo L1111Hhi L1111Hwlo L1111Hwhi

/-- **The packed terminal accepts `L1111`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1111Term : pCheckTerm L1111W L1111Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1111TermPos : ∀ x ∈ L1111Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1111Ctx) L1111W_le L1111W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1111Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1111Shape pshapes_len)
    L1111Shape hpos hfoldPS L1111Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1111Bank {x : Fin 6 → ℝ} (hx : x ∈ L1111Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1111TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1112 -/

def L1112Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1112Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1112Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1112Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1112Cert : NLICert6 := mkRad2Cert L1112Lo L1112Hi L1112Cq L1112Wq

def L1112W : Fin 6 → PInt := rad2W L1112Cert

theorem L1112W_le : ∀ i, (L1112Cert.wq i).toQ ≤ (L1112W i).toQ := rad2W_le _

theorem L1112W_nonneg : ∀ i, 0 ≤ (L1112Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1112Wq i).toQ := by fin_cases i <;> norm_num [L1112Wq, QR.toQ]
  exact h

theorem L1112Shape : L1112Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1112Hlo : ∀ i, ((L1112Lo i).toQ : ℝ) ≤ ((L1112Cq i).toQ : ℝ) := by
  intro i
  have h : (L1112Lo i).toQ ≤ (L1112Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1112Hhi : ∀ i, ((L1112Cq i).toQ : ℝ) ≤ ((L1112Hi i).toQ : ℝ) := by
  intro i
  have h : (L1112Cq i).toQ ≤ (L1112Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1112Hwlo : ∀ i, ((L1112Cq i).toQ : ℝ) - ((L1112Lo i).toQ : ℝ) ≤ ((L1112Wq i).toQ : ℝ) := by
  intro i
  have h : (L1112Cq i).toQ - (L1112Lo i).toQ ≤ (L1112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1112Hwhi : ∀ i, ((L1112Hi i).toQ : ℝ) - ((L1112Cq i).toQ : ℝ) ≤ ((L1112Wq i).toQ : ℝ) := by
  intro i
  have h : (L1112Hi i).toQ - (L1112Cq i).toQ ≤ (L1112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1112Ctx : NLCtx L1112Cert :=
  mkCtx L1112Cert L1112Hlo L1112Hhi L1112Hwlo L1112Hwhi

/-- **The packed terminal accepts `L1112`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1112Term : pCheckTerm L1112W L1112Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1112TermPos : ∀ x ∈ L1112Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1112Ctx) L1112W_le L1112W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1112Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1112Shape pshapes_len)
    L1112Shape hpos hfoldPS L1112Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1112Bank {x : Fin 6 → ℝ} (hx : x ∈ L1112Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1112TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1113 -/

def L1113Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1113Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1113Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1113Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1113Cert : NLICert6 := mkRad2Cert L1113Lo L1113Hi L1113Cq L1113Wq

def L1113W : Fin 6 → PInt := rad2W L1113Cert

theorem L1113W_le : ∀ i, (L1113Cert.wq i).toQ ≤ (L1113W i).toQ := rad2W_le _

theorem L1113W_nonneg : ∀ i, 0 ≤ (L1113Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1113Wq i).toQ := by fin_cases i <;> norm_num [L1113Wq, QR.toQ]
  exact h

theorem L1113Shape : L1113Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1113Hlo : ∀ i, ((L1113Lo i).toQ : ℝ) ≤ ((L1113Cq i).toQ : ℝ) := by
  intro i
  have h : (L1113Lo i).toQ ≤ (L1113Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1113Hhi : ∀ i, ((L1113Cq i).toQ : ℝ) ≤ ((L1113Hi i).toQ : ℝ) := by
  intro i
  have h : (L1113Cq i).toQ ≤ (L1113Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1113Hwlo : ∀ i, ((L1113Cq i).toQ : ℝ) - ((L1113Lo i).toQ : ℝ) ≤ ((L1113Wq i).toQ : ℝ) := by
  intro i
  have h : (L1113Cq i).toQ - (L1113Lo i).toQ ≤ (L1113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1113Hwhi : ∀ i, ((L1113Hi i).toQ : ℝ) - ((L1113Cq i).toQ : ℝ) ≤ ((L1113Wq i).toQ : ℝ) := by
  intro i
  have h : (L1113Hi i).toQ - (L1113Cq i).toQ ≤ (L1113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1113Ctx : NLCtx L1113Cert :=
  mkCtx L1113Cert L1113Hlo L1113Hhi L1113Hwlo L1113Hwhi

/-- **The packed terminal accepts `L1113`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1113Term : pCheckTerm L1113W L1113Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1113TermPos : ∀ x ∈ L1113Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1113Ctx) L1113W_le L1113W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1113Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1113Shape pshapes_len)
    L1113Shape hpos hfoldPS L1113Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1113Bank {x : Fin 6 → ℝ} (hx : x ∈ L1113Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1113TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1114 -/

def L1114Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1114Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1114Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1114Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1114Cert : NLICert6 := mkRad2Cert L1114Lo L1114Hi L1114Cq L1114Wq

def L1114W : Fin 6 → PInt := rad2W L1114Cert

theorem L1114W_le : ∀ i, (L1114Cert.wq i).toQ ≤ (L1114W i).toQ := rad2W_le _

theorem L1114W_nonneg : ∀ i, 0 ≤ (L1114Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1114Wq i).toQ := by fin_cases i <;> norm_num [L1114Wq, QR.toQ]
  exact h

theorem L1114Shape : L1114Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1114Hlo : ∀ i, ((L1114Lo i).toQ : ℝ) ≤ ((L1114Cq i).toQ : ℝ) := by
  intro i
  have h : (L1114Lo i).toQ ≤ (L1114Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1114Hhi : ∀ i, ((L1114Cq i).toQ : ℝ) ≤ ((L1114Hi i).toQ : ℝ) := by
  intro i
  have h : (L1114Cq i).toQ ≤ (L1114Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1114Hwlo : ∀ i, ((L1114Cq i).toQ : ℝ) - ((L1114Lo i).toQ : ℝ) ≤ ((L1114Wq i).toQ : ℝ) := by
  intro i
  have h : (L1114Cq i).toQ - (L1114Lo i).toQ ≤ (L1114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1114Hwhi : ∀ i, ((L1114Hi i).toQ : ℝ) - ((L1114Cq i).toQ : ℝ) ≤ ((L1114Wq i).toQ : ℝ) := by
  intro i
  have h : (L1114Hi i).toQ - (L1114Cq i).toQ ≤ (L1114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1114Ctx : NLCtx L1114Cert :=
  mkCtx L1114Cert L1114Hlo L1114Hhi L1114Hwlo L1114Hwhi

/-- **The packed terminal accepts `L1114`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1114Term : pCheckTerm L1114W L1114Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1114TermPos : ∀ x ∈ L1114Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1114Ctx) L1114W_le L1114W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1114Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1114Shape pshapes_len)
    L1114Shape hpos hfoldPS L1114Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1114Bank {x : Fin 6 → ℝ} (hx : x ∈ L1114Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1114TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1115 -/

def L1115Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1115Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1115Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1115Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1115Cert : NLICert6 := mkRad2Cert L1115Lo L1115Hi L1115Cq L1115Wq

def L1115W : Fin 6 → PInt := rad2W L1115Cert

theorem L1115W_le : ∀ i, (L1115Cert.wq i).toQ ≤ (L1115W i).toQ := rad2W_le _

theorem L1115W_nonneg : ∀ i, 0 ≤ (L1115Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1115Wq i).toQ := by fin_cases i <;> norm_num [L1115Wq, QR.toQ]
  exact h

theorem L1115Shape : L1115Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1115Hlo : ∀ i, ((L1115Lo i).toQ : ℝ) ≤ ((L1115Cq i).toQ : ℝ) := by
  intro i
  have h : (L1115Lo i).toQ ≤ (L1115Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1115Hhi : ∀ i, ((L1115Cq i).toQ : ℝ) ≤ ((L1115Hi i).toQ : ℝ) := by
  intro i
  have h : (L1115Cq i).toQ ≤ (L1115Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1115Hwlo : ∀ i, ((L1115Cq i).toQ : ℝ) - ((L1115Lo i).toQ : ℝ) ≤ ((L1115Wq i).toQ : ℝ) := by
  intro i
  have h : (L1115Cq i).toQ - (L1115Lo i).toQ ≤ (L1115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1115Hwhi : ∀ i, ((L1115Hi i).toQ : ℝ) - ((L1115Cq i).toQ : ℝ) ≤ ((L1115Wq i).toQ : ℝ) := by
  intro i
  have h : (L1115Hi i).toQ - (L1115Cq i).toQ ≤ (L1115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1115Ctx : NLCtx L1115Cert :=
  mkCtx L1115Cert L1115Hlo L1115Hhi L1115Hwlo L1115Hwhi

/-- **The packed terminal accepts `L1115`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1115Term : pCheckTerm L1115W L1115Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1115TermPos : ∀ x ∈ L1115Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1115Ctx) L1115W_le L1115W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1115Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1115Shape pshapes_len)
    L1115Shape hpos hfoldPS L1115Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1115Bank {x : Fin 6 → ℝ} (hx : x ∈ L1115Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1115TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1116 -/

def L1116Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1116Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1116Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1116Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1116Cert : NLICert6 := mkRad2Cert L1116Lo L1116Hi L1116Cq L1116Wq

def L1116W : Fin 6 → PInt := rad2W L1116Cert

theorem L1116W_le : ∀ i, (L1116Cert.wq i).toQ ≤ (L1116W i).toQ := rad2W_le _

theorem L1116W_nonneg : ∀ i, 0 ≤ (L1116Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1116Wq i).toQ := by fin_cases i <;> norm_num [L1116Wq, QR.toQ]
  exact h

theorem L1116Shape : L1116Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1116Hlo : ∀ i, ((L1116Lo i).toQ : ℝ) ≤ ((L1116Cq i).toQ : ℝ) := by
  intro i
  have h : (L1116Lo i).toQ ≤ (L1116Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1116Hhi : ∀ i, ((L1116Cq i).toQ : ℝ) ≤ ((L1116Hi i).toQ : ℝ) := by
  intro i
  have h : (L1116Cq i).toQ ≤ (L1116Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1116Hwlo : ∀ i, ((L1116Cq i).toQ : ℝ) - ((L1116Lo i).toQ : ℝ) ≤ ((L1116Wq i).toQ : ℝ) := by
  intro i
  have h : (L1116Cq i).toQ - (L1116Lo i).toQ ≤ (L1116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1116Hwhi : ∀ i, ((L1116Hi i).toQ : ℝ) - ((L1116Cq i).toQ : ℝ) ≤ ((L1116Wq i).toQ : ℝ) := by
  intro i
  have h : (L1116Hi i).toQ - (L1116Cq i).toQ ≤ (L1116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1116Ctx : NLCtx L1116Cert :=
  mkCtx L1116Cert L1116Hlo L1116Hhi L1116Hwlo L1116Hwhi

/-- **The packed terminal accepts `L1116`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1116Term : pCheckTerm L1116W L1116Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1116TermPos : ∀ x ∈ L1116Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1116Ctx) L1116W_le L1116W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1116Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1116Shape pshapes_len)
    L1116Shape hpos hfoldPS L1116Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1116Bank {x : Fin 6 → ℝ} (hx : x ∈ L1116Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1116TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1117 -/

def L1117Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1117Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1117Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1117Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1117Cert : NLICert6 := mkRad2Cert L1117Lo L1117Hi L1117Cq L1117Wq

def L1117W : Fin 6 → PInt := rad2W L1117Cert

theorem L1117W_le : ∀ i, (L1117Cert.wq i).toQ ≤ (L1117W i).toQ := rad2W_le _

theorem L1117W_nonneg : ∀ i, 0 ≤ (L1117Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1117Wq i).toQ := by fin_cases i <;> norm_num [L1117Wq, QR.toQ]
  exact h

theorem L1117Shape : L1117Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1117Hlo : ∀ i, ((L1117Lo i).toQ : ℝ) ≤ ((L1117Cq i).toQ : ℝ) := by
  intro i
  have h : (L1117Lo i).toQ ≤ (L1117Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1117Hhi : ∀ i, ((L1117Cq i).toQ : ℝ) ≤ ((L1117Hi i).toQ : ℝ) := by
  intro i
  have h : (L1117Cq i).toQ ≤ (L1117Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1117Hwlo : ∀ i, ((L1117Cq i).toQ : ℝ) - ((L1117Lo i).toQ : ℝ) ≤ ((L1117Wq i).toQ : ℝ) := by
  intro i
  have h : (L1117Cq i).toQ - (L1117Lo i).toQ ≤ (L1117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1117Hwhi : ∀ i, ((L1117Hi i).toQ : ℝ) - ((L1117Cq i).toQ : ℝ) ≤ ((L1117Wq i).toQ : ℝ) := by
  intro i
  have h : (L1117Hi i).toQ - (L1117Cq i).toQ ≤ (L1117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1117Ctx : NLCtx L1117Cert :=
  mkCtx L1117Cert L1117Hlo L1117Hhi L1117Hwlo L1117Hwhi

/-- **The packed terminal accepts `L1117`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1117Term : pCheckTerm L1117W L1117Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1117TermPos : ∀ x ∈ L1117Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1117Ctx) L1117W_le L1117W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1117Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1117Shape pshapes_len)
    L1117Shape hpos hfoldPS L1117Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1117Bank {x : Fin 6 → ℝ} (hx : x ∈ L1117Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1117TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1118 -/

def L1118Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1118Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1118Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1118Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1118Cert : NLICert6 := mkRad2Cert L1118Lo L1118Hi L1118Cq L1118Wq

def L1118W : Fin 6 → PInt := rad2W L1118Cert

theorem L1118W_le : ∀ i, (L1118Cert.wq i).toQ ≤ (L1118W i).toQ := rad2W_le _

theorem L1118W_nonneg : ∀ i, 0 ≤ (L1118Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1118Wq i).toQ := by fin_cases i <;> norm_num [L1118Wq, QR.toQ]
  exact h

theorem L1118Shape : L1118Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1118Hlo : ∀ i, ((L1118Lo i).toQ : ℝ) ≤ ((L1118Cq i).toQ : ℝ) := by
  intro i
  have h : (L1118Lo i).toQ ≤ (L1118Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1118Hhi : ∀ i, ((L1118Cq i).toQ : ℝ) ≤ ((L1118Hi i).toQ : ℝ) := by
  intro i
  have h : (L1118Cq i).toQ ≤ (L1118Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1118Hwlo : ∀ i, ((L1118Cq i).toQ : ℝ) - ((L1118Lo i).toQ : ℝ) ≤ ((L1118Wq i).toQ : ℝ) := by
  intro i
  have h : (L1118Cq i).toQ - (L1118Lo i).toQ ≤ (L1118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1118Hwhi : ∀ i, ((L1118Hi i).toQ : ℝ) - ((L1118Cq i).toQ : ℝ) ≤ ((L1118Wq i).toQ : ℝ) := by
  intro i
  have h : (L1118Hi i).toQ - (L1118Cq i).toQ ≤ (L1118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1118Ctx : NLCtx L1118Cert :=
  mkCtx L1118Cert L1118Hlo L1118Hhi L1118Hwlo L1118Hwhi

/-- **The packed terminal accepts `L1118`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1118Term : pCheckTerm L1118W L1118Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1118TermPos : ∀ x ∈ L1118Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1118Ctx) L1118W_le L1118W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1118Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1118Shape pshapes_len)
    L1118Shape hpos hfoldPS L1118Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1118Bank {x : Fin 6 → ℝ} (hx : x ∈ L1118Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1118TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1119 -/

def L1119Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1119Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1119Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1119Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1119Cert : NLICert6 := mkRad2Cert L1119Lo L1119Hi L1119Cq L1119Wq

def L1119W : Fin 6 → PInt := rad2W L1119Cert

theorem L1119W_le : ∀ i, (L1119Cert.wq i).toQ ≤ (L1119W i).toQ := rad2W_le _

theorem L1119W_nonneg : ∀ i, 0 ≤ (L1119Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1119Wq i).toQ := by fin_cases i <;> norm_num [L1119Wq, QR.toQ]
  exact h

theorem L1119Shape : L1119Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1119Hlo : ∀ i, ((L1119Lo i).toQ : ℝ) ≤ ((L1119Cq i).toQ : ℝ) := by
  intro i
  have h : (L1119Lo i).toQ ≤ (L1119Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1119Hhi : ∀ i, ((L1119Cq i).toQ : ℝ) ≤ ((L1119Hi i).toQ : ℝ) := by
  intro i
  have h : (L1119Cq i).toQ ≤ (L1119Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1119Hwlo : ∀ i, ((L1119Cq i).toQ : ℝ) - ((L1119Lo i).toQ : ℝ) ≤ ((L1119Wq i).toQ : ℝ) := by
  intro i
  have h : (L1119Cq i).toQ - (L1119Lo i).toQ ≤ (L1119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1119Hwhi : ∀ i, ((L1119Hi i).toQ : ℝ) - ((L1119Cq i).toQ : ℝ) ≤ ((L1119Wq i).toQ : ℝ) := by
  intro i
  have h : (L1119Hi i).toQ - (L1119Cq i).toQ ≤ (L1119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1119Ctx : NLCtx L1119Cert :=
  mkCtx L1119Cert L1119Hlo L1119Hhi L1119Hwlo L1119Hwhi

/-- **The packed terminal accepts `L1119`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1119Term : pCheckTerm L1119W L1119Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1119TermPos : ∀ x ∈ L1119Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1119Ctx) L1119W_le L1119W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1119Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1119Shape pshapes_len)
    L1119Shape hpos hfoldPS L1119Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1119Bank {x : Fin 6 → ℝ} (hx : x ∈ L1119Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1119TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
