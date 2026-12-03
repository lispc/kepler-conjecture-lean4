/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_194 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3104 -/

def L3104Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3104Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3104Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3104Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3104Cert : NLICert6 := mkRad2Cert L3104Lo L3104Hi L3104Cq L3104Wq

def L3104W : Fin 6 → PInt := rad2W L3104Cert

theorem L3104W_le : ∀ i, (L3104Cert.wq i).toQ ≤ (L3104W i).toQ := rad2W_le _

theorem L3104W_nonneg : ∀ i, 0 ≤ (L3104Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3104Wq i).toQ := by fin_cases i <;> norm_num [L3104Wq, QR.toQ]
  exact h

theorem L3104Shape : L3104Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3104Hlo : ∀ i, ((L3104Lo i).toQ : ℝ) ≤ ((L3104Cq i).toQ : ℝ) := by
  intro i
  have h : (L3104Lo i).toQ ≤ (L3104Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3104Hhi : ∀ i, ((L3104Cq i).toQ : ℝ) ≤ ((L3104Hi i).toQ : ℝ) := by
  intro i
  have h : (L3104Cq i).toQ ≤ (L3104Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3104Hwlo : ∀ i, ((L3104Cq i).toQ : ℝ) - ((L3104Lo i).toQ : ℝ) ≤ ((L3104Wq i).toQ : ℝ) := by
  intro i
  have h : (L3104Cq i).toQ - (L3104Lo i).toQ ≤ (L3104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3104Hwhi : ∀ i, ((L3104Hi i).toQ : ℝ) - ((L3104Cq i).toQ : ℝ) ≤ ((L3104Wq i).toQ : ℝ) := by
  intro i
  have h : (L3104Hi i).toQ - (L3104Cq i).toQ ≤ (L3104Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3104Ctx : NLCtx L3104Cert :=
  mkCtx L3104Cert L3104Hlo L3104Hhi L3104Hwlo L3104Hwhi

/-- **The packed terminal accepts `L3104`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3104Term : pCheckTerm L3104W L3104Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3104TermPos : ∀ x ∈ L3104Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3104Ctx) L3104W_le L3104W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3104Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3104Shape pshapes_len)
    L3104Shape hpos hfoldPS L3104Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3104Bank {x : Fin 6 → ℝ} (hx : x ∈ L3104Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3104TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3105 -/

def L3105Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3105Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3105Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3105Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3105Cert : NLICert6 := mkRad2Cert L3105Lo L3105Hi L3105Cq L3105Wq

def L3105W : Fin 6 → PInt := rad2W L3105Cert

theorem L3105W_le : ∀ i, (L3105Cert.wq i).toQ ≤ (L3105W i).toQ := rad2W_le _

theorem L3105W_nonneg : ∀ i, 0 ≤ (L3105Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3105Wq i).toQ := by fin_cases i <;> norm_num [L3105Wq, QR.toQ]
  exact h

theorem L3105Shape : L3105Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3105Hlo : ∀ i, ((L3105Lo i).toQ : ℝ) ≤ ((L3105Cq i).toQ : ℝ) := by
  intro i
  have h : (L3105Lo i).toQ ≤ (L3105Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3105Hhi : ∀ i, ((L3105Cq i).toQ : ℝ) ≤ ((L3105Hi i).toQ : ℝ) := by
  intro i
  have h : (L3105Cq i).toQ ≤ (L3105Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3105Hwlo : ∀ i, ((L3105Cq i).toQ : ℝ) - ((L3105Lo i).toQ : ℝ) ≤ ((L3105Wq i).toQ : ℝ) := by
  intro i
  have h : (L3105Cq i).toQ - (L3105Lo i).toQ ≤ (L3105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3105Hwhi : ∀ i, ((L3105Hi i).toQ : ℝ) - ((L3105Cq i).toQ : ℝ) ≤ ((L3105Wq i).toQ : ℝ) := by
  intro i
  have h : (L3105Hi i).toQ - (L3105Cq i).toQ ≤ (L3105Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3105Ctx : NLCtx L3105Cert :=
  mkCtx L3105Cert L3105Hlo L3105Hhi L3105Hwlo L3105Hwhi

/-- **The packed terminal accepts `L3105`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3105Term : pCheckTerm L3105W L3105Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3105TermPos : ∀ x ∈ L3105Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3105Ctx) L3105W_le L3105W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3105Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3105Shape pshapes_len)
    L3105Shape hpos hfoldPS L3105Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3105Bank {x : Fin 6 → ℝ} (hx : x ∈ L3105Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3105TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3106 -/

def L3106Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3106Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3106Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3106Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3106Cert : NLICert6 := mkRad2Cert L3106Lo L3106Hi L3106Cq L3106Wq

def L3106W : Fin 6 → PInt := rad2W L3106Cert

theorem L3106W_le : ∀ i, (L3106Cert.wq i).toQ ≤ (L3106W i).toQ := rad2W_le _

theorem L3106W_nonneg : ∀ i, 0 ≤ (L3106Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3106Wq i).toQ := by fin_cases i <;> norm_num [L3106Wq, QR.toQ]
  exact h

theorem L3106Shape : L3106Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3106Hlo : ∀ i, ((L3106Lo i).toQ : ℝ) ≤ ((L3106Cq i).toQ : ℝ) := by
  intro i
  have h : (L3106Lo i).toQ ≤ (L3106Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3106Hhi : ∀ i, ((L3106Cq i).toQ : ℝ) ≤ ((L3106Hi i).toQ : ℝ) := by
  intro i
  have h : (L3106Cq i).toQ ≤ (L3106Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3106Hwlo : ∀ i, ((L3106Cq i).toQ : ℝ) - ((L3106Lo i).toQ : ℝ) ≤ ((L3106Wq i).toQ : ℝ) := by
  intro i
  have h : (L3106Cq i).toQ - (L3106Lo i).toQ ≤ (L3106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3106Hwhi : ∀ i, ((L3106Hi i).toQ : ℝ) - ((L3106Cq i).toQ : ℝ) ≤ ((L3106Wq i).toQ : ℝ) := by
  intro i
  have h : (L3106Hi i).toQ - (L3106Cq i).toQ ≤ (L3106Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3106Ctx : NLCtx L3106Cert :=
  mkCtx L3106Cert L3106Hlo L3106Hhi L3106Hwlo L3106Hwhi

/-- **The packed terminal accepts `L3106`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3106Term : pCheckTerm L3106W L3106Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3106TermPos : ∀ x ∈ L3106Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3106Ctx) L3106W_le L3106W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3106Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3106Shape pshapes_len)
    L3106Shape hpos hfoldPS L3106Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3106Bank {x : Fin 6 → ℝ} (hx : x ∈ L3106Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3106TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3107 -/

def L3107Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3107Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3107Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3107Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3107Cert : NLICert6 := mkRad2Cert L3107Lo L3107Hi L3107Cq L3107Wq

def L3107W : Fin 6 → PInt := rad2W L3107Cert

theorem L3107W_le : ∀ i, (L3107Cert.wq i).toQ ≤ (L3107W i).toQ := rad2W_le _

theorem L3107W_nonneg : ∀ i, 0 ≤ (L3107Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3107Wq i).toQ := by fin_cases i <;> norm_num [L3107Wq, QR.toQ]
  exact h

theorem L3107Shape : L3107Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3107Hlo : ∀ i, ((L3107Lo i).toQ : ℝ) ≤ ((L3107Cq i).toQ : ℝ) := by
  intro i
  have h : (L3107Lo i).toQ ≤ (L3107Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3107Hhi : ∀ i, ((L3107Cq i).toQ : ℝ) ≤ ((L3107Hi i).toQ : ℝ) := by
  intro i
  have h : (L3107Cq i).toQ ≤ (L3107Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3107Hwlo : ∀ i, ((L3107Cq i).toQ : ℝ) - ((L3107Lo i).toQ : ℝ) ≤ ((L3107Wq i).toQ : ℝ) := by
  intro i
  have h : (L3107Cq i).toQ - (L3107Lo i).toQ ≤ (L3107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3107Hwhi : ∀ i, ((L3107Hi i).toQ : ℝ) - ((L3107Cq i).toQ : ℝ) ≤ ((L3107Wq i).toQ : ℝ) := by
  intro i
  have h : (L3107Hi i).toQ - (L3107Cq i).toQ ≤ (L3107Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3107Ctx : NLCtx L3107Cert :=
  mkCtx L3107Cert L3107Hlo L3107Hhi L3107Hwlo L3107Hwhi

/-- **The packed terminal accepts `L3107`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3107Term : pCheckTerm L3107W L3107Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3107TermPos : ∀ x ∈ L3107Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3107Ctx) L3107W_le L3107W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3107Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3107Shape pshapes_len)
    L3107Shape hpos hfoldPS L3107Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3107Bank {x : Fin 6 → ℝ} (hx : x ∈ L3107Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3107TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3108 -/

def L3108Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3108Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3108Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3108Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3108Cert : NLICert6 := mkRad2Cert L3108Lo L3108Hi L3108Cq L3108Wq

def L3108W : Fin 6 → PInt := rad2W L3108Cert

theorem L3108W_le : ∀ i, (L3108Cert.wq i).toQ ≤ (L3108W i).toQ := rad2W_le _

theorem L3108W_nonneg : ∀ i, 0 ≤ (L3108Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3108Wq i).toQ := by fin_cases i <;> norm_num [L3108Wq, QR.toQ]
  exact h

theorem L3108Shape : L3108Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3108Hlo : ∀ i, ((L3108Lo i).toQ : ℝ) ≤ ((L3108Cq i).toQ : ℝ) := by
  intro i
  have h : (L3108Lo i).toQ ≤ (L3108Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3108Hhi : ∀ i, ((L3108Cq i).toQ : ℝ) ≤ ((L3108Hi i).toQ : ℝ) := by
  intro i
  have h : (L3108Cq i).toQ ≤ (L3108Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3108Hwlo : ∀ i, ((L3108Cq i).toQ : ℝ) - ((L3108Lo i).toQ : ℝ) ≤ ((L3108Wq i).toQ : ℝ) := by
  intro i
  have h : (L3108Cq i).toQ - (L3108Lo i).toQ ≤ (L3108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3108Hwhi : ∀ i, ((L3108Hi i).toQ : ℝ) - ((L3108Cq i).toQ : ℝ) ≤ ((L3108Wq i).toQ : ℝ) := by
  intro i
  have h : (L3108Hi i).toQ - (L3108Cq i).toQ ≤ (L3108Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3108Ctx : NLCtx L3108Cert :=
  mkCtx L3108Cert L3108Hlo L3108Hhi L3108Hwlo L3108Hwhi

/-- **The packed terminal accepts `L3108`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3108Term : pCheckTerm L3108W L3108Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3108TermPos : ∀ x ∈ L3108Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3108Ctx) L3108W_le L3108W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3108Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3108Shape pshapes_len)
    L3108Shape hpos hfoldPS L3108Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3108Bank {x : Fin 6 → ℝ} (hx : x ∈ L3108Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3108TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3109 -/

def L3109Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3109Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3109Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3109Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3109Cert : NLICert6 := mkRad2Cert L3109Lo L3109Hi L3109Cq L3109Wq

def L3109W : Fin 6 → PInt := rad2W L3109Cert

theorem L3109W_le : ∀ i, (L3109Cert.wq i).toQ ≤ (L3109W i).toQ := rad2W_le _

theorem L3109W_nonneg : ∀ i, 0 ≤ (L3109Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3109Wq i).toQ := by fin_cases i <;> norm_num [L3109Wq, QR.toQ]
  exact h

theorem L3109Shape : L3109Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3109Hlo : ∀ i, ((L3109Lo i).toQ : ℝ) ≤ ((L3109Cq i).toQ : ℝ) := by
  intro i
  have h : (L3109Lo i).toQ ≤ (L3109Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3109Hhi : ∀ i, ((L3109Cq i).toQ : ℝ) ≤ ((L3109Hi i).toQ : ℝ) := by
  intro i
  have h : (L3109Cq i).toQ ≤ (L3109Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3109Hwlo : ∀ i, ((L3109Cq i).toQ : ℝ) - ((L3109Lo i).toQ : ℝ) ≤ ((L3109Wq i).toQ : ℝ) := by
  intro i
  have h : (L3109Cq i).toQ - (L3109Lo i).toQ ≤ (L3109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3109Hwhi : ∀ i, ((L3109Hi i).toQ : ℝ) - ((L3109Cq i).toQ : ℝ) ≤ ((L3109Wq i).toQ : ℝ) := by
  intro i
  have h : (L3109Hi i).toQ - (L3109Cq i).toQ ≤ (L3109Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3109Ctx : NLCtx L3109Cert :=
  mkCtx L3109Cert L3109Hlo L3109Hhi L3109Hwlo L3109Hwhi

/-- **The packed terminal accepts `L3109`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3109Term : pCheckTerm L3109W L3109Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3109TermPos : ∀ x ∈ L3109Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3109Ctx) L3109W_le L3109W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3109Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3109Shape pshapes_len)
    L3109Shape hpos hfoldPS L3109Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3109Bank {x : Fin 6 → ℝ} (hx : x ∈ L3109Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3109TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3110 -/

def L3110Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3110Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3110Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3110Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3110Cert : NLICert6 := mkRad2Cert L3110Lo L3110Hi L3110Cq L3110Wq

def L3110W : Fin 6 → PInt := rad2W L3110Cert

theorem L3110W_le : ∀ i, (L3110Cert.wq i).toQ ≤ (L3110W i).toQ := rad2W_le _

theorem L3110W_nonneg : ∀ i, 0 ≤ (L3110Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3110Wq i).toQ := by fin_cases i <;> norm_num [L3110Wq, QR.toQ]
  exact h

theorem L3110Shape : L3110Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3110Hlo : ∀ i, ((L3110Lo i).toQ : ℝ) ≤ ((L3110Cq i).toQ : ℝ) := by
  intro i
  have h : (L3110Lo i).toQ ≤ (L3110Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3110Hhi : ∀ i, ((L3110Cq i).toQ : ℝ) ≤ ((L3110Hi i).toQ : ℝ) := by
  intro i
  have h : (L3110Cq i).toQ ≤ (L3110Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3110Hwlo : ∀ i, ((L3110Cq i).toQ : ℝ) - ((L3110Lo i).toQ : ℝ) ≤ ((L3110Wq i).toQ : ℝ) := by
  intro i
  have h : (L3110Cq i).toQ - (L3110Lo i).toQ ≤ (L3110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3110Hwhi : ∀ i, ((L3110Hi i).toQ : ℝ) - ((L3110Cq i).toQ : ℝ) ≤ ((L3110Wq i).toQ : ℝ) := by
  intro i
  have h : (L3110Hi i).toQ - (L3110Cq i).toQ ≤ (L3110Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3110Ctx : NLCtx L3110Cert :=
  mkCtx L3110Cert L3110Hlo L3110Hhi L3110Hwlo L3110Hwhi

/-- **The packed terminal accepts `L3110`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3110Term : pCheckTerm L3110W L3110Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3110TermPos : ∀ x ∈ L3110Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3110Ctx) L3110W_le L3110W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3110Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3110Shape pshapes_len)
    L3110Shape hpos hfoldPS L3110Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3110Bank {x : Fin 6 → ℝ} (hx : x ∈ L3110Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3110TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3111 -/

def L3111Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3111Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3111Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3111Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3111Cert : NLICert6 := mkRad2Cert L3111Lo L3111Hi L3111Cq L3111Wq

def L3111W : Fin 6 → PInt := rad2W L3111Cert

theorem L3111W_le : ∀ i, (L3111Cert.wq i).toQ ≤ (L3111W i).toQ := rad2W_le _

theorem L3111W_nonneg : ∀ i, 0 ≤ (L3111Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3111Wq i).toQ := by fin_cases i <;> norm_num [L3111Wq, QR.toQ]
  exact h

theorem L3111Shape : L3111Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3111Hlo : ∀ i, ((L3111Lo i).toQ : ℝ) ≤ ((L3111Cq i).toQ : ℝ) := by
  intro i
  have h : (L3111Lo i).toQ ≤ (L3111Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3111Hhi : ∀ i, ((L3111Cq i).toQ : ℝ) ≤ ((L3111Hi i).toQ : ℝ) := by
  intro i
  have h : (L3111Cq i).toQ ≤ (L3111Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3111Hwlo : ∀ i, ((L3111Cq i).toQ : ℝ) - ((L3111Lo i).toQ : ℝ) ≤ ((L3111Wq i).toQ : ℝ) := by
  intro i
  have h : (L3111Cq i).toQ - (L3111Lo i).toQ ≤ (L3111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3111Hwhi : ∀ i, ((L3111Hi i).toQ : ℝ) - ((L3111Cq i).toQ : ℝ) ≤ ((L3111Wq i).toQ : ℝ) := by
  intro i
  have h : (L3111Hi i).toQ - (L3111Cq i).toQ ≤ (L3111Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3111Ctx : NLCtx L3111Cert :=
  mkCtx L3111Cert L3111Hlo L3111Hhi L3111Hwlo L3111Hwhi

/-- **The packed terminal accepts `L3111`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3111Term : pCheckTerm L3111W L3111Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3111TermPos : ∀ x ∈ L3111Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3111Ctx) L3111W_le L3111W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3111Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3111Shape pshapes_len)
    L3111Shape hpos hfoldPS L3111Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3111Bank {x : Fin 6 → ℝ} (hx : x ∈ L3111Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3111TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3112 -/

def L3112Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3112Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3112Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3112Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3112Cert : NLICert6 := mkRad2Cert L3112Lo L3112Hi L3112Cq L3112Wq

def L3112W : Fin 6 → PInt := rad2W L3112Cert

theorem L3112W_le : ∀ i, (L3112Cert.wq i).toQ ≤ (L3112W i).toQ := rad2W_le _

theorem L3112W_nonneg : ∀ i, 0 ≤ (L3112Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3112Wq i).toQ := by fin_cases i <;> norm_num [L3112Wq, QR.toQ]
  exact h

theorem L3112Shape : L3112Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3112Hlo : ∀ i, ((L3112Lo i).toQ : ℝ) ≤ ((L3112Cq i).toQ : ℝ) := by
  intro i
  have h : (L3112Lo i).toQ ≤ (L3112Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3112Hhi : ∀ i, ((L3112Cq i).toQ : ℝ) ≤ ((L3112Hi i).toQ : ℝ) := by
  intro i
  have h : (L3112Cq i).toQ ≤ (L3112Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3112Hwlo : ∀ i, ((L3112Cq i).toQ : ℝ) - ((L3112Lo i).toQ : ℝ) ≤ ((L3112Wq i).toQ : ℝ) := by
  intro i
  have h : (L3112Cq i).toQ - (L3112Lo i).toQ ≤ (L3112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3112Hwhi : ∀ i, ((L3112Hi i).toQ : ℝ) - ((L3112Cq i).toQ : ℝ) ≤ ((L3112Wq i).toQ : ℝ) := by
  intro i
  have h : (L3112Hi i).toQ - (L3112Cq i).toQ ≤ (L3112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3112Ctx : NLCtx L3112Cert :=
  mkCtx L3112Cert L3112Hlo L3112Hhi L3112Hwlo L3112Hwhi

/-- **The packed terminal accepts `L3112`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3112Term : pCheckTerm L3112W L3112Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3112TermPos : ∀ x ∈ L3112Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3112Ctx) L3112W_le L3112W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3112Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3112Shape pshapes_len)
    L3112Shape hpos hfoldPS L3112Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3112Bank {x : Fin 6 → ℝ} (hx : x ∈ L3112Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3112TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3113 -/

def L3113Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3113Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3113Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3113Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3113Cert : NLICert6 := mkRad2Cert L3113Lo L3113Hi L3113Cq L3113Wq

def L3113W : Fin 6 → PInt := rad2W L3113Cert

theorem L3113W_le : ∀ i, (L3113Cert.wq i).toQ ≤ (L3113W i).toQ := rad2W_le _

theorem L3113W_nonneg : ∀ i, 0 ≤ (L3113Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3113Wq i).toQ := by fin_cases i <;> norm_num [L3113Wq, QR.toQ]
  exact h

theorem L3113Shape : L3113Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3113Hlo : ∀ i, ((L3113Lo i).toQ : ℝ) ≤ ((L3113Cq i).toQ : ℝ) := by
  intro i
  have h : (L3113Lo i).toQ ≤ (L3113Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3113Hhi : ∀ i, ((L3113Cq i).toQ : ℝ) ≤ ((L3113Hi i).toQ : ℝ) := by
  intro i
  have h : (L3113Cq i).toQ ≤ (L3113Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3113Hwlo : ∀ i, ((L3113Cq i).toQ : ℝ) - ((L3113Lo i).toQ : ℝ) ≤ ((L3113Wq i).toQ : ℝ) := by
  intro i
  have h : (L3113Cq i).toQ - (L3113Lo i).toQ ≤ (L3113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3113Hwhi : ∀ i, ((L3113Hi i).toQ : ℝ) - ((L3113Cq i).toQ : ℝ) ≤ ((L3113Wq i).toQ : ℝ) := by
  intro i
  have h : (L3113Hi i).toQ - (L3113Cq i).toQ ≤ (L3113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3113Ctx : NLCtx L3113Cert :=
  mkCtx L3113Cert L3113Hlo L3113Hhi L3113Hwlo L3113Hwhi

/-- **The packed terminal accepts `L3113`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3113Term : pCheckTerm L3113W L3113Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3113TermPos : ∀ x ∈ L3113Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3113Ctx) L3113W_le L3113W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3113Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3113Shape pshapes_len)
    L3113Shape hpos hfoldPS L3113Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3113Bank {x : Fin 6 → ℝ} (hx : x ∈ L3113Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3113TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3114 -/

def L3114Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3114Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3114Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3114Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3114Cert : NLICert6 := mkRad2Cert L3114Lo L3114Hi L3114Cq L3114Wq

def L3114W : Fin 6 → PInt := rad2W L3114Cert

theorem L3114W_le : ∀ i, (L3114Cert.wq i).toQ ≤ (L3114W i).toQ := rad2W_le _

theorem L3114W_nonneg : ∀ i, 0 ≤ (L3114Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3114Wq i).toQ := by fin_cases i <;> norm_num [L3114Wq, QR.toQ]
  exact h

theorem L3114Shape : L3114Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3114Hlo : ∀ i, ((L3114Lo i).toQ : ℝ) ≤ ((L3114Cq i).toQ : ℝ) := by
  intro i
  have h : (L3114Lo i).toQ ≤ (L3114Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3114Hhi : ∀ i, ((L3114Cq i).toQ : ℝ) ≤ ((L3114Hi i).toQ : ℝ) := by
  intro i
  have h : (L3114Cq i).toQ ≤ (L3114Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3114Hwlo : ∀ i, ((L3114Cq i).toQ : ℝ) - ((L3114Lo i).toQ : ℝ) ≤ ((L3114Wq i).toQ : ℝ) := by
  intro i
  have h : (L3114Cq i).toQ - (L3114Lo i).toQ ≤ (L3114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3114Hwhi : ∀ i, ((L3114Hi i).toQ : ℝ) - ((L3114Cq i).toQ : ℝ) ≤ ((L3114Wq i).toQ : ℝ) := by
  intro i
  have h : (L3114Hi i).toQ - (L3114Cq i).toQ ≤ (L3114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3114Ctx : NLCtx L3114Cert :=
  mkCtx L3114Cert L3114Hlo L3114Hhi L3114Hwlo L3114Hwhi

/-- **The packed terminal accepts `L3114`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3114Term : pCheckTerm L3114W L3114Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3114TermPos : ∀ x ∈ L3114Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3114Ctx) L3114W_le L3114W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3114Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3114Shape pshapes_len)
    L3114Shape hpos hfoldPS L3114Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3114Bank {x : Fin 6 → ℝ} (hx : x ∈ L3114Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3114TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3115 -/

def L3115Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3115Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3115Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3115Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3115Cert : NLICert6 := mkRad2Cert L3115Lo L3115Hi L3115Cq L3115Wq

def L3115W : Fin 6 → PInt := rad2W L3115Cert

theorem L3115W_le : ∀ i, (L3115Cert.wq i).toQ ≤ (L3115W i).toQ := rad2W_le _

theorem L3115W_nonneg : ∀ i, 0 ≤ (L3115Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3115Wq i).toQ := by fin_cases i <;> norm_num [L3115Wq, QR.toQ]
  exact h

theorem L3115Shape : L3115Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3115Hlo : ∀ i, ((L3115Lo i).toQ : ℝ) ≤ ((L3115Cq i).toQ : ℝ) := by
  intro i
  have h : (L3115Lo i).toQ ≤ (L3115Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3115Hhi : ∀ i, ((L3115Cq i).toQ : ℝ) ≤ ((L3115Hi i).toQ : ℝ) := by
  intro i
  have h : (L3115Cq i).toQ ≤ (L3115Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3115Hwlo : ∀ i, ((L3115Cq i).toQ : ℝ) - ((L3115Lo i).toQ : ℝ) ≤ ((L3115Wq i).toQ : ℝ) := by
  intro i
  have h : (L3115Cq i).toQ - (L3115Lo i).toQ ≤ (L3115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3115Hwhi : ∀ i, ((L3115Hi i).toQ : ℝ) - ((L3115Cq i).toQ : ℝ) ≤ ((L3115Wq i).toQ : ℝ) := by
  intro i
  have h : (L3115Hi i).toQ - (L3115Cq i).toQ ≤ (L3115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3115Ctx : NLCtx L3115Cert :=
  mkCtx L3115Cert L3115Hlo L3115Hhi L3115Hwlo L3115Hwhi

/-- **The packed terminal accepts `L3115`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3115Term : pCheckTerm L3115W L3115Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3115TermPos : ∀ x ∈ L3115Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3115Ctx) L3115W_le L3115W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3115Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3115Shape pshapes_len)
    L3115Shape hpos hfoldPS L3115Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3115Bank {x : Fin 6 → ℝ} (hx : x ∈ L3115Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3115TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3116 -/

def L3116Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3116Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3116Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3116Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3116Cert : NLICert6 := mkRad2Cert L3116Lo L3116Hi L3116Cq L3116Wq

def L3116W : Fin 6 → PInt := rad2W L3116Cert

theorem L3116W_le : ∀ i, (L3116Cert.wq i).toQ ≤ (L3116W i).toQ := rad2W_le _

theorem L3116W_nonneg : ∀ i, 0 ≤ (L3116Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3116Wq i).toQ := by fin_cases i <;> norm_num [L3116Wq, QR.toQ]
  exact h

theorem L3116Shape : L3116Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3116Hlo : ∀ i, ((L3116Lo i).toQ : ℝ) ≤ ((L3116Cq i).toQ : ℝ) := by
  intro i
  have h : (L3116Lo i).toQ ≤ (L3116Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3116Hhi : ∀ i, ((L3116Cq i).toQ : ℝ) ≤ ((L3116Hi i).toQ : ℝ) := by
  intro i
  have h : (L3116Cq i).toQ ≤ (L3116Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3116Hwlo : ∀ i, ((L3116Cq i).toQ : ℝ) - ((L3116Lo i).toQ : ℝ) ≤ ((L3116Wq i).toQ : ℝ) := by
  intro i
  have h : (L3116Cq i).toQ - (L3116Lo i).toQ ≤ (L3116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3116Hwhi : ∀ i, ((L3116Hi i).toQ : ℝ) - ((L3116Cq i).toQ : ℝ) ≤ ((L3116Wq i).toQ : ℝ) := by
  intro i
  have h : (L3116Hi i).toQ - (L3116Cq i).toQ ≤ (L3116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3116Ctx : NLCtx L3116Cert :=
  mkCtx L3116Cert L3116Hlo L3116Hhi L3116Hwlo L3116Hwhi

/-- **The packed terminal accepts `L3116`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3116Term : pCheckTerm L3116W L3116Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3116TermPos : ∀ x ∈ L3116Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3116Ctx) L3116W_le L3116W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3116Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3116Shape pshapes_len)
    L3116Shape hpos hfoldPS L3116Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3116Bank {x : Fin 6 → ℝ} (hx : x ∈ L3116Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3116TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3117 -/

def L3117Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3117Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3117Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3117Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3117Cert : NLICert6 := mkRad2Cert L3117Lo L3117Hi L3117Cq L3117Wq

def L3117W : Fin 6 → PInt := rad2W L3117Cert

theorem L3117W_le : ∀ i, (L3117Cert.wq i).toQ ≤ (L3117W i).toQ := rad2W_le _

theorem L3117W_nonneg : ∀ i, 0 ≤ (L3117Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3117Wq i).toQ := by fin_cases i <;> norm_num [L3117Wq, QR.toQ]
  exact h

theorem L3117Shape : L3117Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3117Hlo : ∀ i, ((L3117Lo i).toQ : ℝ) ≤ ((L3117Cq i).toQ : ℝ) := by
  intro i
  have h : (L3117Lo i).toQ ≤ (L3117Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3117Hhi : ∀ i, ((L3117Cq i).toQ : ℝ) ≤ ((L3117Hi i).toQ : ℝ) := by
  intro i
  have h : (L3117Cq i).toQ ≤ (L3117Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3117Hwlo : ∀ i, ((L3117Cq i).toQ : ℝ) - ((L3117Lo i).toQ : ℝ) ≤ ((L3117Wq i).toQ : ℝ) := by
  intro i
  have h : (L3117Cq i).toQ - (L3117Lo i).toQ ≤ (L3117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3117Hwhi : ∀ i, ((L3117Hi i).toQ : ℝ) - ((L3117Cq i).toQ : ℝ) ≤ ((L3117Wq i).toQ : ℝ) := by
  intro i
  have h : (L3117Hi i).toQ - (L3117Cq i).toQ ≤ (L3117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3117Ctx : NLCtx L3117Cert :=
  mkCtx L3117Cert L3117Hlo L3117Hhi L3117Hwlo L3117Hwhi

/-- **The packed terminal accepts `L3117`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3117Term : pCheckTerm L3117W L3117Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3117TermPos : ∀ x ∈ L3117Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3117Ctx) L3117W_le L3117W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3117Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3117Shape pshapes_len)
    L3117Shape hpos hfoldPS L3117Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3117Bank {x : Fin 6 → ℝ} (hx : x ∈ L3117Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3117TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3118 -/

def L3118Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3118Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3118Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3118Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3118Cert : NLICert6 := mkRad2Cert L3118Lo L3118Hi L3118Cq L3118Wq

def L3118W : Fin 6 → PInt := rad2W L3118Cert

theorem L3118W_le : ∀ i, (L3118Cert.wq i).toQ ≤ (L3118W i).toQ := rad2W_le _

theorem L3118W_nonneg : ∀ i, 0 ≤ (L3118Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3118Wq i).toQ := by fin_cases i <;> norm_num [L3118Wq, QR.toQ]
  exact h

theorem L3118Shape : L3118Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3118Hlo : ∀ i, ((L3118Lo i).toQ : ℝ) ≤ ((L3118Cq i).toQ : ℝ) := by
  intro i
  have h : (L3118Lo i).toQ ≤ (L3118Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3118Hhi : ∀ i, ((L3118Cq i).toQ : ℝ) ≤ ((L3118Hi i).toQ : ℝ) := by
  intro i
  have h : (L3118Cq i).toQ ≤ (L3118Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3118Hwlo : ∀ i, ((L3118Cq i).toQ : ℝ) - ((L3118Lo i).toQ : ℝ) ≤ ((L3118Wq i).toQ : ℝ) := by
  intro i
  have h : (L3118Cq i).toQ - (L3118Lo i).toQ ≤ (L3118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3118Hwhi : ∀ i, ((L3118Hi i).toQ : ℝ) - ((L3118Cq i).toQ : ℝ) ≤ ((L3118Wq i).toQ : ℝ) := by
  intro i
  have h : (L3118Hi i).toQ - (L3118Cq i).toQ ≤ (L3118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3118Ctx : NLCtx L3118Cert :=
  mkCtx L3118Cert L3118Hlo L3118Hhi L3118Hwlo L3118Hwhi

/-- **The packed terminal accepts `L3118`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3118Term : pCheckTerm L3118W L3118Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3118TermPos : ∀ x ∈ L3118Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3118Ctx) L3118W_le L3118W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3118Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3118Shape pshapes_len)
    L3118Shape hpos hfoldPS L3118Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3118Bank {x : Fin 6 → ℝ} (hx : x ∈ L3118Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3118TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3119 -/

def L3119Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3119Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3119Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3119Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3119Cert : NLICert6 := mkRad2Cert L3119Lo L3119Hi L3119Cq L3119Wq

def L3119W : Fin 6 → PInt := rad2W L3119Cert

theorem L3119W_le : ∀ i, (L3119Cert.wq i).toQ ≤ (L3119W i).toQ := rad2W_le _

theorem L3119W_nonneg : ∀ i, 0 ≤ (L3119Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3119Wq i).toQ := by fin_cases i <;> norm_num [L3119Wq, QR.toQ]
  exact h

theorem L3119Shape : L3119Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3119Hlo : ∀ i, ((L3119Lo i).toQ : ℝ) ≤ ((L3119Cq i).toQ : ℝ) := by
  intro i
  have h : (L3119Lo i).toQ ≤ (L3119Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3119Hhi : ∀ i, ((L3119Cq i).toQ : ℝ) ≤ ((L3119Hi i).toQ : ℝ) := by
  intro i
  have h : (L3119Cq i).toQ ≤ (L3119Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3119Hwlo : ∀ i, ((L3119Cq i).toQ : ℝ) - ((L3119Lo i).toQ : ℝ) ≤ ((L3119Wq i).toQ : ℝ) := by
  intro i
  have h : (L3119Cq i).toQ - (L3119Lo i).toQ ≤ (L3119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3119Hwhi : ∀ i, ((L3119Hi i).toQ : ℝ) - ((L3119Cq i).toQ : ℝ) ≤ ((L3119Wq i).toQ : ℝ) := by
  intro i
  have h : (L3119Hi i).toQ - (L3119Cq i).toQ ≤ (L3119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3119Ctx : NLCtx L3119Cert :=
  mkCtx L3119Cert L3119Hlo L3119Hhi L3119Hwlo L3119Hwhi

/-- **The packed terminal accepts `L3119`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3119Term : pCheckTerm L3119W L3119Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3119TermPos : ∀ x ∈ L3119Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3119Ctx) L3119W_le L3119W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3119Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3119Shape pshapes_len)
    L3119Shape hpos hfoldPS L3119Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3119Bank {x : Fin 6 → ℝ} (hx : x ∈ L3119Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3119TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
