/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_073 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1168 -/

def L1168Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1168Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1168Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1168Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1168Cert : NLICert6 := mkRad2Cert L1168Lo L1168Hi L1168Cq L1168Wq

def L1168W : Fin 6 → PInt := rad2W L1168Cert

theorem L1168W_le : ∀ i, (L1168Cert.wq i).toQ ≤ (L1168W i).toQ := rad2W_le _

theorem L1168W_nonneg : ∀ i, 0 ≤ (L1168Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1168Wq i).toQ := by fin_cases i <;> norm_num [L1168Wq, QR.toQ]
  exact h

theorem L1168Shape : L1168Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1168Hlo : ∀ i, ((L1168Lo i).toQ : ℝ) ≤ ((L1168Cq i).toQ : ℝ) := by
  intro i
  have h : (L1168Lo i).toQ ≤ (L1168Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1168Hhi : ∀ i, ((L1168Cq i).toQ : ℝ) ≤ ((L1168Hi i).toQ : ℝ) := by
  intro i
  have h : (L1168Cq i).toQ ≤ (L1168Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1168Hwlo : ∀ i, ((L1168Cq i).toQ : ℝ) - ((L1168Lo i).toQ : ℝ) ≤ ((L1168Wq i).toQ : ℝ) := by
  intro i
  have h : (L1168Cq i).toQ - (L1168Lo i).toQ ≤ (L1168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1168Hwhi : ∀ i, ((L1168Hi i).toQ : ℝ) - ((L1168Cq i).toQ : ℝ) ≤ ((L1168Wq i).toQ : ℝ) := by
  intro i
  have h : (L1168Hi i).toQ - (L1168Cq i).toQ ≤ (L1168Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1168Ctx : NLCtx L1168Cert :=
  mkCtx L1168Cert L1168Hlo L1168Hhi L1168Hwlo L1168Hwhi

/-- **The packed terminal accepts `L1168`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1168Term : pCheckTerm L1168W L1168Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1168TermPos : ∀ x ∈ L1168Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1168Ctx) L1168W_le L1168W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1168Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1168Shape pshapes_len)
    L1168Shape hpos hfoldPS L1168Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1168Bank {x : Fin 6 → ℝ} (hx : x ∈ L1168Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1168TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1169 -/

def L1169Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1169Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1169Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1169Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1169Cert : NLICert6 := mkRad2Cert L1169Lo L1169Hi L1169Cq L1169Wq

def L1169W : Fin 6 → PInt := rad2W L1169Cert

theorem L1169W_le : ∀ i, (L1169Cert.wq i).toQ ≤ (L1169W i).toQ := rad2W_le _

theorem L1169W_nonneg : ∀ i, 0 ≤ (L1169Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1169Wq i).toQ := by fin_cases i <;> norm_num [L1169Wq, QR.toQ]
  exact h

theorem L1169Shape : L1169Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1169Hlo : ∀ i, ((L1169Lo i).toQ : ℝ) ≤ ((L1169Cq i).toQ : ℝ) := by
  intro i
  have h : (L1169Lo i).toQ ≤ (L1169Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1169Hhi : ∀ i, ((L1169Cq i).toQ : ℝ) ≤ ((L1169Hi i).toQ : ℝ) := by
  intro i
  have h : (L1169Cq i).toQ ≤ (L1169Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1169Hwlo : ∀ i, ((L1169Cq i).toQ : ℝ) - ((L1169Lo i).toQ : ℝ) ≤ ((L1169Wq i).toQ : ℝ) := by
  intro i
  have h : (L1169Cq i).toQ - (L1169Lo i).toQ ≤ (L1169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1169Hwhi : ∀ i, ((L1169Hi i).toQ : ℝ) - ((L1169Cq i).toQ : ℝ) ≤ ((L1169Wq i).toQ : ℝ) := by
  intro i
  have h : (L1169Hi i).toQ - (L1169Cq i).toQ ≤ (L1169Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1169Ctx : NLCtx L1169Cert :=
  mkCtx L1169Cert L1169Hlo L1169Hhi L1169Hwlo L1169Hwhi

/-- **The packed terminal accepts `L1169`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1169Term : pCheckTerm L1169W L1169Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1169TermPos : ∀ x ∈ L1169Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1169Ctx) L1169W_le L1169W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1169Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1169Shape pshapes_len)
    L1169Shape hpos hfoldPS L1169Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1169Bank {x : Fin 6 → ℝ} (hx : x ∈ L1169Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1169TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1170 -/

def L1170Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1170Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1170Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1170Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1170Cert : NLICert6 := mkRad2Cert L1170Lo L1170Hi L1170Cq L1170Wq

def L1170W : Fin 6 → PInt := rad2W L1170Cert

theorem L1170W_le : ∀ i, (L1170Cert.wq i).toQ ≤ (L1170W i).toQ := rad2W_le _

theorem L1170W_nonneg : ∀ i, 0 ≤ (L1170Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1170Wq i).toQ := by fin_cases i <;> norm_num [L1170Wq, QR.toQ]
  exact h

theorem L1170Shape : L1170Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1170Hlo : ∀ i, ((L1170Lo i).toQ : ℝ) ≤ ((L1170Cq i).toQ : ℝ) := by
  intro i
  have h : (L1170Lo i).toQ ≤ (L1170Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1170Hhi : ∀ i, ((L1170Cq i).toQ : ℝ) ≤ ((L1170Hi i).toQ : ℝ) := by
  intro i
  have h : (L1170Cq i).toQ ≤ (L1170Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1170Hwlo : ∀ i, ((L1170Cq i).toQ : ℝ) - ((L1170Lo i).toQ : ℝ) ≤ ((L1170Wq i).toQ : ℝ) := by
  intro i
  have h : (L1170Cq i).toQ - (L1170Lo i).toQ ≤ (L1170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1170Hwhi : ∀ i, ((L1170Hi i).toQ : ℝ) - ((L1170Cq i).toQ : ℝ) ≤ ((L1170Wq i).toQ : ℝ) := by
  intro i
  have h : (L1170Hi i).toQ - (L1170Cq i).toQ ≤ (L1170Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1170Ctx : NLCtx L1170Cert :=
  mkCtx L1170Cert L1170Hlo L1170Hhi L1170Hwlo L1170Hwhi

/-- **The packed terminal accepts `L1170`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1170Term : pCheckTerm L1170W L1170Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1170TermPos : ∀ x ∈ L1170Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1170Ctx) L1170W_le L1170W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1170Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1170Shape pshapes_len)
    L1170Shape hpos hfoldPS L1170Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1170Bank {x : Fin 6 → ℝ} (hx : x ∈ L1170Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1170TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1171 -/

def L1171Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1171Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1171Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1171Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1171Cert : NLICert6 := mkRad2Cert L1171Lo L1171Hi L1171Cq L1171Wq

def L1171W : Fin 6 → PInt := rad2W L1171Cert

theorem L1171W_le : ∀ i, (L1171Cert.wq i).toQ ≤ (L1171W i).toQ := rad2W_le _

theorem L1171W_nonneg : ∀ i, 0 ≤ (L1171Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1171Wq i).toQ := by fin_cases i <;> norm_num [L1171Wq, QR.toQ]
  exact h

theorem L1171Shape : L1171Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1171Hlo : ∀ i, ((L1171Lo i).toQ : ℝ) ≤ ((L1171Cq i).toQ : ℝ) := by
  intro i
  have h : (L1171Lo i).toQ ≤ (L1171Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1171Hhi : ∀ i, ((L1171Cq i).toQ : ℝ) ≤ ((L1171Hi i).toQ : ℝ) := by
  intro i
  have h : (L1171Cq i).toQ ≤ (L1171Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1171Hwlo : ∀ i, ((L1171Cq i).toQ : ℝ) - ((L1171Lo i).toQ : ℝ) ≤ ((L1171Wq i).toQ : ℝ) := by
  intro i
  have h : (L1171Cq i).toQ - (L1171Lo i).toQ ≤ (L1171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1171Hwhi : ∀ i, ((L1171Hi i).toQ : ℝ) - ((L1171Cq i).toQ : ℝ) ≤ ((L1171Wq i).toQ : ℝ) := by
  intro i
  have h : (L1171Hi i).toQ - (L1171Cq i).toQ ≤ (L1171Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1171Ctx : NLCtx L1171Cert :=
  mkCtx L1171Cert L1171Hlo L1171Hhi L1171Hwlo L1171Hwhi

/-- **The packed terminal accepts `L1171`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1171Term : pCheckTerm L1171W L1171Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1171TermPos : ∀ x ∈ L1171Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1171Ctx) L1171W_le L1171W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1171Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1171Shape pshapes_len)
    L1171Shape hpos hfoldPS L1171Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1171Bank {x : Fin 6 → ℝ} (hx : x ∈ L1171Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1171TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1172 -/

def L1172Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1172Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1172Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1172Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1172Cert : NLICert6 := mkRad2Cert L1172Lo L1172Hi L1172Cq L1172Wq

def L1172W : Fin 6 → PInt := rad2W L1172Cert

theorem L1172W_le : ∀ i, (L1172Cert.wq i).toQ ≤ (L1172W i).toQ := rad2W_le _

theorem L1172W_nonneg : ∀ i, 0 ≤ (L1172Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1172Wq i).toQ := by fin_cases i <;> norm_num [L1172Wq, QR.toQ]
  exact h

theorem L1172Shape : L1172Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1172Hlo : ∀ i, ((L1172Lo i).toQ : ℝ) ≤ ((L1172Cq i).toQ : ℝ) := by
  intro i
  have h : (L1172Lo i).toQ ≤ (L1172Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1172Hhi : ∀ i, ((L1172Cq i).toQ : ℝ) ≤ ((L1172Hi i).toQ : ℝ) := by
  intro i
  have h : (L1172Cq i).toQ ≤ (L1172Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1172Hwlo : ∀ i, ((L1172Cq i).toQ : ℝ) - ((L1172Lo i).toQ : ℝ) ≤ ((L1172Wq i).toQ : ℝ) := by
  intro i
  have h : (L1172Cq i).toQ - (L1172Lo i).toQ ≤ (L1172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1172Hwhi : ∀ i, ((L1172Hi i).toQ : ℝ) - ((L1172Cq i).toQ : ℝ) ≤ ((L1172Wq i).toQ : ℝ) := by
  intro i
  have h : (L1172Hi i).toQ - (L1172Cq i).toQ ≤ (L1172Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1172Ctx : NLCtx L1172Cert :=
  mkCtx L1172Cert L1172Hlo L1172Hhi L1172Hwlo L1172Hwhi

/-- **The packed terminal accepts `L1172`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1172Term : pCheckTerm L1172W L1172Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1172TermPos : ∀ x ∈ L1172Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1172Ctx) L1172W_le L1172W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1172Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1172Shape pshapes_len)
    L1172Shape hpos hfoldPS L1172Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1172Bank {x : Fin 6 → ℝ} (hx : x ∈ L1172Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1172TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1173 -/

def L1173Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1173Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1173Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1173Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1173Cert : NLICert6 := mkRad2Cert L1173Lo L1173Hi L1173Cq L1173Wq

def L1173W : Fin 6 → PInt := rad2W L1173Cert

theorem L1173W_le : ∀ i, (L1173Cert.wq i).toQ ≤ (L1173W i).toQ := rad2W_le _

theorem L1173W_nonneg : ∀ i, 0 ≤ (L1173Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1173Wq i).toQ := by fin_cases i <;> norm_num [L1173Wq, QR.toQ]
  exact h

theorem L1173Shape : L1173Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1173Hlo : ∀ i, ((L1173Lo i).toQ : ℝ) ≤ ((L1173Cq i).toQ : ℝ) := by
  intro i
  have h : (L1173Lo i).toQ ≤ (L1173Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1173Hhi : ∀ i, ((L1173Cq i).toQ : ℝ) ≤ ((L1173Hi i).toQ : ℝ) := by
  intro i
  have h : (L1173Cq i).toQ ≤ (L1173Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1173Hwlo : ∀ i, ((L1173Cq i).toQ : ℝ) - ((L1173Lo i).toQ : ℝ) ≤ ((L1173Wq i).toQ : ℝ) := by
  intro i
  have h : (L1173Cq i).toQ - (L1173Lo i).toQ ≤ (L1173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1173Hwhi : ∀ i, ((L1173Hi i).toQ : ℝ) - ((L1173Cq i).toQ : ℝ) ≤ ((L1173Wq i).toQ : ℝ) := by
  intro i
  have h : (L1173Hi i).toQ - (L1173Cq i).toQ ≤ (L1173Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1173Ctx : NLCtx L1173Cert :=
  mkCtx L1173Cert L1173Hlo L1173Hhi L1173Hwlo L1173Hwhi

/-- **The packed terminal accepts `L1173`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1173Term : pCheckTerm L1173W L1173Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1173TermPos : ∀ x ∈ L1173Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1173Ctx) L1173W_le L1173W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1173Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1173Shape pshapes_len)
    L1173Shape hpos hfoldPS L1173Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1173Bank {x : Fin 6 → ℝ} (hx : x ∈ L1173Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1173TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1174 -/

def L1174Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1174Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1174Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1174Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1174Cert : NLICert6 := mkRad2Cert L1174Lo L1174Hi L1174Cq L1174Wq

def L1174W : Fin 6 → PInt := rad2W L1174Cert

theorem L1174W_le : ∀ i, (L1174Cert.wq i).toQ ≤ (L1174W i).toQ := rad2W_le _

theorem L1174W_nonneg : ∀ i, 0 ≤ (L1174Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1174Wq i).toQ := by fin_cases i <;> norm_num [L1174Wq, QR.toQ]
  exact h

theorem L1174Shape : L1174Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1174Hlo : ∀ i, ((L1174Lo i).toQ : ℝ) ≤ ((L1174Cq i).toQ : ℝ) := by
  intro i
  have h : (L1174Lo i).toQ ≤ (L1174Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1174Hhi : ∀ i, ((L1174Cq i).toQ : ℝ) ≤ ((L1174Hi i).toQ : ℝ) := by
  intro i
  have h : (L1174Cq i).toQ ≤ (L1174Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1174Hwlo : ∀ i, ((L1174Cq i).toQ : ℝ) - ((L1174Lo i).toQ : ℝ) ≤ ((L1174Wq i).toQ : ℝ) := by
  intro i
  have h : (L1174Cq i).toQ - (L1174Lo i).toQ ≤ (L1174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1174Hwhi : ∀ i, ((L1174Hi i).toQ : ℝ) - ((L1174Cq i).toQ : ℝ) ≤ ((L1174Wq i).toQ : ℝ) := by
  intro i
  have h : (L1174Hi i).toQ - (L1174Cq i).toQ ≤ (L1174Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1174Ctx : NLCtx L1174Cert :=
  mkCtx L1174Cert L1174Hlo L1174Hhi L1174Hwlo L1174Hwhi

/-- **The packed terminal accepts `L1174`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1174Term : pCheckTerm L1174W L1174Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1174TermPos : ∀ x ∈ L1174Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1174Ctx) L1174W_le L1174W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1174Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1174Shape pshapes_len)
    L1174Shape hpos hfoldPS L1174Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1174Bank {x : Fin 6 → ℝ} (hx : x ∈ L1174Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1174TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1175 -/

def L1175Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1175Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1175Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1175Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1175Cert : NLICert6 := mkRad2Cert L1175Lo L1175Hi L1175Cq L1175Wq

def L1175W : Fin 6 → PInt := rad2W L1175Cert

theorem L1175W_le : ∀ i, (L1175Cert.wq i).toQ ≤ (L1175W i).toQ := rad2W_le _

theorem L1175W_nonneg : ∀ i, 0 ≤ (L1175Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1175Wq i).toQ := by fin_cases i <;> norm_num [L1175Wq, QR.toQ]
  exact h

theorem L1175Shape : L1175Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1175Hlo : ∀ i, ((L1175Lo i).toQ : ℝ) ≤ ((L1175Cq i).toQ : ℝ) := by
  intro i
  have h : (L1175Lo i).toQ ≤ (L1175Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1175Hhi : ∀ i, ((L1175Cq i).toQ : ℝ) ≤ ((L1175Hi i).toQ : ℝ) := by
  intro i
  have h : (L1175Cq i).toQ ≤ (L1175Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1175Hwlo : ∀ i, ((L1175Cq i).toQ : ℝ) - ((L1175Lo i).toQ : ℝ) ≤ ((L1175Wq i).toQ : ℝ) := by
  intro i
  have h : (L1175Cq i).toQ - (L1175Lo i).toQ ≤ (L1175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1175Hwhi : ∀ i, ((L1175Hi i).toQ : ℝ) - ((L1175Cq i).toQ : ℝ) ≤ ((L1175Wq i).toQ : ℝ) := by
  intro i
  have h : (L1175Hi i).toQ - (L1175Cq i).toQ ≤ (L1175Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1175Ctx : NLCtx L1175Cert :=
  mkCtx L1175Cert L1175Hlo L1175Hhi L1175Hwlo L1175Hwhi

/-- **The packed terminal accepts `L1175`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1175Term : pCheckTerm L1175W L1175Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1175TermPos : ∀ x ∈ L1175Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1175Ctx) L1175W_le L1175W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1175Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1175Shape pshapes_len)
    L1175Shape hpos hfoldPS L1175Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1175Bank {x : Fin 6 → ℝ} (hx : x ∈ L1175Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1175TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1176 -/

def L1176Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1176Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1176Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1176Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1176Cert : NLICert6 := mkRad2Cert L1176Lo L1176Hi L1176Cq L1176Wq

def L1176W : Fin 6 → PInt := rad2W L1176Cert

theorem L1176W_le : ∀ i, (L1176Cert.wq i).toQ ≤ (L1176W i).toQ := rad2W_le _

theorem L1176W_nonneg : ∀ i, 0 ≤ (L1176Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1176Wq i).toQ := by fin_cases i <;> norm_num [L1176Wq, QR.toQ]
  exact h

theorem L1176Shape : L1176Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1176Hlo : ∀ i, ((L1176Lo i).toQ : ℝ) ≤ ((L1176Cq i).toQ : ℝ) := by
  intro i
  have h : (L1176Lo i).toQ ≤ (L1176Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1176Hhi : ∀ i, ((L1176Cq i).toQ : ℝ) ≤ ((L1176Hi i).toQ : ℝ) := by
  intro i
  have h : (L1176Cq i).toQ ≤ (L1176Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1176Hwlo : ∀ i, ((L1176Cq i).toQ : ℝ) - ((L1176Lo i).toQ : ℝ) ≤ ((L1176Wq i).toQ : ℝ) := by
  intro i
  have h : (L1176Cq i).toQ - (L1176Lo i).toQ ≤ (L1176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1176Hwhi : ∀ i, ((L1176Hi i).toQ : ℝ) - ((L1176Cq i).toQ : ℝ) ≤ ((L1176Wq i).toQ : ℝ) := by
  intro i
  have h : (L1176Hi i).toQ - (L1176Cq i).toQ ≤ (L1176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1176Ctx : NLCtx L1176Cert :=
  mkCtx L1176Cert L1176Hlo L1176Hhi L1176Hwlo L1176Hwhi

/-- **The packed terminal accepts `L1176`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1176Term : pCheckTerm L1176W L1176Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1176TermPos : ∀ x ∈ L1176Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1176Ctx) L1176W_le L1176W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1176Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1176Shape pshapes_len)
    L1176Shape hpos hfoldPS L1176Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1176Bank {x : Fin 6 → ℝ} (hx : x ∈ L1176Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1176TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1177 -/

def L1177Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1177Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1177Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1177Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1177Cert : NLICert6 := mkRad2Cert L1177Lo L1177Hi L1177Cq L1177Wq

def L1177W : Fin 6 → PInt := rad2W L1177Cert

theorem L1177W_le : ∀ i, (L1177Cert.wq i).toQ ≤ (L1177W i).toQ := rad2W_le _

theorem L1177W_nonneg : ∀ i, 0 ≤ (L1177Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1177Wq i).toQ := by fin_cases i <;> norm_num [L1177Wq, QR.toQ]
  exact h

theorem L1177Shape : L1177Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1177Hlo : ∀ i, ((L1177Lo i).toQ : ℝ) ≤ ((L1177Cq i).toQ : ℝ) := by
  intro i
  have h : (L1177Lo i).toQ ≤ (L1177Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1177Hhi : ∀ i, ((L1177Cq i).toQ : ℝ) ≤ ((L1177Hi i).toQ : ℝ) := by
  intro i
  have h : (L1177Cq i).toQ ≤ (L1177Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1177Hwlo : ∀ i, ((L1177Cq i).toQ : ℝ) - ((L1177Lo i).toQ : ℝ) ≤ ((L1177Wq i).toQ : ℝ) := by
  intro i
  have h : (L1177Cq i).toQ - (L1177Lo i).toQ ≤ (L1177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1177Hwhi : ∀ i, ((L1177Hi i).toQ : ℝ) - ((L1177Cq i).toQ : ℝ) ≤ ((L1177Wq i).toQ : ℝ) := by
  intro i
  have h : (L1177Hi i).toQ - (L1177Cq i).toQ ≤ (L1177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1177Ctx : NLCtx L1177Cert :=
  mkCtx L1177Cert L1177Hlo L1177Hhi L1177Hwlo L1177Hwhi

/-- **The packed terminal accepts `L1177`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1177Term : pCheckTerm L1177W L1177Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1177TermPos : ∀ x ∈ L1177Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1177Ctx) L1177W_le L1177W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1177Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1177Shape pshapes_len)
    L1177Shape hpos hfoldPS L1177Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1177Bank {x : Fin 6 → ℝ} (hx : x ∈ L1177Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1177TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1178 -/

def L1178Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1178Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1178Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1178Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1178Cert : NLICert6 := mkRad2Cert L1178Lo L1178Hi L1178Cq L1178Wq

def L1178W : Fin 6 → PInt := rad2W L1178Cert

theorem L1178W_le : ∀ i, (L1178Cert.wq i).toQ ≤ (L1178W i).toQ := rad2W_le _

theorem L1178W_nonneg : ∀ i, 0 ≤ (L1178Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1178Wq i).toQ := by fin_cases i <;> norm_num [L1178Wq, QR.toQ]
  exact h

theorem L1178Shape : L1178Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1178Hlo : ∀ i, ((L1178Lo i).toQ : ℝ) ≤ ((L1178Cq i).toQ : ℝ) := by
  intro i
  have h : (L1178Lo i).toQ ≤ (L1178Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1178Hhi : ∀ i, ((L1178Cq i).toQ : ℝ) ≤ ((L1178Hi i).toQ : ℝ) := by
  intro i
  have h : (L1178Cq i).toQ ≤ (L1178Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1178Hwlo : ∀ i, ((L1178Cq i).toQ : ℝ) - ((L1178Lo i).toQ : ℝ) ≤ ((L1178Wq i).toQ : ℝ) := by
  intro i
  have h : (L1178Cq i).toQ - (L1178Lo i).toQ ≤ (L1178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1178Hwhi : ∀ i, ((L1178Hi i).toQ : ℝ) - ((L1178Cq i).toQ : ℝ) ≤ ((L1178Wq i).toQ : ℝ) := by
  intro i
  have h : (L1178Hi i).toQ - (L1178Cq i).toQ ≤ (L1178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1178Ctx : NLCtx L1178Cert :=
  mkCtx L1178Cert L1178Hlo L1178Hhi L1178Hwlo L1178Hwhi

/-- **The packed terminal accepts `L1178`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1178Term : pCheckTerm L1178W L1178Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1178TermPos : ∀ x ∈ L1178Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1178Ctx) L1178W_le L1178W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1178Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1178Shape pshapes_len)
    L1178Shape hpos hfoldPS L1178Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1178Bank {x : Fin 6 → ℝ} (hx : x ∈ L1178Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1178TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1179 -/

def L1179Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1179Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1179Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1179Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1179Cert : NLICert6 := mkRad2Cert L1179Lo L1179Hi L1179Cq L1179Wq

def L1179W : Fin 6 → PInt := rad2W L1179Cert

theorem L1179W_le : ∀ i, (L1179Cert.wq i).toQ ≤ (L1179W i).toQ := rad2W_le _

theorem L1179W_nonneg : ∀ i, 0 ≤ (L1179Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1179Wq i).toQ := by fin_cases i <;> norm_num [L1179Wq, QR.toQ]
  exact h

theorem L1179Shape : L1179Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1179Hlo : ∀ i, ((L1179Lo i).toQ : ℝ) ≤ ((L1179Cq i).toQ : ℝ) := by
  intro i
  have h : (L1179Lo i).toQ ≤ (L1179Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1179Hhi : ∀ i, ((L1179Cq i).toQ : ℝ) ≤ ((L1179Hi i).toQ : ℝ) := by
  intro i
  have h : (L1179Cq i).toQ ≤ (L1179Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1179Hwlo : ∀ i, ((L1179Cq i).toQ : ℝ) - ((L1179Lo i).toQ : ℝ) ≤ ((L1179Wq i).toQ : ℝ) := by
  intro i
  have h : (L1179Cq i).toQ - (L1179Lo i).toQ ≤ (L1179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1179Hwhi : ∀ i, ((L1179Hi i).toQ : ℝ) - ((L1179Cq i).toQ : ℝ) ≤ ((L1179Wq i).toQ : ℝ) := by
  intro i
  have h : (L1179Hi i).toQ - (L1179Cq i).toQ ≤ (L1179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1179Ctx : NLCtx L1179Cert :=
  mkCtx L1179Cert L1179Hlo L1179Hhi L1179Hwlo L1179Hwhi

/-- **The packed terminal accepts `L1179`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1179Term : pCheckTerm L1179W L1179Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1179TermPos : ∀ x ∈ L1179Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1179Ctx) L1179W_le L1179W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1179Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1179Shape pshapes_len)
    L1179Shape hpos hfoldPS L1179Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1179Bank {x : Fin 6 → ℝ} (hx : x ∈ L1179Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1179TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1180 -/

def L1180Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1180Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1180Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1180Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1180Cert : NLICert6 := mkRad2Cert L1180Lo L1180Hi L1180Cq L1180Wq

def L1180W : Fin 6 → PInt := rad2W L1180Cert

theorem L1180W_le : ∀ i, (L1180Cert.wq i).toQ ≤ (L1180W i).toQ := rad2W_le _

theorem L1180W_nonneg : ∀ i, 0 ≤ (L1180Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1180Wq i).toQ := by fin_cases i <;> norm_num [L1180Wq, QR.toQ]
  exact h

theorem L1180Shape : L1180Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1180Hlo : ∀ i, ((L1180Lo i).toQ : ℝ) ≤ ((L1180Cq i).toQ : ℝ) := by
  intro i
  have h : (L1180Lo i).toQ ≤ (L1180Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1180Hhi : ∀ i, ((L1180Cq i).toQ : ℝ) ≤ ((L1180Hi i).toQ : ℝ) := by
  intro i
  have h : (L1180Cq i).toQ ≤ (L1180Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1180Hwlo : ∀ i, ((L1180Cq i).toQ : ℝ) - ((L1180Lo i).toQ : ℝ) ≤ ((L1180Wq i).toQ : ℝ) := by
  intro i
  have h : (L1180Cq i).toQ - (L1180Lo i).toQ ≤ (L1180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1180Hwhi : ∀ i, ((L1180Hi i).toQ : ℝ) - ((L1180Cq i).toQ : ℝ) ≤ ((L1180Wq i).toQ : ℝ) := by
  intro i
  have h : (L1180Hi i).toQ - (L1180Cq i).toQ ≤ (L1180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1180Ctx : NLCtx L1180Cert :=
  mkCtx L1180Cert L1180Hlo L1180Hhi L1180Hwlo L1180Hwhi

/-- **The packed terminal accepts `L1180`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1180Term : pCheckTerm L1180W L1180Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1180TermPos : ∀ x ∈ L1180Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1180Ctx) L1180W_le L1180W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1180Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1180Shape pshapes_len)
    L1180Shape hpos hfoldPS L1180Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1180Bank {x : Fin 6 → ℝ} (hx : x ∈ L1180Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1180TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1181 -/

def L1181Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1181Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1181Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1181Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1181Cert : NLICert6 := mkRad2Cert L1181Lo L1181Hi L1181Cq L1181Wq

def L1181W : Fin 6 → PInt := rad2W L1181Cert

theorem L1181W_le : ∀ i, (L1181Cert.wq i).toQ ≤ (L1181W i).toQ := rad2W_le _

theorem L1181W_nonneg : ∀ i, 0 ≤ (L1181Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1181Wq i).toQ := by fin_cases i <;> norm_num [L1181Wq, QR.toQ]
  exact h

theorem L1181Shape : L1181Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1181Hlo : ∀ i, ((L1181Lo i).toQ : ℝ) ≤ ((L1181Cq i).toQ : ℝ) := by
  intro i
  have h : (L1181Lo i).toQ ≤ (L1181Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1181Hhi : ∀ i, ((L1181Cq i).toQ : ℝ) ≤ ((L1181Hi i).toQ : ℝ) := by
  intro i
  have h : (L1181Cq i).toQ ≤ (L1181Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1181Hwlo : ∀ i, ((L1181Cq i).toQ : ℝ) - ((L1181Lo i).toQ : ℝ) ≤ ((L1181Wq i).toQ : ℝ) := by
  intro i
  have h : (L1181Cq i).toQ - (L1181Lo i).toQ ≤ (L1181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1181Hwhi : ∀ i, ((L1181Hi i).toQ : ℝ) - ((L1181Cq i).toQ : ℝ) ≤ ((L1181Wq i).toQ : ℝ) := by
  intro i
  have h : (L1181Hi i).toQ - (L1181Cq i).toQ ≤ (L1181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1181Ctx : NLCtx L1181Cert :=
  mkCtx L1181Cert L1181Hlo L1181Hhi L1181Hwlo L1181Hwhi

/-- **The packed terminal accepts `L1181`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1181Term : pCheckTerm L1181W L1181Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1181TermPos : ∀ x ∈ L1181Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1181Ctx) L1181W_le L1181W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1181Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1181Shape pshapes_len)
    L1181Shape hpos hfoldPS L1181Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1181Bank {x : Fin 6 → ℝ} (hx : x ∈ L1181Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1181TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1182 -/

def L1182Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1182Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1182Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1182Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1182Cert : NLICert6 := mkRad2Cert L1182Lo L1182Hi L1182Cq L1182Wq

def L1182W : Fin 6 → PInt := rad2W L1182Cert

theorem L1182W_le : ∀ i, (L1182Cert.wq i).toQ ≤ (L1182W i).toQ := rad2W_le _

theorem L1182W_nonneg : ∀ i, 0 ≤ (L1182Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1182Wq i).toQ := by fin_cases i <;> norm_num [L1182Wq, QR.toQ]
  exact h

theorem L1182Shape : L1182Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1182Hlo : ∀ i, ((L1182Lo i).toQ : ℝ) ≤ ((L1182Cq i).toQ : ℝ) := by
  intro i
  have h : (L1182Lo i).toQ ≤ (L1182Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1182Hhi : ∀ i, ((L1182Cq i).toQ : ℝ) ≤ ((L1182Hi i).toQ : ℝ) := by
  intro i
  have h : (L1182Cq i).toQ ≤ (L1182Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1182Hwlo : ∀ i, ((L1182Cq i).toQ : ℝ) - ((L1182Lo i).toQ : ℝ) ≤ ((L1182Wq i).toQ : ℝ) := by
  intro i
  have h : (L1182Cq i).toQ - (L1182Lo i).toQ ≤ (L1182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1182Hwhi : ∀ i, ((L1182Hi i).toQ : ℝ) - ((L1182Cq i).toQ : ℝ) ≤ ((L1182Wq i).toQ : ℝ) := by
  intro i
  have h : (L1182Hi i).toQ - (L1182Cq i).toQ ≤ (L1182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1182Ctx : NLCtx L1182Cert :=
  mkCtx L1182Cert L1182Hlo L1182Hhi L1182Hwlo L1182Hwhi

/-- **The packed terminal accepts `L1182`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1182Term : pCheckTerm L1182W L1182Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1182TermPos : ∀ x ∈ L1182Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1182Ctx) L1182W_le L1182W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1182Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1182Shape pshapes_len)
    L1182Shape hpos hfoldPS L1182Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1182Bank {x : Fin 6 → ℝ} (hx : x ∈ L1182Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1182TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1183 -/

def L1183Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1183Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1183Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1183Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1183Cert : NLICert6 := mkRad2Cert L1183Lo L1183Hi L1183Cq L1183Wq

def L1183W : Fin 6 → PInt := rad2W L1183Cert

theorem L1183W_le : ∀ i, (L1183Cert.wq i).toQ ≤ (L1183W i).toQ := rad2W_le _

theorem L1183W_nonneg : ∀ i, 0 ≤ (L1183Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1183Wq i).toQ := by fin_cases i <;> norm_num [L1183Wq, QR.toQ]
  exact h

theorem L1183Shape : L1183Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1183Hlo : ∀ i, ((L1183Lo i).toQ : ℝ) ≤ ((L1183Cq i).toQ : ℝ) := by
  intro i
  have h : (L1183Lo i).toQ ≤ (L1183Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1183Hhi : ∀ i, ((L1183Cq i).toQ : ℝ) ≤ ((L1183Hi i).toQ : ℝ) := by
  intro i
  have h : (L1183Cq i).toQ ≤ (L1183Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1183Hwlo : ∀ i, ((L1183Cq i).toQ : ℝ) - ((L1183Lo i).toQ : ℝ) ≤ ((L1183Wq i).toQ : ℝ) := by
  intro i
  have h : (L1183Cq i).toQ - (L1183Lo i).toQ ≤ (L1183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1183Hwhi : ∀ i, ((L1183Hi i).toQ : ℝ) - ((L1183Cq i).toQ : ℝ) ≤ ((L1183Wq i).toQ : ℝ) := by
  intro i
  have h : (L1183Hi i).toQ - (L1183Cq i).toQ ≤ (L1183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1183Ctx : NLCtx L1183Cert :=
  mkCtx L1183Cert L1183Hlo L1183Hhi L1183Hwlo L1183Hwhi

/-- **The packed terminal accepts `L1183`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1183Term : pCheckTerm L1183W L1183Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1183TermPos : ∀ x ∈ L1183Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1183Ctx) L1183W_le L1183W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1183Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1183Shape pshapes_len)
    L1183Shape hpos hfoldPS L1183Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1183Bank {x : Fin 6 → ℝ} (hx : x ∈ L1183Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1183TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
