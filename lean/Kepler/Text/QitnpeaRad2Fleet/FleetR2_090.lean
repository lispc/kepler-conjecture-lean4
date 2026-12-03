/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_090 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1440 -/

def L1440Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1440Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1440Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1440Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1440Cert : NLICert6 := mkRad2Cert L1440Lo L1440Hi L1440Cq L1440Wq

def L1440W : Fin 6 → PInt := rad2W L1440Cert

theorem L1440W_le : ∀ i, (L1440Cert.wq i).toQ ≤ (L1440W i).toQ := rad2W_le _

theorem L1440W_nonneg : ∀ i, 0 ≤ (L1440Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1440Wq i).toQ := by fin_cases i <;> norm_num [L1440Wq, QR.toQ]
  exact h

theorem L1440Shape : L1440Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1440Hlo : ∀ i, ((L1440Lo i).toQ : ℝ) ≤ ((L1440Cq i).toQ : ℝ) := by
  intro i
  have h : (L1440Lo i).toQ ≤ (L1440Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1440Hhi : ∀ i, ((L1440Cq i).toQ : ℝ) ≤ ((L1440Hi i).toQ : ℝ) := by
  intro i
  have h : (L1440Cq i).toQ ≤ (L1440Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1440Hwlo : ∀ i, ((L1440Cq i).toQ : ℝ) - ((L1440Lo i).toQ : ℝ) ≤ ((L1440Wq i).toQ : ℝ) := by
  intro i
  have h : (L1440Cq i).toQ - (L1440Lo i).toQ ≤ (L1440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1440Hwhi : ∀ i, ((L1440Hi i).toQ : ℝ) - ((L1440Cq i).toQ : ℝ) ≤ ((L1440Wq i).toQ : ℝ) := by
  intro i
  have h : (L1440Hi i).toQ - (L1440Cq i).toQ ≤ (L1440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1440Ctx : NLCtx L1440Cert :=
  mkCtx L1440Cert L1440Hlo L1440Hhi L1440Hwlo L1440Hwhi

/-- **The packed terminal accepts `L1440`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1440Term : pCheckTerm L1440W L1440Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1440TermPos : ∀ x ∈ L1440Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1440Ctx) L1440W_le L1440W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1440Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1440Shape pshapes_len)
    L1440Shape hpos hfoldPS L1440Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1440Bank {x : Fin 6 → ℝ} (hx : x ∈ L1440Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1440TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1441 -/

def L1441Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1441Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1441Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1441Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1441Cert : NLICert6 := mkRad2Cert L1441Lo L1441Hi L1441Cq L1441Wq

def L1441W : Fin 6 → PInt := rad2W L1441Cert

theorem L1441W_le : ∀ i, (L1441Cert.wq i).toQ ≤ (L1441W i).toQ := rad2W_le _

theorem L1441W_nonneg : ∀ i, 0 ≤ (L1441Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1441Wq i).toQ := by fin_cases i <;> norm_num [L1441Wq, QR.toQ]
  exact h

theorem L1441Shape : L1441Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1441Hlo : ∀ i, ((L1441Lo i).toQ : ℝ) ≤ ((L1441Cq i).toQ : ℝ) := by
  intro i
  have h : (L1441Lo i).toQ ≤ (L1441Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1441Hhi : ∀ i, ((L1441Cq i).toQ : ℝ) ≤ ((L1441Hi i).toQ : ℝ) := by
  intro i
  have h : (L1441Cq i).toQ ≤ (L1441Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1441Hwlo : ∀ i, ((L1441Cq i).toQ : ℝ) - ((L1441Lo i).toQ : ℝ) ≤ ((L1441Wq i).toQ : ℝ) := by
  intro i
  have h : (L1441Cq i).toQ - (L1441Lo i).toQ ≤ (L1441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1441Hwhi : ∀ i, ((L1441Hi i).toQ : ℝ) - ((L1441Cq i).toQ : ℝ) ≤ ((L1441Wq i).toQ : ℝ) := by
  intro i
  have h : (L1441Hi i).toQ - (L1441Cq i).toQ ≤ (L1441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1441Ctx : NLCtx L1441Cert :=
  mkCtx L1441Cert L1441Hlo L1441Hhi L1441Hwlo L1441Hwhi

/-- **The packed terminal accepts `L1441`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1441Term : pCheckTerm L1441W L1441Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1441TermPos : ∀ x ∈ L1441Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1441Ctx) L1441W_le L1441W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1441Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1441Shape pshapes_len)
    L1441Shape hpos hfoldPS L1441Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1441Bank {x : Fin 6 → ℝ} (hx : x ∈ L1441Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1441TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1442 -/

def L1442Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1442Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1442Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1442Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1442Cert : NLICert6 := mkRad2Cert L1442Lo L1442Hi L1442Cq L1442Wq

def L1442W : Fin 6 → PInt := rad2W L1442Cert

theorem L1442W_le : ∀ i, (L1442Cert.wq i).toQ ≤ (L1442W i).toQ := rad2W_le _

theorem L1442W_nonneg : ∀ i, 0 ≤ (L1442Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1442Wq i).toQ := by fin_cases i <;> norm_num [L1442Wq, QR.toQ]
  exact h

theorem L1442Shape : L1442Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1442Hlo : ∀ i, ((L1442Lo i).toQ : ℝ) ≤ ((L1442Cq i).toQ : ℝ) := by
  intro i
  have h : (L1442Lo i).toQ ≤ (L1442Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1442Hhi : ∀ i, ((L1442Cq i).toQ : ℝ) ≤ ((L1442Hi i).toQ : ℝ) := by
  intro i
  have h : (L1442Cq i).toQ ≤ (L1442Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1442Hwlo : ∀ i, ((L1442Cq i).toQ : ℝ) - ((L1442Lo i).toQ : ℝ) ≤ ((L1442Wq i).toQ : ℝ) := by
  intro i
  have h : (L1442Cq i).toQ - (L1442Lo i).toQ ≤ (L1442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1442Hwhi : ∀ i, ((L1442Hi i).toQ : ℝ) - ((L1442Cq i).toQ : ℝ) ≤ ((L1442Wq i).toQ : ℝ) := by
  intro i
  have h : (L1442Hi i).toQ - (L1442Cq i).toQ ≤ (L1442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1442Ctx : NLCtx L1442Cert :=
  mkCtx L1442Cert L1442Hlo L1442Hhi L1442Hwlo L1442Hwhi

/-- **The packed terminal accepts `L1442`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1442Term : pCheckTerm L1442W L1442Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1442TermPos : ∀ x ∈ L1442Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1442Ctx) L1442W_le L1442W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1442Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1442Shape pshapes_len)
    L1442Shape hpos hfoldPS L1442Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1442Bank {x : Fin 6 → ℝ} (hx : x ∈ L1442Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1442TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1443 -/

def L1443Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1443Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1443Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1443Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1443Cert : NLICert6 := mkRad2Cert L1443Lo L1443Hi L1443Cq L1443Wq

def L1443W : Fin 6 → PInt := rad2W L1443Cert

theorem L1443W_le : ∀ i, (L1443Cert.wq i).toQ ≤ (L1443W i).toQ := rad2W_le _

theorem L1443W_nonneg : ∀ i, 0 ≤ (L1443Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1443Wq i).toQ := by fin_cases i <;> norm_num [L1443Wq, QR.toQ]
  exact h

theorem L1443Shape : L1443Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1443Hlo : ∀ i, ((L1443Lo i).toQ : ℝ) ≤ ((L1443Cq i).toQ : ℝ) := by
  intro i
  have h : (L1443Lo i).toQ ≤ (L1443Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1443Hhi : ∀ i, ((L1443Cq i).toQ : ℝ) ≤ ((L1443Hi i).toQ : ℝ) := by
  intro i
  have h : (L1443Cq i).toQ ≤ (L1443Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1443Hwlo : ∀ i, ((L1443Cq i).toQ : ℝ) - ((L1443Lo i).toQ : ℝ) ≤ ((L1443Wq i).toQ : ℝ) := by
  intro i
  have h : (L1443Cq i).toQ - (L1443Lo i).toQ ≤ (L1443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1443Hwhi : ∀ i, ((L1443Hi i).toQ : ℝ) - ((L1443Cq i).toQ : ℝ) ≤ ((L1443Wq i).toQ : ℝ) := by
  intro i
  have h : (L1443Hi i).toQ - (L1443Cq i).toQ ≤ (L1443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1443Ctx : NLCtx L1443Cert :=
  mkCtx L1443Cert L1443Hlo L1443Hhi L1443Hwlo L1443Hwhi

/-- **The packed terminal accepts `L1443`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1443Term : pCheckTerm L1443W L1443Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1443TermPos : ∀ x ∈ L1443Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1443Ctx) L1443W_le L1443W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1443Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1443Shape pshapes_len)
    L1443Shape hpos hfoldPS L1443Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1443Bank {x : Fin 6 → ℝ} (hx : x ∈ L1443Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1443TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1444 -/

def L1444Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1444Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1444Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1444Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1444Cert : NLICert6 := mkRad2Cert L1444Lo L1444Hi L1444Cq L1444Wq

def L1444W : Fin 6 → PInt := rad2W L1444Cert

theorem L1444W_le : ∀ i, (L1444Cert.wq i).toQ ≤ (L1444W i).toQ := rad2W_le _

theorem L1444W_nonneg : ∀ i, 0 ≤ (L1444Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1444Wq i).toQ := by fin_cases i <;> norm_num [L1444Wq, QR.toQ]
  exact h

theorem L1444Shape : L1444Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1444Hlo : ∀ i, ((L1444Lo i).toQ : ℝ) ≤ ((L1444Cq i).toQ : ℝ) := by
  intro i
  have h : (L1444Lo i).toQ ≤ (L1444Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1444Hhi : ∀ i, ((L1444Cq i).toQ : ℝ) ≤ ((L1444Hi i).toQ : ℝ) := by
  intro i
  have h : (L1444Cq i).toQ ≤ (L1444Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1444Hwlo : ∀ i, ((L1444Cq i).toQ : ℝ) - ((L1444Lo i).toQ : ℝ) ≤ ((L1444Wq i).toQ : ℝ) := by
  intro i
  have h : (L1444Cq i).toQ - (L1444Lo i).toQ ≤ (L1444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1444Hwhi : ∀ i, ((L1444Hi i).toQ : ℝ) - ((L1444Cq i).toQ : ℝ) ≤ ((L1444Wq i).toQ : ℝ) := by
  intro i
  have h : (L1444Hi i).toQ - (L1444Cq i).toQ ≤ (L1444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1444Ctx : NLCtx L1444Cert :=
  mkCtx L1444Cert L1444Hlo L1444Hhi L1444Hwlo L1444Hwhi

/-- **The packed terminal accepts `L1444`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1444Term : pCheckTerm L1444W L1444Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1444TermPos : ∀ x ∈ L1444Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1444Ctx) L1444W_le L1444W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1444Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1444Shape pshapes_len)
    L1444Shape hpos hfoldPS L1444Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1444Bank {x : Fin 6 → ℝ} (hx : x ∈ L1444Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1444TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1445 -/

def L1445Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1445Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1445Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1445Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1445Cert : NLICert6 := mkRad2Cert L1445Lo L1445Hi L1445Cq L1445Wq

def L1445W : Fin 6 → PInt := rad2W L1445Cert

theorem L1445W_le : ∀ i, (L1445Cert.wq i).toQ ≤ (L1445W i).toQ := rad2W_le _

theorem L1445W_nonneg : ∀ i, 0 ≤ (L1445Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1445Wq i).toQ := by fin_cases i <;> norm_num [L1445Wq, QR.toQ]
  exact h

theorem L1445Shape : L1445Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1445Hlo : ∀ i, ((L1445Lo i).toQ : ℝ) ≤ ((L1445Cq i).toQ : ℝ) := by
  intro i
  have h : (L1445Lo i).toQ ≤ (L1445Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1445Hhi : ∀ i, ((L1445Cq i).toQ : ℝ) ≤ ((L1445Hi i).toQ : ℝ) := by
  intro i
  have h : (L1445Cq i).toQ ≤ (L1445Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1445Hwlo : ∀ i, ((L1445Cq i).toQ : ℝ) - ((L1445Lo i).toQ : ℝ) ≤ ((L1445Wq i).toQ : ℝ) := by
  intro i
  have h : (L1445Cq i).toQ - (L1445Lo i).toQ ≤ (L1445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1445Hwhi : ∀ i, ((L1445Hi i).toQ : ℝ) - ((L1445Cq i).toQ : ℝ) ≤ ((L1445Wq i).toQ : ℝ) := by
  intro i
  have h : (L1445Hi i).toQ - (L1445Cq i).toQ ≤ (L1445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1445Ctx : NLCtx L1445Cert :=
  mkCtx L1445Cert L1445Hlo L1445Hhi L1445Hwlo L1445Hwhi

/-- **The packed terminal accepts `L1445`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1445Term : pCheckTerm L1445W L1445Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1445TermPos : ∀ x ∈ L1445Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1445Ctx) L1445W_le L1445W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1445Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1445Shape pshapes_len)
    L1445Shape hpos hfoldPS L1445Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1445Bank {x : Fin 6 → ℝ} (hx : x ∈ L1445Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1445TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1446 -/

def L1446Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1446Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1446Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1446Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1446Cert : NLICert6 := mkRad2Cert L1446Lo L1446Hi L1446Cq L1446Wq

def L1446W : Fin 6 → PInt := rad2W L1446Cert

theorem L1446W_le : ∀ i, (L1446Cert.wq i).toQ ≤ (L1446W i).toQ := rad2W_le _

theorem L1446W_nonneg : ∀ i, 0 ≤ (L1446Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1446Wq i).toQ := by fin_cases i <;> norm_num [L1446Wq, QR.toQ]
  exact h

theorem L1446Shape : L1446Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1446Hlo : ∀ i, ((L1446Lo i).toQ : ℝ) ≤ ((L1446Cq i).toQ : ℝ) := by
  intro i
  have h : (L1446Lo i).toQ ≤ (L1446Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1446Hhi : ∀ i, ((L1446Cq i).toQ : ℝ) ≤ ((L1446Hi i).toQ : ℝ) := by
  intro i
  have h : (L1446Cq i).toQ ≤ (L1446Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1446Hwlo : ∀ i, ((L1446Cq i).toQ : ℝ) - ((L1446Lo i).toQ : ℝ) ≤ ((L1446Wq i).toQ : ℝ) := by
  intro i
  have h : (L1446Cq i).toQ - (L1446Lo i).toQ ≤ (L1446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1446Hwhi : ∀ i, ((L1446Hi i).toQ : ℝ) - ((L1446Cq i).toQ : ℝ) ≤ ((L1446Wq i).toQ : ℝ) := by
  intro i
  have h : (L1446Hi i).toQ - (L1446Cq i).toQ ≤ (L1446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1446Ctx : NLCtx L1446Cert :=
  mkCtx L1446Cert L1446Hlo L1446Hhi L1446Hwlo L1446Hwhi

/-- **The packed terminal accepts `L1446`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1446Term : pCheckTerm L1446W L1446Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1446TermPos : ∀ x ∈ L1446Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1446Ctx) L1446W_le L1446W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1446Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1446Shape pshapes_len)
    L1446Shape hpos hfoldPS L1446Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1446Bank {x : Fin 6 → ℝ} (hx : x ∈ L1446Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1446TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1447 -/

def L1447Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1447Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1447Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1447Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1447Cert : NLICert6 := mkRad2Cert L1447Lo L1447Hi L1447Cq L1447Wq

def L1447W : Fin 6 → PInt := rad2W L1447Cert

theorem L1447W_le : ∀ i, (L1447Cert.wq i).toQ ≤ (L1447W i).toQ := rad2W_le _

theorem L1447W_nonneg : ∀ i, 0 ≤ (L1447Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1447Wq i).toQ := by fin_cases i <;> norm_num [L1447Wq, QR.toQ]
  exact h

theorem L1447Shape : L1447Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1447Hlo : ∀ i, ((L1447Lo i).toQ : ℝ) ≤ ((L1447Cq i).toQ : ℝ) := by
  intro i
  have h : (L1447Lo i).toQ ≤ (L1447Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1447Hhi : ∀ i, ((L1447Cq i).toQ : ℝ) ≤ ((L1447Hi i).toQ : ℝ) := by
  intro i
  have h : (L1447Cq i).toQ ≤ (L1447Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1447Hwlo : ∀ i, ((L1447Cq i).toQ : ℝ) - ((L1447Lo i).toQ : ℝ) ≤ ((L1447Wq i).toQ : ℝ) := by
  intro i
  have h : (L1447Cq i).toQ - (L1447Lo i).toQ ≤ (L1447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1447Hwhi : ∀ i, ((L1447Hi i).toQ : ℝ) - ((L1447Cq i).toQ : ℝ) ≤ ((L1447Wq i).toQ : ℝ) := by
  intro i
  have h : (L1447Hi i).toQ - (L1447Cq i).toQ ≤ (L1447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1447Ctx : NLCtx L1447Cert :=
  mkCtx L1447Cert L1447Hlo L1447Hhi L1447Hwlo L1447Hwhi

/-- **The packed terminal accepts `L1447`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1447Term : pCheckTerm L1447W L1447Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1447TermPos : ∀ x ∈ L1447Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1447Ctx) L1447W_le L1447W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1447Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1447Shape pshapes_len)
    L1447Shape hpos hfoldPS L1447Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1447Bank {x : Fin 6 → ℝ} (hx : x ∈ L1447Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1447TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1448 -/

def L1448Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1448Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1448Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1448Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1448Cert : NLICert6 := mkRad2Cert L1448Lo L1448Hi L1448Cq L1448Wq

def L1448W : Fin 6 → PInt := rad2W L1448Cert

theorem L1448W_le : ∀ i, (L1448Cert.wq i).toQ ≤ (L1448W i).toQ := rad2W_le _

theorem L1448W_nonneg : ∀ i, 0 ≤ (L1448Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1448Wq i).toQ := by fin_cases i <;> norm_num [L1448Wq, QR.toQ]
  exact h

theorem L1448Shape : L1448Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1448Hlo : ∀ i, ((L1448Lo i).toQ : ℝ) ≤ ((L1448Cq i).toQ : ℝ) := by
  intro i
  have h : (L1448Lo i).toQ ≤ (L1448Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1448Hhi : ∀ i, ((L1448Cq i).toQ : ℝ) ≤ ((L1448Hi i).toQ : ℝ) := by
  intro i
  have h : (L1448Cq i).toQ ≤ (L1448Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1448Hwlo : ∀ i, ((L1448Cq i).toQ : ℝ) - ((L1448Lo i).toQ : ℝ) ≤ ((L1448Wq i).toQ : ℝ) := by
  intro i
  have h : (L1448Cq i).toQ - (L1448Lo i).toQ ≤ (L1448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1448Hwhi : ∀ i, ((L1448Hi i).toQ : ℝ) - ((L1448Cq i).toQ : ℝ) ≤ ((L1448Wq i).toQ : ℝ) := by
  intro i
  have h : (L1448Hi i).toQ - (L1448Cq i).toQ ≤ (L1448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1448Ctx : NLCtx L1448Cert :=
  mkCtx L1448Cert L1448Hlo L1448Hhi L1448Hwlo L1448Hwhi

/-- **The packed terminal accepts `L1448`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1448Term : pCheckTerm L1448W L1448Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1448TermPos : ∀ x ∈ L1448Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1448Ctx) L1448W_le L1448W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1448Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1448Shape pshapes_len)
    L1448Shape hpos hfoldPS L1448Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1448Bank {x : Fin 6 → ℝ} (hx : x ∈ L1448Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1448TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1449 -/

def L1449Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1449Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1449Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1449Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1449Cert : NLICert6 := mkRad2Cert L1449Lo L1449Hi L1449Cq L1449Wq

def L1449W : Fin 6 → PInt := rad2W L1449Cert

theorem L1449W_le : ∀ i, (L1449Cert.wq i).toQ ≤ (L1449W i).toQ := rad2W_le _

theorem L1449W_nonneg : ∀ i, 0 ≤ (L1449Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1449Wq i).toQ := by fin_cases i <;> norm_num [L1449Wq, QR.toQ]
  exact h

theorem L1449Shape : L1449Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1449Hlo : ∀ i, ((L1449Lo i).toQ : ℝ) ≤ ((L1449Cq i).toQ : ℝ) := by
  intro i
  have h : (L1449Lo i).toQ ≤ (L1449Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1449Hhi : ∀ i, ((L1449Cq i).toQ : ℝ) ≤ ((L1449Hi i).toQ : ℝ) := by
  intro i
  have h : (L1449Cq i).toQ ≤ (L1449Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1449Hwlo : ∀ i, ((L1449Cq i).toQ : ℝ) - ((L1449Lo i).toQ : ℝ) ≤ ((L1449Wq i).toQ : ℝ) := by
  intro i
  have h : (L1449Cq i).toQ - (L1449Lo i).toQ ≤ (L1449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1449Hwhi : ∀ i, ((L1449Hi i).toQ : ℝ) - ((L1449Cq i).toQ : ℝ) ≤ ((L1449Wq i).toQ : ℝ) := by
  intro i
  have h : (L1449Hi i).toQ - (L1449Cq i).toQ ≤ (L1449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1449Ctx : NLCtx L1449Cert :=
  mkCtx L1449Cert L1449Hlo L1449Hhi L1449Hwlo L1449Hwhi

/-- **The packed terminal accepts `L1449`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1449Term : pCheckTerm L1449W L1449Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1449TermPos : ∀ x ∈ L1449Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1449Ctx) L1449W_le L1449W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1449Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1449Shape pshapes_len)
    L1449Shape hpos hfoldPS L1449Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1449Bank {x : Fin 6 → ℝ} (hx : x ∈ L1449Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1449TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1450 -/

def L1450Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1450Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1450Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1450Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1450Cert : NLICert6 := mkRad2Cert L1450Lo L1450Hi L1450Cq L1450Wq

def L1450W : Fin 6 → PInt := rad2W L1450Cert

theorem L1450W_le : ∀ i, (L1450Cert.wq i).toQ ≤ (L1450W i).toQ := rad2W_le _

theorem L1450W_nonneg : ∀ i, 0 ≤ (L1450Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1450Wq i).toQ := by fin_cases i <;> norm_num [L1450Wq, QR.toQ]
  exact h

theorem L1450Shape : L1450Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1450Hlo : ∀ i, ((L1450Lo i).toQ : ℝ) ≤ ((L1450Cq i).toQ : ℝ) := by
  intro i
  have h : (L1450Lo i).toQ ≤ (L1450Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1450Hhi : ∀ i, ((L1450Cq i).toQ : ℝ) ≤ ((L1450Hi i).toQ : ℝ) := by
  intro i
  have h : (L1450Cq i).toQ ≤ (L1450Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1450Hwlo : ∀ i, ((L1450Cq i).toQ : ℝ) - ((L1450Lo i).toQ : ℝ) ≤ ((L1450Wq i).toQ : ℝ) := by
  intro i
  have h : (L1450Cq i).toQ - (L1450Lo i).toQ ≤ (L1450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1450Hwhi : ∀ i, ((L1450Hi i).toQ : ℝ) - ((L1450Cq i).toQ : ℝ) ≤ ((L1450Wq i).toQ : ℝ) := by
  intro i
  have h : (L1450Hi i).toQ - (L1450Cq i).toQ ≤ (L1450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1450Ctx : NLCtx L1450Cert :=
  mkCtx L1450Cert L1450Hlo L1450Hhi L1450Hwlo L1450Hwhi

/-- **The packed terminal accepts `L1450`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1450Term : pCheckTerm L1450W L1450Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1450TermPos : ∀ x ∈ L1450Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1450Ctx) L1450W_le L1450W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1450Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1450Shape pshapes_len)
    L1450Shape hpos hfoldPS L1450Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1450Bank {x : Fin 6 → ℝ} (hx : x ∈ L1450Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1450TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1451 -/

def L1451Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1451Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L1451Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(426073 : Int), 199999⟩]
def L1451Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1451Cert : NLICert6 := mkRad2Cert L1451Lo L1451Hi L1451Cq L1451Wq

def L1451W : Fin 6 → PInt := rad2W L1451Cert

theorem L1451W_le : ∀ i, (L1451Cert.wq i).toQ ≤ (L1451W i).toQ := rad2W_le _

theorem L1451W_nonneg : ∀ i, 0 ≤ (L1451Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1451Wq i).toQ := by fin_cases i <;> norm_num [L1451Wq, QR.toQ]
  exact h

theorem L1451Shape : L1451Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1451Hlo : ∀ i, ((L1451Lo i).toQ : ℝ) ≤ ((L1451Cq i).toQ : ℝ) := by
  intro i
  have h : (L1451Lo i).toQ ≤ (L1451Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1451Hhi : ∀ i, ((L1451Cq i).toQ : ℝ) ≤ ((L1451Hi i).toQ : ℝ) := by
  intro i
  have h : (L1451Cq i).toQ ≤ (L1451Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1451Hwlo : ∀ i, ((L1451Cq i).toQ : ℝ) - ((L1451Lo i).toQ : ℝ) ≤ ((L1451Wq i).toQ : ℝ) := by
  intro i
  have h : (L1451Cq i).toQ - (L1451Lo i).toQ ≤ (L1451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1451Hwhi : ∀ i, ((L1451Hi i).toQ : ℝ) - ((L1451Cq i).toQ : ℝ) ≤ ((L1451Wq i).toQ : ℝ) := by
  intro i
  have h : (L1451Hi i).toQ - (L1451Cq i).toQ ≤ (L1451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1451Ctx : NLCtx L1451Cert :=
  mkCtx L1451Cert L1451Hlo L1451Hhi L1451Hwlo L1451Hwhi

/-- **The packed terminal accepts `L1451`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1451Term : pCheckTerm L1451W L1451Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1451TermPos : ∀ x ∈ L1451Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1451Ctx) L1451W_le L1451W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1451Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1451Shape pshapes_len)
    L1451Shape hpos hfoldPS L1451Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1451Bank {x : Fin 6 → ℝ} (hx : x ∈ L1451Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1451TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1452 -/

def L1452Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(42897 : Int), 19999⟩]
def L1452Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1452Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(431867 : Int), 199999⟩]
def L1452Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L1452Cert : NLICert6 := mkRad2Cert L1452Lo L1452Hi L1452Cq L1452Wq

def L1452W : Fin 6 → PInt := rad2W L1452Cert

theorem L1452W_le : ∀ i, (L1452Cert.wq i).toQ ≤ (L1452W i).toQ := rad2W_le _

theorem L1452W_nonneg : ∀ i, 0 ≤ (L1452Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1452Wq i).toQ := by fin_cases i <;> norm_num [L1452Wq, QR.toQ]
  exact h

theorem L1452Shape : L1452Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1452Hlo : ∀ i, ((L1452Lo i).toQ : ℝ) ≤ ((L1452Cq i).toQ : ℝ) := by
  intro i
  have h : (L1452Lo i).toQ ≤ (L1452Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1452Hhi : ∀ i, ((L1452Cq i).toQ : ℝ) ≤ ((L1452Hi i).toQ : ℝ) := by
  intro i
  have h : (L1452Cq i).toQ ≤ (L1452Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1452Hwlo : ∀ i, ((L1452Cq i).toQ : ℝ) - ((L1452Lo i).toQ : ℝ) ≤ ((L1452Wq i).toQ : ℝ) := by
  intro i
  have h : (L1452Cq i).toQ - (L1452Lo i).toQ ≤ (L1452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1452Hwhi : ∀ i, ((L1452Hi i).toQ : ℝ) - ((L1452Cq i).toQ : ℝ) ≤ ((L1452Wq i).toQ : ℝ) := by
  intro i
  have h : (L1452Hi i).toQ - (L1452Cq i).toQ ≤ (L1452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1452Ctx : NLCtx L1452Cert :=
  mkCtx L1452Cert L1452Hlo L1452Hhi L1452Hwlo L1452Hwhi

/-- **The packed terminal accepts `L1452`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1452Term : pCheckTerm L1452W L1452Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1452TermPos : ∀ x ∈ L1452Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1452Ctx) L1452W_le L1452W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1452Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1452Shape pshapes_len)
    L1452Shape hpos hfoldPS L1452Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1452Bank {x : Fin 6 → ℝ} (hx : x ∈ L1452Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1452TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1453 -/

def L1453Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1453Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1453Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1453Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1453Cert : NLICert6 := mkRad2Cert L1453Lo L1453Hi L1453Cq L1453Wq

def L1453W : Fin 6 → PInt := rad2W L1453Cert

theorem L1453W_le : ∀ i, (L1453Cert.wq i).toQ ≤ (L1453W i).toQ := rad2W_le _

theorem L1453W_nonneg : ∀ i, 0 ≤ (L1453Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1453Wq i).toQ := by fin_cases i <;> norm_num [L1453Wq, QR.toQ]
  exact h

theorem L1453Shape : L1453Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1453Hlo : ∀ i, ((L1453Lo i).toQ : ℝ) ≤ ((L1453Cq i).toQ : ℝ) := by
  intro i
  have h : (L1453Lo i).toQ ≤ (L1453Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1453Hhi : ∀ i, ((L1453Cq i).toQ : ℝ) ≤ ((L1453Hi i).toQ : ℝ) := by
  intro i
  have h : (L1453Cq i).toQ ≤ (L1453Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1453Hwlo : ∀ i, ((L1453Cq i).toQ : ℝ) - ((L1453Lo i).toQ : ℝ) ≤ ((L1453Wq i).toQ : ℝ) := by
  intro i
  have h : (L1453Cq i).toQ - (L1453Lo i).toQ ≤ (L1453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1453Hwhi : ∀ i, ((L1453Hi i).toQ : ℝ) - ((L1453Cq i).toQ : ℝ) ≤ ((L1453Wq i).toQ : ℝ) := by
  intro i
  have h : (L1453Hi i).toQ - (L1453Cq i).toQ ≤ (L1453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1453Ctx : NLCtx L1453Cert :=
  mkCtx L1453Cert L1453Hlo L1453Hhi L1453Hwlo L1453Hwhi

/-- **The packed terminal accepts `L1453`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1453Term : pCheckTerm L1453W L1453Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1453TermPos : ∀ x ∈ L1453Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1453Ctx) L1453W_le L1453W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1453Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1453Shape pshapes_len)
    L1453Shape hpos hfoldPS L1453Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1453Bank {x : Fin 6 → ℝ} (hx : x ∈ L1453Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1453TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1454 -/

def L1454Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1454Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1454Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1454Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1454Cert : NLICert6 := mkRad2Cert L1454Lo L1454Hi L1454Cq L1454Wq

def L1454W : Fin 6 → PInt := rad2W L1454Cert

theorem L1454W_le : ∀ i, (L1454Cert.wq i).toQ ≤ (L1454W i).toQ := rad2W_le _

theorem L1454W_nonneg : ∀ i, 0 ≤ (L1454Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1454Wq i).toQ := by fin_cases i <;> norm_num [L1454Wq, QR.toQ]
  exact h

theorem L1454Shape : L1454Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1454Hlo : ∀ i, ((L1454Lo i).toQ : ℝ) ≤ ((L1454Cq i).toQ : ℝ) := by
  intro i
  have h : (L1454Lo i).toQ ≤ (L1454Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1454Hhi : ∀ i, ((L1454Cq i).toQ : ℝ) ≤ ((L1454Hi i).toQ : ℝ) := by
  intro i
  have h : (L1454Cq i).toQ ≤ (L1454Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1454Hwlo : ∀ i, ((L1454Cq i).toQ : ℝ) - ((L1454Lo i).toQ : ℝ) ≤ ((L1454Wq i).toQ : ℝ) := by
  intro i
  have h : (L1454Cq i).toQ - (L1454Lo i).toQ ≤ (L1454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1454Hwhi : ∀ i, ((L1454Hi i).toQ : ℝ) - ((L1454Cq i).toQ : ℝ) ≤ ((L1454Wq i).toQ : ℝ) := by
  intro i
  have h : (L1454Hi i).toQ - (L1454Cq i).toQ ≤ (L1454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1454Ctx : NLCtx L1454Cert :=
  mkCtx L1454Cert L1454Hlo L1454Hhi L1454Hwlo L1454Hwhi

/-- **The packed terminal accepts `L1454`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1454Term : pCheckTerm L1454W L1454Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1454TermPos : ∀ x ∈ L1454Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1454Ctx) L1454W_le L1454W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1454Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1454Shape pshapes_len)
    L1454Shape hpos hfoldPS L1454Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1454Bank {x : Fin 6 → ℝ} (hx : x ∈ L1454Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1454TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1455 -/

def L1455Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1455Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1455Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1455Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1455Cert : NLICert6 := mkRad2Cert L1455Lo L1455Hi L1455Cq L1455Wq

def L1455W : Fin 6 → PInt := rad2W L1455Cert

theorem L1455W_le : ∀ i, (L1455Cert.wq i).toQ ≤ (L1455W i).toQ := rad2W_le _

theorem L1455W_nonneg : ∀ i, 0 ≤ (L1455Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1455Wq i).toQ := by fin_cases i <;> norm_num [L1455Wq, QR.toQ]
  exact h

theorem L1455Shape : L1455Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1455Hlo : ∀ i, ((L1455Lo i).toQ : ℝ) ≤ ((L1455Cq i).toQ : ℝ) := by
  intro i
  have h : (L1455Lo i).toQ ≤ (L1455Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1455Hhi : ∀ i, ((L1455Cq i).toQ : ℝ) ≤ ((L1455Hi i).toQ : ℝ) := by
  intro i
  have h : (L1455Cq i).toQ ≤ (L1455Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1455Hwlo : ∀ i, ((L1455Cq i).toQ : ℝ) - ((L1455Lo i).toQ : ℝ) ≤ ((L1455Wq i).toQ : ℝ) := by
  intro i
  have h : (L1455Cq i).toQ - (L1455Lo i).toQ ≤ (L1455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1455Hwhi : ∀ i, ((L1455Hi i).toQ : ℝ) - ((L1455Cq i).toQ : ℝ) ≤ ((L1455Wq i).toQ : ℝ) := by
  intro i
  have h : (L1455Hi i).toQ - (L1455Cq i).toQ ≤ (L1455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1455Ctx : NLCtx L1455Cert :=
  mkCtx L1455Cert L1455Hlo L1455Hhi L1455Hwlo L1455Hwhi

/-- **The packed terminal accepts `L1455`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1455Term : pCheckTerm L1455W L1455Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1455TermPos : ∀ x ∈ L1455Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1455Ctx) L1455W_le L1455W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1455Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1455Shape pshapes_len)
    L1455Shape hpos hfoldPS L1455Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1455Bank {x : Fin 6 → ℝ} (hx : x ∈ L1455Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1455TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
