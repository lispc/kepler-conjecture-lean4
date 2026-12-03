/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_215 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3440 -/

def L3440Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3440Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3440Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3440Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3440Cert : NLICert6 := mkRad2Cert L3440Lo L3440Hi L3440Cq L3440Wq

def L3440W : Fin 6 → PInt := rad2W L3440Cert

theorem L3440W_le : ∀ i, (L3440Cert.wq i).toQ ≤ (L3440W i).toQ := rad2W_le _

theorem L3440W_nonneg : ∀ i, 0 ≤ (L3440Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3440Wq i).toQ := by fin_cases i <;> norm_num [L3440Wq, QR.toQ]
  exact h

theorem L3440Shape : L3440Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3440Hlo : ∀ i, ((L3440Lo i).toQ : ℝ) ≤ ((L3440Cq i).toQ : ℝ) := by
  intro i
  have h : (L3440Lo i).toQ ≤ (L3440Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3440Hhi : ∀ i, ((L3440Cq i).toQ : ℝ) ≤ ((L3440Hi i).toQ : ℝ) := by
  intro i
  have h : (L3440Cq i).toQ ≤ (L3440Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3440Hwlo : ∀ i, ((L3440Cq i).toQ : ℝ) - ((L3440Lo i).toQ : ℝ) ≤ ((L3440Wq i).toQ : ℝ) := by
  intro i
  have h : (L3440Cq i).toQ - (L3440Lo i).toQ ≤ (L3440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3440Hwhi : ∀ i, ((L3440Hi i).toQ : ℝ) - ((L3440Cq i).toQ : ℝ) ≤ ((L3440Wq i).toQ : ℝ) := by
  intro i
  have h : (L3440Hi i).toQ - (L3440Cq i).toQ ≤ (L3440Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3440Ctx : NLCtx L3440Cert :=
  mkCtx L3440Cert L3440Hlo L3440Hhi L3440Hwlo L3440Hwhi

/-- **The packed terminal accepts `L3440`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3440Term : pCheckTerm L3440W L3440Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3440TermPos : ∀ x ∈ L3440Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3440Ctx) L3440W_le L3440W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3440Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3440Shape pshapes_len)
    L3440Shape hpos hfoldPS L3440Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3440Bank {x : Fin 6 → ℝ} (hx : x ∈ L3440Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3440TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3441 -/

def L3441Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3441Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3441Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3441Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3441Cert : NLICert6 := mkRad2Cert L3441Lo L3441Hi L3441Cq L3441Wq

def L3441W : Fin 6 → PInt := rad2W L3441Cert

theorem L3441W_le : ∀ i, (L3441Cert.wq i).toQ ≤ (L3441W i).toQ := rad2W_le _

theorem L3441W_nonneg : ∀ i, 0 ≤ (L3441Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3441Wq i).toQ := by fin_cases i <;> norm_num [L3441Wq, QR.toQ]
  exact h

theorem L3441Shape : L3441Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3441Hlo : ∀ i, ((L3441Lo i).toQ : ℝ) ≤ ((L3441Cq i).toQ : ℝ) := by
  intro i
  have h : (L3441Lo i).toQ ≤ (L3441Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3441Hhi : ∀ i, ((L3441Cq i).toQ : ℝ) ≤ ((L3441Hi i).toQ : ℝ) := by
  intro i
  have h : (L3441Cq i).toQ ≤ (L3441Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3441Hwlo : ∀ i, ((L3441Cq i).toQ : ℝ) - ((L3441Lo i).toQ : ℝ) ≤ ((L3441Wq i).toQ : ℝ) := by
  intro i
  have h : (L3441Cq i).toQ - (L3441Lo i).toQ ≤ (L3441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3441Hwhi : ∀ i, ((L3441Hi i).toQ : ℝ) - ((L3441Cq i).toQ : ℝ) ≤ ((L3441Wq i).toQ : ℝ) := by
  intro i
  have h : (L3441Hi i).toQ - (L3441Cq i).toQ ≤ (L3441Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3441Ctx : NLCtx L3441Cert :=
  mkCtx L3441Cert L3441Hlo L3441Hhi L3441Hwlo L3441Hwhi

/-- **The packed terminal accepts `L3441`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3441Term : pCheckTerm L3441W L3441Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3441TermPos : ∀ x ∈ L3441Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3441Ctx) L3441W_le L3441W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3441Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3441Shape pshapes_len)
    L3441Shape hpos hfoldPS L3441Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3441Bank {x : Fin 6 → ℝ} (hx : x ∈ L3441Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3441TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3442 -/

def L3442Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3442Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3442Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3442Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3442Cert : NLICert6 := mkRad2Cert L3442Lo L3442Hi L3442Cq L3442Wq

def L3442W : Fin 6 → PInt := rad2W L3442Cert

theorem L3442W_le : ∀ i, (L3442Cert.wq i).toQ ≤ (L3442W i).toQ := rad2W_le _

theorem L3442W_nonneg : ∀ i, 0 ≤ (L3442Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3442Wq i).toQ := by fin_cases i <;> norm_num [L3442Wq, QR.toQ]
  exact h

theorem L3442Shape : L3442Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3442Hlo : ∀ i, ((L3442Lo i).toQ : ℝ) ≤ ((L3442Cq i).toQ : ℝ) := by
  intro i
  have h : (L3442Lo i).toQ ≤ (L3442Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3442Hhi : ∀ i, ((L3442Cq i).toQ : ℝ) ≤ ((L3442Hi i).toQ : ℝ) := by
  intro i
  have h : (L3442Cq i).toQ ≤ (L3442Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3442Hwlo : ∀ i, ((L3442Cq i).toQ : ℝ) - ((L3442Lo i).toQ : ℝ) ≤ ((L3442Wq i).toQ : ℝ) := by
  intro i
  have h : (L3442Cq i).toQ - (L3442Lo i).toQ ≤ (L3442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3442Hwhi : ∀ i, ((L3442Hi i).toQ : ℝ) - ((L3442Cq i).toQ : ℝ) ≤ ((L3442Wq i).toQ : ℝ) := by
  intro i
  have h : (L3442Hi i).toQ - (L3442Cq i).toQ ≤ (L3442Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3442Ctx : NLCtx L3442Cert :=
  mkCtx L3442Cert L3442Hlo L3442Hhi L3442Hwlo L3442Hwhi

/-- **The packed terminal accepts `L3442`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3442Term : pCheckTerm L3442W L3442Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3442TermPos : ∀ x ∈ L3442Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3442Ctx) L3442W_le L3442W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3442Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3442Shape pshapes_len)
    L3442Shape hpos hfoldPS L3442Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3442Bank {x : Fin 6 → ℝ} (hx : x ∈ L3442Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3442TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3443 -/

def L3443Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3443Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3443Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3443Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3443Cert : NLICert6 := mkRad2Cert L3443Lo L3443Hi L3443Cq L3443Wq

def L3443W : Fin 6 → PInt := rad2W L3443Cert

theorem L3443W_le : ∀ i, (L3443Cert.wq i).toQ ≤ (L3443W i).toQ := rad2W_le _

theorem L3443W_nonneg : ∀ i, 0 ≤ (L3443Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3443Wq i).toQ := by fin_cases i <;> norm_num [L3443Wq, QR.toQ]
  exact h

theorem L3443Shape : L3443Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3443Hlo : ∀ i, ((L3443Lo i).toQ : ℝ) ≤ ((L3443Cq i).toQ : ℝ) := by
  intro i
  have h : (L3443Lo i).toQ ≤ (L3443Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3443Hhi : ∀ i, ((L3443Cq i).toQ : ℝ) ≤ ((L3443Hi i).toQ : ℝ) := by
  intro i
  have h : (L3443Cq i).toQ ≤ (L3443Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3443Hwlo : ∀ i, ((L3443Cq i).toQ : ℝ) - ((L3443Lo i).toQ : ℝ) ≤ ((L3443Wq i).toQ : ℝ) := by
  intro i
  have h : (L3443Cq i).toQ - (L3443Lo i).toQ ≤ (L3443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3443Hwhi : ∀ i, ((L3443Hi i).toQ : ℝ) - ((L3443Cq i).toQ : ℝ) ≤ ((L3443Wq i).toQ : ℝ) := by
  intro i
  have h : (L3443Hi i).toQ - (L3443Cq i).toQ ≤ (L3443Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3443Ctx : NLCtx L3443Cert :=
  mkCtx L3443Cert L3443Hlo L3443Hhi L3443Hwlo L3443Hwhi

/-- **The packed terminal accepts `L3443`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3443Term : pCheckTerm L3443W L3443Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3443TermPos : ∀ x ∈ L3443Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3443Ctx) L3443W_le L3443W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3443Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3443Shape pshapes_len)
    L3443Shape hpos hfoldPS L3443Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3443Bank {x : Fin 6 → ℝ} (hx : x ∈ L3443Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3443TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3444 -/

def L3444Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3444Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3444Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3444Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3444Cert : NLICert6 := mkRad2Cert L3444Lo L3444Hi L3444Cq L3444Wq

def L3444W : Fin 6 → PInt := rad2W L3444Cert

theorem L3444W_le : ∀ i, (L3444Cert.wq i).toQ ≤ (L3444W i).toQ := rad2W_le _

theorem L3444W_nonneg : ∀ i, 0 ≤ (L3444Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3444Wq i).toQ := by fin_cases i <;> norm_num [L3444Wq, QR.toQ]
  exact h

theorem L3444Shape : L3444Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3444Hlo : ∀ i, ((L3444Lo i).toQ : ℝ) ≤ ((L3444Cq i).toQ : ℝ) := by
  intro i
  have h : (L3444Lo i).toQ ≤ (L3444Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3444Hhi : ∀ i, ((L3444Cq i).toQ : ℝ) ≤ ((L3444Hi i).toQ : ℝ) := by
  intro i
  have h : (L3444Cq i).toQ ≤ (L3444Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3444Hwlo : ∀ i, ((L3444Cq i).toQ : ℝ) - ((L3444Lo i).toQ : ℝ) ≤ ((L3444Wq i).toQ : ℝ) := by
  intro i
  have h : (L3444Cq i).toQ - (L3444Lo i).toQ ≤ (L3444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3444Hwhi : ∀ i, ((L3444Hi i).toQ : ℝ) - ((L3444Cq i).toQ : ℝ) ≤ ((L3444Wq i).toQ : ℝ) := by
  intro i
  have h : (L3444Hi i).toQ - (L3444Cq i).toQ ≤ (L3444Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3444Ctx : NLCtx L3444Cert :=
  mkCtx L3444Cert L3444Hlo L3444Hhi L3444Hwlo L3444Hwhi

/-- **The packed terminal accepts `L3444`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3444Term : pCheckTerm L3444W L3444Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3444TermPos : ∀ x ∈ L3444Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3444Ctx) L3444W_le L3444W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3444Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3444Shape pshapes_len)
    L3444Shape hpos hfoldPS L3444Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3444Bank {x : Fin 6 → ℝ} (hx : x ∈ L3444Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3444TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3445 -/

def L3445Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3445Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3445Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(42897 : Int), 19999⟩]
def L3445Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3445Cert : NLICert6 := mkRad2Cert L3445Lo L3445Hi L3445Cq L3445Wq

def L3445W : Fin 6 → PInt := rad2W L3445Cert

theorem L3445W_le : ∀ i, (L3445Cert.wq i).toQ ≤ (L3445W i).toQ := rad2W_le _

theorem L3445W_nonneg : ∀ i, 0 ≤ (L3445Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3445Wq i).toQ := by fin_cases i <;> norm_num [L3445Wq, QR.toQ]
  exact h

theorem L3445Shape : L3445Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3445Hlo : ∀ i, ((L3445Lo i).toQ : ℝ) ≤ ((L3445Cq i).toQ : ℝ) := by
  intro i
  have h : (L3445Lo i).toQ ≤ (L3445Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3445Hhi : ∀ i, ((L3445Cq i).toQ : ℝ) ≤ ((L3445Hi i).toQ : ℝ) := by
  intro i
  have h : (L3445Cq i).toQ ≤ (L3445Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3445Hwlo : ∀ i, ((L3445Cq i).toQ : ℝ) - ((L3445Lo i).toQ : ℝ) ≤ ((L3445Wq i).toQ : ℝ) := by
  intro i
  have h : (L3445Cq i).toQ - (L3445Lo i).toQ ≤ (L3445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3445Hwhi : ∀ i, ((L3445Hi i).toQ : ℝ) - ((L3445Cq i).toQ : ℝ) ≤ ((L3445Wq i).toQ : ℝ) := by
  intro i
  have h : (L3445Hi i).toQ - (L3445Cq i).toQ ≤ (L3445Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3445Ctx : NLCtx L3445Cert :=
  mkCtx L3445Cert L3445Hlo L3445Hhi L3445Hwlo L3445Hwhi

/-- **The packed terminal accepts `L3445`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3445Term : pCheckTerm L3445W L3445Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3445TermPos : ∀ x ∈ L3445Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3445Ctx) L3445W_le L3445W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3445Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3445Shape pshapes_len)
    L3445Shape hpos hfoldPS L3445Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3445Bank {x : Fin 6 → ℝ} (hx : x ∈ L3445Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3445TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3446 -/

def L3446Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3446Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3446Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3446Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3446Cert : NLICert6 := mkRad2Cert L3446Lo L3446Hi L3446Cq L3446Wq

def L3446W : Fin 6 → PInt := rad2W L3446Cert

theorem L3446W_le : ∀ i, (L3446Cert.wq i).toQ ≤ (L3446W i).toQ := rad2W_le _

theorem L3446W_nonneg : ∀ i, 0 ≤ (L3446Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3446Wq i).toQ := by fin_cases i <;> norm_num [L3446Wq, QR.toQ]
  exact h

theorem L3446Shape : L3446Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3446Hlo : ∀ i, ((L3446Lo i).toQ : ℝ) ≤ ((L3446Cq i).toQ : ℝ) := by
  intro i
  have h : (L3446Lo i).toQ ≤ (L3446Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3446Hhi : ∀ i, ((L3446Cq i).toQ : ℝ) ≤ ((L3446Hi i).toQ : ℝ) := by
  intro i
  have h : (L3446Cq i).toQ ≤ (L3446Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3446Hwlo : ∀ i, ((L3446Cq i).toQ : ℝ) - ((L3446Lo i).toQ : ℝ) ≤ ((L3446Wq i).toQ : ℝ) := by
  intro i
  have h : (L3446Cq i).toQ - (L3446Lo i).toQ ≤ (L3446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3446Hwhi : ∀ i, ((L3446Hi i).toQ : ℝ) - ((L3446Cq i).toQ : ℝ) ≤ ((L3446Wq i).toQ : ℝ) := by
  intro i
  have h : (L3446Hi i).toQ - (L3446Cq i).toQ ≤ (L3446Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3446Ctx : NLCtx L3446Cert :=
  mkCtx L3446Cert L3446Hlo L3446Hhi L3446Hwlo L3446Hwhi

/-- **The packed terminal accepts `L3446`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3446Term : pCheckTerm L3446W L3446Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3446TermPos : ∀ x ∈ L3446Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3446Ctx) L3446W_le L3446W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3446Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3446Shape pshapes_len)
    L3446Shape hpos hfoldPS L3446Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3446Bank {x : Fin 6 → ℝ} (hx : x ∈ L3446Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3446TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3447 -/

def L3447Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3447Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3447Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3447Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3447Cert : NLICert6 := mkRad2Cert L3447Lo L3447Hi L3447Cq L3447Wq

def L3447W : Fin 6 → PInt := rad2W L3447Cert

theorem L3447W_le : ∀ i, (L3447Cert.wq i).toQ ≤ (L3447W i).toQ := rad2W_le _

theorem L3447W_nonneg : ∀ i, 0 ≤ (L3447Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3447Wq i).toQ := by fin_cases i <;> norm_num [L3447Wq, QR.toQ]
  exact h

theorem L3447Shape : L3447Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3447Hlo : ∀ i, ((L3447Lo i).toQ : ℝ) ≤ ((L3447Cq i).toQ : ℝ) := by
  intro i
  have h : (L3447Lo i).toQ ≤ (L3447Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3447Hhi : ∀ i, ((L3447Cq i).toQ : ℝ) ≤ ((L3447Hi i).toQ : ℝ) := by
  intro i
  have h : (L3447Cq i).toQ ≤ (L3447Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3447Hwlo : ∀ i, ((L3447Cq i).toQ : ℝ) - ((L3447Lo i).toQ : ℝ) ≤ ((L3447Wq i).toQ : ℝ) := by
  intro i
  have h : (L3447Cq i).toQ - (L3447Lo i).toQ ≤ (L3447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3447Hwhi : ∀ i, ((L3447Hi i).toQ : ℝ) - ((L3447Cq i).toQ : ℝ) ≤ ((L3447Wq i).toQ : ℝ) := by
  intro i
  have h : (L3447Hi i).toQ - (L3447Cq i).toQ ≤ (L3447Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3447Ctx : NLCtx L3447Cert :=
  mkCtx L3447Cert L3447Hlo L3447Hhi L3447Hwlo L3447Hwhi

/-- **The packed terminal accepts `L3447`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3447Term : pCheckTerm L3447W L3447Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3447TermPos : ∀ x ∈ L3447Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3447Ctx) L3447W_le L3447W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3447Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3447Shape pshapes_len)
    L3447Shape hpos hfoldPS L3447Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3447Bank {x : Fin 6 → ℝ} (hx : x ∈ L3447Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3447TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3448 -/

def L3448Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3448Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3448Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3448Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3448Cert : NLICert6 := mkRad2Cert L3448Lo L3448Hi L3448Cq L3448Wq

def L3448W : Fin 6 → PInt := rad2W L3448Cert

theorem L3448W_le : ∀ i, (L3448Cert.wq i).toQ ≤ (L3448W i).toQ := rad2W_le _

theorem L3448W_nonneg : ∀ i, 0 ≤ (L3448Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3448Wq i).toQ := by fin_cases i <;> norm_num [L3448Wq, QR.toQ]
  exact h

theorem L3448Shape : L3448Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3448Hlo : ∀ i, ((L3448Lo i).toQ : ℝ) ≤ ((L3448Cq i).toQ : ℝ) := by
  intro i
  have h : (L3448Lo i).toQ ≤ (L3448Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3448Hhi : ∀ i, ((L3448Cq i).toQ : ℝ) ≤ ((L3448Hi i).toQ : ℝ) := by
  intro i
  have h : (L3448Cq i).toQ ≤ (L3448Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3448Hwlo : ∀ i, ((L3448Cq i).toQ : ℝ) - ((L3448Lo i).toQ : ℝ) ≤ ((L3448Wq i).toQ : ℝ) := by
  intro i
  have h : (L3448Cq i).toQ - (L3448Lo i).toQ ≤ (L3448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3448Hwhi : ∀ i, ((L3448Hi i).toQ : ℝ) - ((L3448Cq i).toQ : ℝ) ≤ ((L3448Wq i).toQ : ℝ) := by
  intro i
  have h : (L3448Hi i).toQ - (L3448Cq i).toQ ≤ (L3448Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3448Ctx : NLCtx L3448Cert :=
  mkCtx L3448Cert L3448Hlo L3448Hhi L3448Hwlo L3448Hwhi

/-- **The packed terminal accepts `L3448`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3448Term : pCheckTerm L3448W L3448Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3448TermPos : ∀ x ∈ L3448Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3448Ctx) L3448W_le L3448W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3448Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3448Shape pshapes_len)
    L3448Shape hpos hfoldPS L3448Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3448Bank {x : Fin 6 → ℝ} (hx : x ∈ L3448Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3448TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3449 -/

def L3449Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3449Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3449Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3449Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3449Cert : NLICert6 := mkRad2Cert L3449Lo L3449Hi L3449Cq L3449Wq

def L3449W : Fin 6 → PInt := rad2W L3449Cert

theorem L3449W_le : ∀ i, (L3449Cert.wq i).toQ ≤ (L3449W i).toQ := rad2W_le _

theorem L3449W_nonneg : ∀ i, 0 ≤ (L3449Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3449Wq i).toQ := by fin_cases i <;> norm_num [L3449Wq, QR.toQ]
  exact h

theorem L3449Shape : L3449Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3449Hlo : ∀ i, ((L3449Lo i).toQ : ℝ) ≤ ((L3449Cq i).toQ : ℝ) := by
  intro i
  have h : (L3449Lo i).toQ ≤ (L3449Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3449Hhi : ∀ i, ((L3449Cq i).toQ : ℝ) ≤ ((L3449Hi i).toQ : ℝ) := by
  intro i
  have h : (L3449Cq i).toQ ≤ (L3449Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3449Hwlo : ∀ i, ((L3449Cq i).toQ : ℝ) - ((L3449Lo i).toQ : ℝ) ≤ ((L3449Wq i).toQ : ℝ) := by
  intro i
  have h : (L3449Cq i).toQ - (L3449Lo i).toQ ≤ (L3449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3449Hwhi : ∀ i, ((L3449Hi i).toQ : ℝ) - ((L3449Cq i).toQ : ℝ) ≤ ((L3449Wq i).toQ : ℝ) := by
  intro i
  have h : (L3449Hi i).toQ - (L3449Cq i).toQ ≤ (L3449Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3449Ctx : NLCtx L3449Cert :=
  mkCtx L3449Cert L3449Hlo L3449Hhi L3449Hwlo L3449Hwhi

/-- **The packed terminal accepts `L3449`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3449Term : pCheckTerm L3449W L3449Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3449TermPos : ∀ x ∈ L3449Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3449Ctx) L3449W_le L3449W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3449Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3449Shape pshapes_len)
    L3449Shape hpos hfoldPS L3449Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3449Bank {x : Fin 6 → ℝ} (hx : x ∈ L3449Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3449TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3450 -/

def L3450Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3450Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3450Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3450Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3450Cert : NLICert6 := mkRad2Cert L3450Lo L3450Hi L3450Cq L3450Wq

def L3450W : Fin 6 → PInt := rad2W L3450Cert

theorem L3450W_le : ∀ i, (L3450Cert.wq i).toQ ≤ (L3450W i).toQ := rad2W_le _

theorem L3450W_nonneg : ∀ i, 0 ≤ (L3450Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3450Wq i).toQ := by fin_cases i <;> norm_num [L3450Wq, QR.toQ]
  exact h

theorem L3450Shape : L3450Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3450Hlo : ∀ i, ((L3450Lo i).toQ : ℝ) ≤ ((L3450Cq i).toQ : ℝ) := by
  intro i
  have h : (L3450Lo i).toQ ≤ (L3450Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3450Hhi : ∀ i, ((L3450Cq i).toQ : ℝ) ≤ ((L3450Hi i).toQ : ℝ) := by
  intro i
  have h : (L3450Cq i).toQ ≤ (L3450Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3450Hwlo : ∀ i, ((L3450Cq i).toQ : ℝ) - ((L3450Lo i).toQ : ℝ) ≤ ((L3450Wq i).toQ : ℝ) := by
  intro i
  have h : (L3450Cq i).toQ - (L3450Lo i).toQ ≤ (L3450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3450Hwhi : ∀ i, ((L3450Hi i).toQ : ℝ) - ((L3450Cq i).toQ : ℝ) ≤ ((L3450Wq i).toQ : ℝ) := by
  intro i
  have h : (L3450Hi i).toQ - (L3450Cq i).toQ ≤ (L3450Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3450Ctx : NLCtx L3450Cert :=
  mkCtx L3450Cert L3450Hlo L3450Hhi L3450Hwlo L3450Hwhi

/-- **The packed terminal accepts `L3450`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3450Term : pCheckTerm L3450W L3450Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3450TermPos : ∀ x ∈ L3450Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3450Ctx) L3450W_le L3450W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3450Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3450Shape pshapes_len)
    L3450Shape hpos hfoldPS L3450Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3450Bank {x : Fin 6 → ℝ} (hx : x ∈ L3450Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3450TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3451 -/

def L3451Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3451Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3451Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3451Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3451Cert : NLICert6 := mkRad2Cert L3451Lo L3451Hi L3451Cq L3451Wq

def L3451W : Fin 6 → PInt := rad2W L3451Cert

theorem L3451W_le : ∀ i, (L3451Cert.wq i).toQ ≤ (L3451W i).toQ := rad2W_le _

theorem L3451W_nonneg : ∀ i, 0 ≤ (L3451Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3451Wq i).toQ := by fin_cases i <;> norm_num [L3451Wq, QR.toQ]
  exact h

theorem L3451Shape : L3451Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3451Hlo : ∀ i, ((L3451Lo i).toQ : ℝ) ≤ ((L3451Cq i).toQ : ℝ) := by
  intro i
  have h : (L3451Lo i).toQ ≤ (L3451Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3451Hhi : ∀ i, ((L3451Cq i).toQ : ℝ) ≤ ((L3451Hi i).toQ : ℝ) := by
  intro i
  have h : (L3451Cq i).toQ ≤ (L3451Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3451Hwlo : ∀ i, ((L3451Cq i).toQ : ℝ) - ((L3451Lo i).toQ : ℝ) ≤ ((L3451Wq i).toQ : ℝ) := by
  intro i
  have h : (L3451Cq i).toQ - (L3451Lo i).toQ ≤ (L3451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3451Hwhi : ∀ i, ((L3451Hi i).toQ : ℝ) - ((L3451Cq i).toQ : ℝ) ≤ ((L3451Wq i).toQ : ℝ) := by
  intro i
  have h : (L3451Hi i).toQ - (L3451Cq i).toQ ≤ (L3451Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3451Ctx : NLCtx L3451Cert :=
  mkCtx L3451Cert L3451Hlo L3451Hhi L3451Hwlo L3451Hwhi

/-- **The packed terminal accepts `L3451`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3451Term : pCheckTerm L3451W L3451Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3451TermPos : ∀ x ∈ L3451Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3451Ctx) L3451W_le L3451W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3451Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3451Shape pshapes_len)
    L3451Shape hpos hfoldPS L3451Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3451Bank {x : Fin 6 → ℝ} (hx : x ∈ L3451Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3451TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3452 -/

def L3452Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3452Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3452Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3452Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3452Cert : NLICert6 := mkRad2Cert L3452Lo L3452Hi L3452Cq L3452Wq

def L3452W : Fin 6 → PInt := rad2W L3452Cert

theorem L3452W_le : ∀ i, (L3452Cert.wq i).toQ ≤ (L3452W i).toQ := rad2W_le _

theorem L3452W_nonneg : ∀ i, 0 ≤ (L3452Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3452Wq i).toQ := by fin_cases i <;> norm_num [L3452Wq, QR.toQ]
  exact h

theorem L3452Shape : L3452Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3452Hlo : ∀ i, ((L3452Lo i).toQ : ℝ) ≤ ((L3452Cq i).toQ : ℝ) := by
  intro i
  have h : (L3452Lo i).toQ ≤ (L3452Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3452Hhi : ∀ i, ((L3452Cq i).toQ : ℝ) ≤ ((L3452Hi i).toQ : ℝ) := by
  intro i
  have h : (L3452Cq i).toQ ≤ (L3452Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3452Hwlo : ∀ i, ((L3452Cq i).toQ : ℝ) - ((L3452Lo i).toQ : ℝ) ≤ ((L3452Wq i).toQ : ℝ) := by
  intro i
  have h : (L3452Cq i).toQ - (L3452Lo i).toQ ≤ (L3452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3452Hwhi : ∀ i, ((L3452Hi i).toQ : ℝ) - ((L3452Cq i).toQ : ℝ) ≤ ((L3452Wq i).toQ : ℝ) := by
  intro i
  have h : (L3452Hi i).toQ - (L3452Cq i).toQ ≤ (L3452Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3452Ctx : NLCtx L3452Cert :=
  mkCtx L3452Cert L3452Hlo L3452Hhi L3452Hwlo L3452Hwhi

/-- **The packed terminal accepts `L3452`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3452Term : pCheckTerm L3452W L3452Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3452TermPos : ∀ x ∈ L3452Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3452Ctx) L3452W_le L3452W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3452Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3452Shape pshapes_len)
    L3452Shape hpos hfoldPS L3452Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3452Bank {x : Fin 6 → ℝ} (hx : x ∈ L3452Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3452TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3453 -/

def L3453Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3453Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3453Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3453Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3453Cert : NLICert6 := mkRad2Cert L3453Lo L3453Hi L3453Cq L3453Wq

def L3453W : Fin 6 → PInt := rad2W L3453Cert

theorem L3453W_le : ∀ i, (L3453Cert.wq i).toQ ≤ (L3453W i).toQ := rad2W_le _

theorem L3453W_nonneg : ∀ i, 0 ≤ (L3453Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3453Wq i).toQ := by fin_cases i <;> norm_num [L3453Wq, QR.toQ]
  exact h

theorem L3453Shape : L3453Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3453Hlo : ∀ i, ((L3453Lo i).toQ : ℝ) ≤ ((L3453Cq i).toQ : ℝ) := by
  intro i
  have h : (L3453Lo i).toQ ≤ (L3453Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3453Hhi : ∀ i, ((L3453Cq i).toQ : ℝ) ≤ ((L3453Hi i).toQ : ℝ) := by
  intro i
  have h : (L3453Cq i).toQ ≤ (L3453Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3453Hwlo : ∀ i, ((L3453Cq i).toQ : ℝ) - ((L3453Lo i).toQ : ℝ) ≤ ((L3453Wq i).toQ : ℝ) := by
  intro i
  have h : (L3453Cq i).toQ - (L3453Lo i).toQ ≤ (L3453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3453Hwhi : ∀ i, ((L3453Hi i).toQ : ℝ) - ((L3453Cq i).toQ : ℝ) ≤ ((L3453Wq i).toQ : ℝ) := by
  intro i
  have h : (L3453Hi i).toQ - (L3453Cq i).toQ ≤ (L3453Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3453Ctx : NLCtx L3453Cert :=
  mkCtx L3453Cert L3453Hlo L3453Hhi L3453Hwlo L3453Hwhi

/-- **The packed terminal accepts `L3453`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3453Term : pCheckTerm L3453W L3453Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3453TermPos : ∀ x ∈ L3453Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3453Ctx) L3453W_le L3453W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3453Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3453Shape pshapes_len)
    L3453Shape hpos hfoldPS L3453Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3453Bank {x : Fin 6 → ℝ} (hx : x ∈ L3453Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3453TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3454 -/

def L3454Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3454Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3454Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3454Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3454Cert : NLICert6 := mkRad2Cert L3454Lo L3454Hi L3454Cq L3454Wq

def L3454W : Fin 6 → PInt := rad2W L3454Cert

theorem L3454W_le : ∀ i, (L3454Cert.wq i).toQ ≤ (L3454W i).toQ := rad2W_le _

theorem L3454W_nonneg : ∀ i, 0 ≤ (L3454Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3454Wq i).toQ := by fin_cases i <;> norm_num [L3454Wq, QR.toQ]
  exact h

theorem L3454Shape : L3454Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3454Hlo : ∀ i, ((L3454Lo i).toQ : ℝ) ≤ ((L3454Cq i).toQ : ℝ) := by
  intro i
  have h : (L3454Lo i).toQ ≤ (L3454Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3454Hhi : ∀ i, ((L3454Cq i).toQ : ℝ) ≤ ((L3454Hi i).toQ : ℝ) := by
  intro i
  have h : (L3454Cq i).toQ ≤ (L3454Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3454Hwlo : ∀ i, ((L3454Cq i).toQ : ℝ) - ((L3454Lo i).toQ : ℝ) ≤ ((L3454Wq i).toQ : ℝ) := by
  intro i
  have h : (L3454Cq i).toQ - (L3454Lo i).toQ ≤ (L3454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3454Hwhi : ∀ i, ((L3454Hi i).toQ : ℝ) - ((L3454Cq i).toQ : ℝ) ≤ ((L3454Wq i).toQ : ℝ) := by
  intro i
  have h : (L3454Hi i).toQ - (L3454Cq i).toQ ≤ (L3454Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3454Ctx : NLCtx L3454Cert :=
  mkCtx L3454Cert L3454Hlo L3454Hhi L3454Hwlo L3454Hwhi

/-- **The packed terminal accepts `L3454`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3454Term : pCheckTerm L3454W L3454Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3454TermPos : ∀ x ∈ L3454Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3454Ctx) L3454W_le L3454W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3454Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3454Shape pshapes_len)
    L3454Shape hpos hfoldPS L3454Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3454Bank {x : Fin 6 → ℝ} (hx : x ∈ L3454Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3454TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3455 -/

def L3455Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3455Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3455Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3455Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3455Cert : NLICert6 := mkRad2Cert L3455Lo L3455Hi L3455Cq L3455Wq

def L3455W : Fin 6 → PInt := rad2W L3455Cert

theorem L3455W_le : ∀ i, (L3455Cert.wq i).toQ ≤ (L3455W i).toQ := rad2W_le _

theorem L3455W_nonneg : ∀ i, 0 ≤ (L3455Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3455Wq i).toQ := by fin_cases i <;> norm_num [L3455Wq, QR.toQ]
  exact h

theorem L3455Shape : L3455Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3455Hlo : ∀ i, ((L3455Lo i).toQ : ℝ) ≤ ((L3455Cq i).toQ : ℝ) := by
  intro i
  have h : (L3455Lo i).toQ ≤ (L3455Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3455Hhi : ∀ i, ((L3455Cq i).toQ : ℝ) ≤ ((L3455Hi i).toQ : ℝ) := by
  intro i
  have h : (L3455Cq i).toQ ≤ (L3455Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3455Hwlo : ∀ i, ((L3455Cq i).toQ : ℝ) - ((L3455Lo i).toQ : ℝ) ≤ ((L3455Wq i).toQ : ℝ) := by
  intro i
  have h : (L3455Cq i).toQ - (L3455Lo i).toQ ≤ (L3455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3455Hwhi : ∀ i, ((L3455Hi i).toQ : ℝ) - ((L3455Cq i).toQ : ℝ) ≤ ((L3455Wq i).toQ : ℝ) := by
  intro i
  have h : (L3455Hi i).toQ - (L3455Cq i).toQ ≤ (L3455Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3455Ctx : NLCtx L3455Cert :=
  mkCtx L3455Cert L3455Hlo L3455Hhi L3455Hwlo L3455Hwhi

/-- **The packed terminal accepts `L3455`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3455Term : pCheckTerm L3455W L3455Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3455TermPos : ∀ x ∈ L3455Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3455Ctx) L3455W_le L3455W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3455Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3455Shape pshapes_len)
    L3455Shape hpos hfoldPS L3455Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3455Bank {x : Fin 6 → ℝ} (hx : x ∈ L3455Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3455TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
