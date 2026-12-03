/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_059 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0944 -/

def L0944Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0944Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0944Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0944Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0944Cert : NLICert6 := mkRad2Cert L0944Lo L0944Hi L0944Cq L0944Wq

def L0944W : Fin 6 → PInt := rad2W L0944Cert

theorem L0944W_le : ∀ i, (L0944Cert.wq i).toQ ≤ (L0944W i).toQ := rad2W_le _

theorem L0944W_nonneg : ∀ i, 0 ≤ (L0944Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0944Wq i).toQ := by fin_cases i <;> norm_num [L0944Wq, QR.toQ]
  exact h

theorem L0944Shape : L0944Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0944Hlo : ∀ i, ((L0944Lo i).toQ : ℝ) ≤ ((L0944Cq i).toQ : ℝ) := by
  intro i
  have h : (L0944Lo i).toQ ≤ (L0944Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0944Hhi : ∀ i, ((L0944Cq i).toQ : ℝ) ≤ ((L0944Hi i).toQ : ℝ) := by
  intro i
  have h : (L0944Cq i).toQ ≤ (L0944Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0944Hwlo : ∀ i, ((L0944Cq i).toQ : ℝ) - ((L0944Lo i).toQ : ℝ) ≤ ((L0944Wq i).toQ : ℝ) := by
  intro i
  have h : (L0944Cq i).toQ - (L0944Lo i).toQ ≤ (L0944Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0944Hwhi : ∀ i, ((L0944Hi i).toQ : ℝ) - ((L0944Cq i).toQ : ℝ) ≤ ((L0944Wq i).toQ : ℝ) := by
  intro i
  have h : (L0944Hi i).toQ - (L0944Cq i).toQ ≤ (L0944Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0944Ctx : NLCtx L0944Cert :=
  mkCtx L0944Cert L0944Hlo L0944Hhi L0944Hwlo L0944Hwhi

/-- **The packed terminal accepts `L0944`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0944Term : pCheckTerm L0944W L0944Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0944TermPos : ∀ x ∈ L0944Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0944Ctx) L0944W_le L0944W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0944Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0944Shape pshapes_len)
    L0944Shape hpos hfoldPS L0944Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0944Bank {x : Fin 6 → ℝ} (hx : x ∈ L0944Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0944TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0945 -/

def L0945Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0945Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0945Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0945Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0945Cert : NLICert6 := mkRad2Cert L0945Lo L0945Hi L0945Cq L0945Wq

def L0945W : Fin 6 → PInt := rad2W L0945Cert

theorem L0945W_le : ∀ i, (L0945Cert.wq i).toQ ≤ (L0945W i).toQ := rad2W_le _

theorem L0945W_nonneg : ∀ i, 0 ≤ (L0945Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0945Wq i).toQ := by fin_cases i <;> norm_num [L0945Wq, QR.toQ]
  exact h

theorem L0945Shape : L0945Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0945Hlo : ∀ i, ((L0945Lo i).toQ : ℝ) ≤ ((L0945Cq i).toQ : ℝ) := by
  intro i
  have h : (L0945Lo i).toQ ≤ (L0945Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0945Hhi : ∀ i, ((L0945Cq i).toQ : ℝ) ≤ ((L0945Hi i).toQ : ℝ) := by
  intro i
  have h : (L0945Cq i).toQ ≤ (L0945Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0945Hwlo : ∀ i, ((L0945Cq i).toQ : ℝ) - ((L0945Lo i).toQ : ℝ) ≤ ((L0945Wq i).toQ : ℝ) := by
  intro i
  have h : (L0945Cq i).toQ - (L0945Lo i).toQ ≤ (L0945Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0945Hwhi : ∀ i, ((L0945Hi i).toQ : ℝ) - ((L0945Cq i).toQ : ℝ) ≤ ((L0945Wq i).toQ : ℝ) := by
  intro i
  have h : (L0945Hi i).toQ - (L0945Cq i).toQ ≤ (L0945Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0945Ctx : NLCtx L0945Cert :=
  mkCtx L0945Cert L0945Hlo L0945Hhi L0945Hwlo L0945Hwhi

/-- **The packed terminal accepts `L0945`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0945Term : pCheckTerm L0945W L0945Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0945TermPos : ∀ x ∈ L0945Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0945Ctx) L0945W_le L0945W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0945Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0945Shape pshapes_len)
    L0945Shape hpos hfoldPS L0945Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0945Bank {x : Fin 6 → ℝ} (hx : x ∈ L0945Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0945TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0946 -/

def L0946Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0946Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0946Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0946Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0946Cert : NLICert6 := mkRad2Cert L0946Lo L0946Hi L0946Cq L0946Wq

def L0946W : Fin 6 → PInt := rad2W L0946Cert

theorem L0946W_le : ∀ i, (L0946Cert.wq i).toQ ≤ (L0946W i).toQ := rad2W_le _

theorem L0946W_nonneg : ∀ i, 0 ≤ (L0946Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0946Wq i).toQ := by fin_cases i <;> norm_num [L0946Wq, QR.toQ]
  exact h

theorem L0946Shape : L0946Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0946Hlo : ∀ i, ((L0946Lo i).toQ : ℝ) ≤ ((L0946Cq i).toQ : ℝ) := by
  intro i
  have h : (L0946Lo i).toQ ≤ (L0946Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0946Hhi : ∀ i, ((L0946Cq i).toQ : ℝ) ≤ ((L0946Hi i).toQ : ℝ) := by
  intro i
  have h : (L0946Cq i).toQ ≤ (L0946Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0946Hwlo : ∀ i, ((L0946Cq i).toQ : ℝ) - ((L0946Lo i).toQ : ℝ) ≤ ((L0946Wq i).toQ : ℝ) := by
  intro i
  have h : (L0946Cq i).toQ - (L0946Lo i).toQ ≤ (L0946Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0946Hwhi : ∀ i, ((L0946Hi i).toQ : ℝ) - ((L0946Cq i).toQ : ℝ) ≤ ((L0946Wq i).toQ : ℝ) := by
  intro i
  have h : (L0946Hi i).toQ - (L0946Cq i).toQ ≤ (L0946Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0946Ctx : NLCtx L0946Cert :=
  mkCtx L0946Cert L0946Hlo L0946Hhi L0946Hwlo L0946Hwhi

/-- **The packed terminal accepts `L0946`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0946Term : pCheckTerm L0946W L0946Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0946TermPos : ∀ x ∈ L0946Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0946Ctx) L0946W_le L0946W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0946Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0946Shape pshapes_len)
    L0946Shape hpos hfoldPS L0946Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0946Bank {x : Fin 6 → ℝ} (hx : x ∈ L0946Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0946TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0947 -/

def L0947Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0947Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0947Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0947Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0947Cert : NLICert6 := mkRad2Cert L0947Lo L0947Hi L0947Cq L0947Wq

def L0947W : Fin 6 → PInt := rad2W L0947Cert

theorem L0947W_le : ∀ i, (L0947Cert.wq i).toQ ≤ (L0947W i).toQ := rad2W_le _

theorem L0947W_nonneg : ∀ i, 0 ≤ (L0947Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0947Wq i).toQ := by fin_cases i <;> norm_num [L0947Wq, QR.toQ]
  exact h

theorem L0947Shape : L0947Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0947Hlo : ∀ i, ((L0947Lo i).toQ : ℝ) ≤ ((L0947Cq i).toQ : ℝ) := by
  intro i
  have h : (L0947Lo i).toQ ≤ (L0947Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0947Hhi : ∀ i, ((L0947Cq i).toQ : ℝ) ≤ ((L0947Hi i).toQ : ℝ) := by
  intro i
  have h : (L0947Cq i).toQ ≤ (L0947Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0947Hwlo : ∀ i, ((L0947Cq i).toQ : ℝ) - ((L0947Lo i).toQ : ℝ) ≤ ((L0947Wq i).toQ : ℝ) := by
  intro i
  have h : (L0947Cq i).toQ - (L0947Lo i).toQ ≤ (L0947Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0947Hwhi : ∀ i, ((L0947Hi i).toQ : ℝ) - ((L0947Cq i).toQ : ℝ) ≤ ((L0947Wq i).toQ : ℝ) := by
  intro i
  have h : (L0947Hi i).toQ - (L0947Cq i).toQ ≤ (L0947Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0947Ctx : NLCtx L0947Cert :=
  mkCtx L0947Cert L0947Hlo L0947Hhi L0947Hwlo L0947Hwhi

/-- **The packed terminal accepts `L0947`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0947Term : pCheckTerm L0947W L0947Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0947TermPos : ∀ x ∈ L0947Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0947Ctx) L0947W_le L0947W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0947Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0947Shape pshapes_len)
    L0947Shape hpos hfoldPS L0947Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0947Bank {x : Fin 6 → ℝ} (hx : x ∈ L0947Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0947TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0948 -/

def L0948Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0948Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0948Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0948Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0948Cert : NLICert6 := mkRad2Cert L0948Lo L0948Hi L0948Cq L0948Wq

def L0948W : Fin 6 → PInt := rad2W L0948Cert

theorem L0948W_le : ∀ i, (L0948Cert.wq i).toQ ≤ (L0948W i).toQ := rad2W_le _

theorem L0948W_nonneg : ∀ i, 0 ≤ (L0948Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0948Wq i).toQ := by fin_cases i <;> norm_num [L0948Wq, QR.toQ]
  exact h

theorem L0948Shape : L0948Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0948Hlo : ∀ i, ((L0948Lo i).toQ : ℝ) ≤ ((L0948Cq i).toQ : ℝ) := by
  intro i
  have h : (L0948Lo i).toQ ≤ (L0948Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0948Hhi : ∀ i, ((L0948Cq i).toQ : ℝ) ≤ ((L0948Hi i).toQ : ℝ) := by
  intro i
  have h : (L0948Cq i).toQ ≤ (L0948Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0948Hwlo : ∀ i, ((L0948Cq i).toQ : ℝ) - ((L0948Lo i).toQ : ℝ) ≤ ((L0948Wq i).toQ : ℝ) := by
  intro i
  have h : (L0948Cq i).toQ - (L0948Lo i).toQ ≤ (L0948Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0948Hwhi : ∀ i, ((L0948Hi i).toQ : ℝ) - ((L0948Cq i).toQ : ℝ) ≤ ((L0948Wq i).toQ : ℝ) := by
  intro i
  have h : (L0948Hi i).toQ - (L0948Cq i).toQ ≤ (L0948Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0948Ctx : NLCtx L0948Cert :=
  mkCtx L0948Cert L0948Hlo L0948Hhi L0948Hwlo L0948Hwhi

/-- **The packed terminal accepts `L0948`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0948Term : pCheckTerm L0948W L0948Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0948TermPos : ∀ x ∈ L0948Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0948Ctx) L0948W_le L0948W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0948Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0948Shape pshapes_len)
    L0948Shape hpos hfoldPS L0948Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0948Bank {x : Fin 6 → ℝ} (hx : x ∈ L0948Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0948TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0949 -/

def L0949Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0949Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0949Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0949Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0949Cert : NLICert6 := mkRad2Cert L0949Lo L0949Hi L0949Cq L0949Wq

def L0949W : Fin 6 → PInt := rad2W L0949Cert

theorem L0949W_le : ∀ i, (L0949Cert.wq i).toQ ≤ (L0949W i).toQ := rad2W_le _

theorem L0949W_nonneg : ∀ i, 0 ≤ (L0949Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0949Wq i).toQ := by fin_cases i <;> norm_num [L0949Wq, QR.toQ]
  exact h

theorem L0949Shape : L0949Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0949Hlo : ∀ i, ((L0949Lo i).toQ : ℝ) ≤ ((L0949Cq i).toQ : ℝ) := by
  intro i
  have h : (L0949Lo i).toQ ≤ (L0949Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0949Hhi : ∀ i, ((L0949Cq i).toQ : ℝ) ≤ ((L0949Hi i).toQ : ℝ) := by
  intro i
  have h : (L0949Cq i).toQ ≤ (L0949Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0949Hwlo : ∀ i, ((L0949Cq i).toQ : ℝ) - ((L0949Lo i).toQ : ℝ) ≤ ((L0949Wq i).toQ : ℝ) := by
  intro i
  have h : (L0949Cq i).toQ - (L0949Lo i).toQ ≤ (L0949Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0949Hwhi : ∀ i, ((L0949Hi i).toQ : ℝ) - ((L0949Cq i).toQ : ℝ) ≤ ((L0949Wq i).toQ : ℝ) := by
  intro i
  have h : (L0949Hi i).toQ - (L0949Cq i).toQ ≤ (L0949Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0949Ctx : NLCtx L0949Cert :=
  mkCtx L0949Cert L0949Hlo L0949Hhi L0949Hwlo L0949Hwhi

/-- **The packed terminal accepts `L0949`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0949Term : pCheckTerm L0949W L0949Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0949TermPos : ∀ x ∈ L0949Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0949Ctx) L0949W_le L0949W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0949Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0949Shape pshapes_len)
    L0949Shape hpos hfoldPS L0949Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0949Bank {x : Fin 6 → ℝ} (hx : x ∈ L0949Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0949TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0950 -/

def L0950Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0950Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0950Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0950Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0950Cert : NLICert6 := mkRad2Cert L0950Lo L0950Hi L0950Cq L0950Wq

def L0950W : Fin 6 → PInt := rad2W L0950Cert

theorem L0950W_le : ∀ i, (L0950Cert.wq i).toQ ≤ (L0950W i).toQ := rad2W_le _

theorem L0950W_nonneg : ∀ i, 0 ≤ (L0950Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0950Wq i).toQ := by fin_cases i <;> norm_num [L0950Wq, QR.toQ]
  exact h

theorem L0950Shape : L0950Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0950Hlo : ∀ i, ((L0950Lo i).toQ : ℝ) ≤ ((L0950Cq i).toQ : ℝ) := by
  intro i
  have h : (L0950Lo i).toQ ≤ (L0950Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0950Hhi : ∀ i, ((L0950Cq i).toQ : ℝ) ≤ ((L0950Hi i).toQ : ℝ) := by
  intro i
  have h : (L0950Cq i).toQ ≤ (L0950Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0950Hwlo : ∀ i, ((L0950Cq i).toQ : ℝ) - ((L0950Lo i).toQ : ℝ) ≤ ((L0950Wq i).toQ : ℝ) := by
  intro i
  have h : (L0950Cq i).toQ - (L0950Lo i).toQ ≤ (L0950Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0950Hwhi : ∀ i, ((L0950Hi i).toQ : ℝ) - ((L0950Cq i).toQ : ℝ) ≤ ((L0950Wq i).toQ : ℝ) := by
  intro i
  have h : (L0950Hi i).toQ - (L0950Cq i).toQ ≤ (L0950Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0950Ctx : NLCtx L0950Cert :=
  mkCtx L0950Cert L0950Hlo L0950Hhi L0950Hwlo L0950Hwhi

/-- **The packed terminal accepts `L0950`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0950Term : pCheckTerm L0950W L0950Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0950TermPos : ∀ x ∈ L0950Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0950Ctx) L0950W_le L0950W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0950Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0950Shape pshapes_len)
    L0950Shape hpos hfoldPS L0950Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0950Bank {x : Fin 6 → ℝ} (hx : x ∈ L0950Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0950TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0951 -/

def L0951Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0951Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0951Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L0951Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0951Cert : NLICert6 := mkRad2Cert L0951Lo L0951Hi L0951Cq L0951Wq

def L0951W : Fin 6 → PInt := rad2W L0951Cert

theorem L0951W_le : ∀ i, (L0951Cert.wq i).toQ ≤ (L0951W i).toQ := rad2W_le _

theorem L0951W_nonneg : ∀ i, 0 ≤ (L0951Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0951Wq i).toQ := by fin_cases i <;> norm_num [L0951Wq, QR.toQ]
  exact h

theorem L0951Shape : L0951Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0951Hlo : ∀ i, ((L0951Lo i).toQ : ℝ) ≤ ((L0951Cq i).toQ : ℝ) := by
  intro i
  have h : (L0951Lo i).toQ ≤ (L0951Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0951Hhi : ∀ i, ((L0951Cq i).toQ : ℝ) ≤ ((L0951Hi i).toQ : ℝ) := by
  intro i
  have h : (L0951Cq i).toQ ≤ (L0951Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0951Hwlo : ∀ i, ((L0951Cq i).toQ : ℝ) - ((L0951Lo i).toQ : ℝ) ≤ ((L0951Wq i).toQ : ℝ) := by
  intro i
  have h : (L0951Cq i).toQ - (L0951Lo i).toQ ≤ (L0951Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0951Hwhi : ∀ i, ((L0951Hi i).toQ : ℝ) - ((L0951Cq i).toQ : ℝ) ≤ ((L0951Wq i).toQ : ℝ) := by
  intro i
  have h : (L0951Hi i).toQ - (L0951Cq i).toQ ≤ (L0951Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0951Ctx : NLCtx L0951Cert :=
  mkCtx L0951Cert L0951Hlo L0951Hhi L0951Hwlo L0951Hwhi

/-- **The packed terminal accepts `L0951`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0951Term : pCheckTerm L0951W L0951Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0951TermPos : ∀ x ∈ L0951Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0951Ctx) L0951W_le L0951W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0951Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0951Shape pshapes_len)
    L0951Shape hpos hfoldPS L0951Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0951Bank {x : Fin 6 → ℝ} (hx : x ∈ L0951Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0951TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0952 -/

def L0952Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0952Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0952Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0952Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0952Cert : NLICert6 := mkRad2Cert L0952Lo L0952Hi L0952Cq L0952Wq

def L0952W : Fin 6 → PInt := rad2W L0952Cert

theorem L0952W_le : ∀ i, (L0952Cert.wq i).toQ ≤ (L0952W i).toQ := rad2W_le _

theorem L0952W_nonneg : ∀ i, 0 ≤ (L0952Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0952Wq i).toQ := by fin_cases i <;> norm_num [L0952Wq, QR.toQ]
  exact h

theorem L0952Shape : L0952Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0952Hlo : ∀ i, ((L0952Lo i).toQ : ℝ) ≤ ((L0952Cq i).toQ : ℝ) := by
  intro i
  have h : (L0952Lo i).toQ ≤ (L0952Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0952Hhi : ∀ i, ((L0952Cq i).toQ : ℝ) ≤ ((L0952Hi i).toQ : ℝ) := by
  intro i
  have h : (L0952Cq i).toQ ≤ (L0952Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0952Hwlo : ∀ i, ((L0952Cq i).toQ : ℝ) - ((L0952Lo i).toQ : ℝ) ≤ ((L0952Wq i).toQ : ℝ) := by
  intro i
  have h : (L0952Cq i).toQ - (L0952Lo i).toQ ≤ (L0952Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0952Hwhi : ∀ i, ((L0952Hi i).toQ : ℝ) - ((L0952Cq i).toQ : ℝ) ≤ ((L0952Wq i).toQ : ℝ) := by
  intro i
  have h : (L0952Hi i).toQ - (L0952Cq i).toQ ≤ (L0952Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0952Ctx : NLCtx L0952Cert :=
  mkCtx L0952Cert L0952Hlo L0952Hhi L0952Hwlo L0952Hwhi

/-- **The packed terminal accepts `L0952`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0952Term : pCheckTerm L0952W L0952Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0952TermPos : ∀ x ∈ L0952Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0952Ctx) L0952W_le L0952W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0952Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0952Shape pshapes_len)
    L0952Shape hpos hfoldPS L0952Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0952Bank {x : Fin 6 → ℝ} (hx : x ∈ L0952Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0952TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0953 -/

def L0953Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(202897 : Int), 99999⟩]
def L0953Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0953Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(408691 : Int), 199999⟩]
def L0953Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0953Cert : NLICert6 := mkRad2Cert L0953Lo L0953Hi L0953Cq L0953Wq

def L0953W : Fin 6 → PInt := rad2W L0953Cert

theorem L0953W_le : ∀ i, (L0953Cert.wq i).toQ ≤ (L0953W i).toQ := rad2W_le _

theorem L0953W_nonneg : ∀ i, 0 ≤ (L0953Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0953Wq i).toQ := by fin_cases i <;> norm_num [L0953Wq, QR.toQ]
  exact h

theorem L0953Shape : L0953Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0953Hlo : ∀ i, ((L0953Lo i).toQ : ℝ) ≤ ((L0953Cq i).toQ : ℝ) := by
  intro i
  have h : (L0953Lo i).toQ ≤ (L0953Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0953Hhi : ∀ i, ((L0953Cq i).toQ : ℝ) ≤ ((L0953Hi i).toQ : ℝ) := by
  intro i
  have h : (L0953Cq i).toQ ≤ (L0953Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0953Hwlo : ∀ i, ((L0953Cq i).toQ : ℝ) - ((L0953Lo i).toQ : ℝ) ≤ ((L0953Wq i).toQ : ℝ) := by
  intro i
  have h : (L0953Cq i).toQ - (L0953Lo i).toQ ≤ (L0953Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0953Hwhi : ∀ i, ((L0953Hi i).toQ : ℝ) - ((L0953Cq i).toQ : ℝ) ≤ ((L0953Wq i).toQ : ℝ) := by
  intro i
  have h : (L0953Hi i).toQ - (L0953Cq i).toQ ≤ (L0953Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0953Ctx : NLCtx L0953Cert :=
  mkCtx L0953Cert L0953Hlo L0953Hhi L0953Hwlo L0953Hwhi

/-- **The packed terminal accepts `L0953`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0953Term : pCheckTerm L0953W L0953Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0953TermPos : ∀ x ∈ L0953Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0953Ctx) L0953W_le L0953W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0953Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0953Shape pshapes_len)
    L0953Shape hpos hfoldPS L0953Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0953Bank {x : Fin 6 → ℝ} (hx : x ∈ L0953Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0953TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0954 -/

def L0954Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0954Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0954Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0954Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0954Cert : NLICert6 := mkRad2Cert L0954Lo L0954Hi L0954Cq L0954Wq

def L0954W : Fin 6 → PInt := rad2W L0954Cert

theorem L0954W_le : ∀ i, (L0954Cert.wq i).toQ ≤ (L0954W i).toQ := rad2W_le _

theorem L0954W_nonneg : ∀ i, 0 ≤ (L0954Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0954Wq i).toQ := by fin_cases i <;> norm_num [L0954Wq, QR.toQ]
  exact h

theorem L0954Shape : L0954Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0954Hlo : ∀ i, ((L0954Lo i).toQ : ℝ) ≤ ((L0954Cq i).toQ : ℝ) := by
  intro i
  have h : (L0954Lo i).toQ ≤ (L0954Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0954Hhi : ∀ i, ((L0954Cq i).toQ : ℝ) ≤ ((L0954Hi i).toQ : ℝ) := by
  intro i
  have h : (L0954Cq i).toQ ≤ (L0954Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0954Hwlo : ∀ i, ((L0954Cq i).toQ : ℝ) - ((L0954Lo i).toQ : ℝ) ≤ ((L0954Wq i).toQ : ℝ) := by
  intro i
  have h : (L0954Cq i).toQ - (L0954Lo i).toQ ≤ (L0954Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0954Hwhi : ∀ i, ((L0954Hi i).toQ : ℝ) - ((L0954Cq i).toQ : ℝ) ≤ ((L0954Wq i).toQ : ℝ) := by
  intro i
  have h : (L0954Hi i).toQ - (L0954Cq i).toQ ≤ (L0954Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0954Ctx : NLCtx L0954Cert :=
  mkCtx L0954Cert L0954Hlo L0954Hhi L0954Hwlo L0954Hwhi

/-- **The packed terminal accepts `L0954`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0954Term : pCheckTerm L0954W L0954Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0954TermPos : ∀ x ∈ L0954Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0954Ctx) L0954W_le L0954W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0954Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0954Shape pshapes_len)
    L0954Shape hpos hfoldPS L0954Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0954Bank {x : Fin 6 → ℝ} (hx : x ∈ L0954Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0954TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0955 -/

def L0955Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0955Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0955Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0955Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0955Cert : NLICert6 := mkRad2Cert L0955Lo L0955Hi L0955Cq L0955Wq

def L0955W : Fin 6 → PInt := rad2W L0955Cert

theorem L0955W_le : ∀ i, (L0955Cert.wq i).toQ ≤ (L0955W i).toQ := rad2W_le _

theorem L0955W_nonneg : ∀ i, 0 ≤ (L0955Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0955Wq i).toQ := by fin_cases i <;> norm_num [L0955Wq, QR.toQ]
  exact h

theorem L0955Shape : L0955Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0955Hlo : ∀ i, ((L0955Lo i).toQ : ℝ) ≤ ((L0955Cq i).toQ : ℝ) := by
  intro i
  have h : (L0955Lo i).toQ ≤ (L0955Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0955Hhi : ∀ i, ((L0955Cq i).toQ : ℝ) ≤ ((L0955Hi i).toQ : ℝ) := by
  intro i
  have h : (L0955Cq i).toQ ≤ (L0955Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0955Hwlo : ∀ i, ((L0955Cq i).toQ : ℝ) - ((L0955Lo i).toQ : ℝ) ≤ ((L0955Wq i).toQ : ℝ) := by
  intro i
  have h : (L0955Cq i).toQ - (L0955Lo i).toQ ≤ (L0955Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0955Hwhi : ∀ i, ((L0955Hi i).toQ : ℝ) - ((L0955Cq i).toQ : ℝ) ≤ ((L0955Wq i).toQ : ℝ) := by
  intro i
  have h : (L0955Hi i).toQ - (L0955Cq i).toQ ≤ (L0955Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0955Ctx : NLCtx L0955Cert :=
  mkCtx L0955Cert L0955Hlo L0955Hhi L0955Hwlo L0955Hwhi

/-- **The packed terminal accepts `L0955`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0955Term : pCheckTerm L0955W L0955Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0955TermPos : ∀ x ∈ L0955Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0955Ctx) L0955W_le L0955W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0955Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0955Shape pshapes_len)
    L0955Shape hpos hfoldPS L0955Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0955Bank {x : Fin 6 → ℝ} (hx : x ∈ L0955Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0955TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0956 -/

def L0956Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0956Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0956Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0956Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0956Cert : NLICert6 := mkRad2Cert L0956Lo L0956Hi L0956Cq L0956Wq

def L0956W : Fin 6 → PInt := rad2W L0956Cert

theorem L0956W_le : ∀ i, (L0956Cert.wq i).toQ ≤ (L0956W i).toQ := rad2W_le _

theorem L0956W_nonneg : ∀ i, 0 ≤ (L0956Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0956Wq i).toQ := by fin_cases i <;> norm_num [L0956Wq, QR.toQ]
  exact h

theorem L0956Shape : L0956Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0956Hlo : ∀ i, ((L0956Lo i).toQ : ℝ) ≤ ((L0956Cq i).toQ : ℝ) := by
  intro i
  have h : (L0956Lo i).toQ ≤ (L0956Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0956Hhi : ∀ i, ((L0956Cq i).toQ : ℝ) ≤ ((L0956Hi i).toQ : ℝ) := by
  intro i
  have h : (L0956Cq i).toQ ≤ (L0956Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0956Hwlo : ∀ i, ((L0956Cq i).toQ : ℝ) - ((L0956Lo i).toQ : ℝ) ≤ ((L0956Wq i).toQ : ℝ) := by
  intro i
  have h : (L0956Cq i).toQ - (L0956Lo i).toQ ≤ (L0956Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0956Hwhi : ∀ i, ((L0956Hi i).toQ : ℝ) - ((L0956Cq i).toQ : ℝ) ≤ ((L0956Wq i).toQ : ℝ) := by
  intro i
  have h : (L0956Hi i).toQ - (L0956Cq i).toQ ≤ (L0956Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0956Ctx : NLCtx L0956Cert :=
  mkCtx L0956Cert L0956Hlo L0956Hhi L0956Hwlo L0956Hwhi

/-- **The packed terminal accepts `L0956`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0956Term : pCheckTerm L0956W L0956Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0956TermPos : ∀ x ∈ L0956Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0956Ctx) L0956W_le L0956W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0956Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0956Shape pshapes_len)
    L0956Shape hpos hfoldPS L0956Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0956Bank {x : Fin 6 → ℝ} (hx : x ∈ L0956Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0956TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0957 -/

def L0957Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0957Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0957Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0957Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0957Cert : NLICert6 := mkRad2Cert L0957Lo L0957Hi L0957Cq L0957Wq

def L0957W : Fin 6 → PInt := rad2W L0957Cert

theorem L0957W_le : ∀ i, (L0957Cert.wq i).toQ ≤ (L0957W i).toQ := rad2W_le _

theorem L0957W_nonneg : ∀ i, 0 ≤ (L0957Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0957Wq i).toQ := by fin_cases i <;> norm_num [L0957Wq, QR.toQ]
  exact h

theorem L0957Shape : L0957Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0957Hlo : ∀ i, ((L0957Lo i).toQ : ℝ) ≤ ((L0957Cq i).toQ : ℝ) := by
  intro i
  have h : (L0957Lo i).toQ ≤ (L0957Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0957Hhi : ∀ i, ((L0957Cq i).toQ : ℝ) ≤ ((L0957Hi i).toQ : ℝ) := by
  intro i
  have h : (L0957Cq i).toQ ≤ (L0957Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0957Hwlo : ∀ i, ((L0957Cq i).toQ : ℝ) - ((L0957Lo i).toQ : ℝ) ≤ ((L0957Wq i).toQ : ℝ) := by
  intro i
  have h : (L0957Cq i).toQ - (L0957Lo i).toQ ≤ (L0957Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0957Hwhi : ∀ i, ((L0957Hi i).toQ : ℝ) - ((L0957Cq i).toQ : ℝ) ≤ ((L0957Wq i).toQ : ℝ) := by
  intro i
  have h : (L0957Hi i).toQ - (L0957Cq i).toQ ≤ (L0957Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0957Ctx : NLCtx L0957Cert :=
  mkCtx L0957Cert L0957Hlo L0957Hhi L0957Hwlo L0957Hwhi

/-- **The packed terminal accepts `L0957`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0957Term : pCheckTerm L0957W L0957Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0957TermPos : ∀ x ∈ L0957Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0957Ctx) L0957W_le L0957W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0957Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0957Shape pshapes_len)
    L0957Shape hpos hfoldPS L0957Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0957Bank {x : Fin 6 → ℝ} (hx : x ∈ L0957Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0957TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0958 -/

def L0958Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0958Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L0958Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0958Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0958Cert : NLICert6 := mkRad2Cert L0958Lo L0958Hi L0958Cq L0958Wq

def L0958W : Fin 6 → PInt := rad2W L0958Cert

theorem L0958W_le : ∀ i, (L0958Cert.wq i).toQ ≤ (L0958W i).toQ := rad2W_le _

theorem L0958W_nonneg : ∀ i, 0 ≤ (L0958Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0958Wq i).toQ := by fin_cases i <;> norm_num [L0958Wq, QR.toQ]
  exact h

theorem L0958Shape : L0958Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0958Hlo : ∀ i, ((L0958Lo i).toQ : ℝ) ≤ ((L0958Cq i).toQ : ℝ) := by
  intro i
  have h : (L0958Lo i).toQ ≤ (L0958Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0958Hhi : ∀ i, ((L0958Cq i).toQ : ℝ) ≤ ((L0958Hi i).toQ : ℝ) := by
  intro i
  have h : (L0958Cq i).toQ ≤ (L0958Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0958Hwlo : ∀ i, ((L0958Cq i).toQ : ℝ) - ((L0958Lo i).toQ : ℝ) ≤ ((L0958Wq i).toQ : ℝ) := by
  intro i
  have h : (L0958Cq i).toQ - (L0958Lo i).toQ ≤ (L0958Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0958Hwhi : ∀ i, ((L0958Hi i).toQ : ℝ) - ((L0958Cq i).toQ : ℝ) ≤ ((L0958Wq i).toQ : ℝ) := by
  intro i
  have h : (L0958Hi i).toQ - (L0958Cq i).toQ ≤ (L0958Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0958Ctx : NLCtx L0958Cert :=
  mkCtx L0958Cert L0958Hlo L0958Hhi L0958Hwlo L0958Hwhi

/-- **The packed terminal accepts `L0958`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0958Term : pCheckTerm L0958W L0958Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0958TermPos : ∀ x ∈ L0958Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0958Ctx) L0958W_le L0958W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0958Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0958Shape pshapes_len)
    L0958Shape hpos hfoldPS L0958Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0958Bank {x : Fin 6 → ℝ} (hx : x ∈ L0958Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0958TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0959 -/

def L0959Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L0959Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0959Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L0959Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0959Cert : NLICert6 := mkRad2Cert L0959Lo L0959Hi L0959Cq L0959Wq

def L0959W : Fin 6 → PInt := rad2W L0959Cert

theorem L0959W_le : ∀ i, (L0959Cert.wq i).toQ ≤ (L0959W i).toQ := rad2W_le _

theorem L0959W_nonneg : ∀ i, 0 ≤ (L0959Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0959Wq i).toQ := by fin_cases i <;> norm_num [L0959Wq, QR.toQ]
  exact h

theorem L0959Shape : L0959Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0959Hlo : ∀ i, ((L0959Lo i).toQ : ℝ) ≤ ((L0959Cq i).toQ : ℝ) := by
  intro i
  have h : (L0959Lo i).toQ ≤ (L0959Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0959Hhi : ∀ i, ((L0959Cq i).toQ : ℝ) ≤ ((L0959Hi i).toQ : ℝ) := by
  intro i
  have h : (L0959Cq i).toQ ≤ (L0959Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0959Hwlo : ∀ i, ((L0959Cq i).toQ : ℝ) - ((L0959Lo i).toQ : ℝ) ≤ ((L0959Wq i).toQ : ℝ) := by
  intro i
  have h : (L0959Cq i).toQ - (L0959Lo i).toQ ≤ (L0959Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0959Hwhi : ∀ i, ((L0959Hi i).toQ : ℝ) - ((L0959Cq i).toQ : ℝ) ≤ ((L0959Wq i).toQ : ℝ) := by
  intro i
  have h : (L0959Hi i).toQ - (L0959Cq i).toQ ≤ (L0959Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0959Ctx : NLCtx L0959Cert :=
  mkCtx L0959Cert L0959Hlo L0959Hhi L0959Hwlo L0959Hwhi

/-- **The packed terminal accepts `L0959`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0959Term : pCheckTerm L0959W L0959Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0959TermPos : ∀ x ∈ L0959Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0959Ctx) L0959W_le L0959W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0959Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0959Shape pshapes_len)
    L0959Shape hpos hfoldPS L0959Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0959Bank {x : Fin 6 → ℝ} (hx : x ∈ L0959Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0959TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
