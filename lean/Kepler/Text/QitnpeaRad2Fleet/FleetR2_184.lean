/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_184 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2944 -/

def L2944Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2944Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2944Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2944Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2944Cert : NLICert6 := mkRad2Cert L2944Lo L2944Hi L2944Cq L2944Wq

def L2944W : Fin 6 → PInt := rad2W L2944Cert

theorem L2944W_le : ∀ i, (L2944Cert.wq i).toQ ≤ (L2944W i).toQ := rad2W_le _

theorem L2944W_nonneg : ∀ i, 0 ≤ (L2944Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2944Wq i).toQ := by fin_cases i <;> norm_num [L2944Wq, QR.toQ]
  exact h

theorem L2944Shape : L2944Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2944Hlo : ∀ i, ((L2944Lo i).toQ : ℝ) ≤ ((L2944Cq i).toQ : ℝ) := by
  intro i
  have h : (L2944Lo i).toQ ≤ (L2944Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2944Hhi : ∀ i, ((L2944Cq i).toQ : ℝ) ≤ ((L2944Hi i).toQ : ℝ) := by
  intro i
  have h : (L2944Cq i).toQ ≤ (L2944Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2944Hwlo : ∀ i, ((L2944Cq i).toQ : ℝ) - ((L2944Lo i).toQ : ℝ) ≤ ((L2944Wq i).toQ : ℝ) := by
  intro i
  have h : (L2944Cq i).toQ - (L2944Lo i).toQ ≤ (L2944Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2944Hwhi : ∀ i, ((L2944Hi i).toQ : ℝ) - ((L2944Cq i).toQ : ℝ) ≤ ((L2944Wq i).toQ : ℝ) := by
  intro i
  have h : (L2944Hi i).toQ - (L2944Cq i).toQ ≤ (L2944Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2944Ctx : NLCtx L2944Cert :=
  mkCtx L2944Cert L2944Hlo L2944Hhi L2944Hwlo L2944Hwhi

/-- **The packed terminal accepts `L2944`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2944Term : pCheckTerm L2944W L2944Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2944TermPos : ∀ x ∈ L2944Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2944Ctx) L2944W_le L2944W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2944Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2944Shape pshapes_len)
    L2944Shape hpos hfoldPS L2944Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2944Bank {x : Fin 6 → ℝ} (hx : x ∈ L2944Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2944TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2945 -/

def L2945Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2945Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2945Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2945Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2945Cert : NLICert6 := mkRad2Cert L2945Lo L2945Hi L2945Cq L2945Wq

def L2945W : Fin 6 → PInt := rad2W L2945Cert

theorem L2945W_le : ∀ i, (L2945Cert.wq i).toQ ≤ (L2945W i).toQ := rad2W_le _

theorem L2945W_nonneg : ∀ i, 0 ≤ (L2945Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2945Wq i).toQ := by fin_cases i <;> norm_num [L2945Wq, QR.toQ]
  exact h

theorem L2945Shape : L2945Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2945Hlo : ∀ i, ((L2945Lo i).toQ : ℝ) ≤ ((L2945Cq i).toQ : ℝ) := by
  intro i
  have h : (L2945Lo i).toQ ≤ (L2945Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2945Hhi : ∀ i, ((L2945Cq i).toQ : ℝ) ≤ ((L2945Hi i).toQ : ℝ) := by
  intro i
  have h : (L2945Cq i).toQ ≤ (L2945Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2945Hwlo : ∀ i, ((L2945Cq i).toQ : ℝ) - ((L2945Lo i).toQ : ℝ) ≤ ((L2945Wq i).toQ : ℝ) := by
  intro i
  have h : (L2945Cq i).toQ - (L2945Lo i).toQ ≤ (L2945Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2945Hwhi : ∀ i, ((L2945Hi i).toQ : ℝ) - ((L2945Cq i).toQ : ℝ) ≤ ((L2945Wq i).toQ : ℝ) := by
  intro i
  have h : (L2945Hi i).toQ - (L2945Cq i).toQ ≤ (L2945Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2945Ctx : NLCtx L2945Cert :=
  mkCtx L2945Cert L2945Hlo L2945Hhi L2945Hwlo L2945Hwhi

/-- **The packed terminal accepts `L2945`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2945Term : pCheckTerm L2945W L2945Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2945TermPos : ∀ x ∈ L2945Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2945Ctx) L2945W_le L2945W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2945Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2945Shape pshapes_len)
    L2945Shape hpos hfoldPS L2945Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2945Bank {x : Fin 6 → ℝ} (hx : x ∈ L2945Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2945TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2946 -/

def L2946Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2946Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2946Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2946Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2946Cert : NLICert6 := mkRad2Cert L2946Lo L2946Hi L2946Cq L2946Wq

def L2946W : Fin 6 → PInt := rad2W L2946Cert

theorem L2946W_le : ∀ i, (L2946Cert.wq i).toQ ≤ (L2946W i).toQ := rad2W_le _

theorem L2946W_nonneg : ∀ i, 0 ≤ (L2946Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2946Wq i).toQ := by fin_cases i <;> norm_num [L2946Wq, QR.toQ]
  exact h

theorem L2946Shape : L2946Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2946Hlo : ∀ i, ((L2946Lo i).toQ : ℝ) ≤ ((L2946Cq i).toQ : ℝ) := by
  intro i
  have h : (L2946Lo i).toQ ≤ (L2946Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2946Hhi : ∀ i, ((L2946Cq i).toQ : ℝ) ≤ ((L2946Hi i).toQ : ℝ) := by
  intro i
  have h : (L2946Cq i).toQ ≤ (L2946Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2946Hwlo : ∀ i, ((L2946Cq i).toQ : ℝ) - ((L2946Lo i).toQ : ℝ) ≤ ((L2946Wq i).toQ : ℝ) := by
  intro i
  have h : (L2946Cq i).toQ - (L2946Lo i).toQ ≤ (L2946Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2946Hwhi : ∀ i, ((L2946Hi i).toQ : ℝ) - ((L2946Cq i).toQ : ℝ) ≤ ((L2946Wq i).toQ : ℝ) := by
  intro i
  have h : (L2946Hi i).toQ - (L2946Cq i).toQ ≤ (L2946Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2946Ctx : NLCtx L2946Cert :=
  mkCtx L2946Cert L2946Hlo L2946Hhi L2946Hwlo L2946Hwhi

/-- **The packed terminal accepts `L2946`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2946Term : pCheckTerm L2946W L2946Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2946TermPos : ∀ x ∈ L2946Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2946Ctx) L2946W_le L2946W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2946Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2946Shape pshapes_len)
    L2946Shape hpos hfoldPS L2946Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2946Bank {x : Fin 6 → ℝ} (hx : x ∈ L2946Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2946TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2947 -/

def L2947Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2947Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2947Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2947Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2947Cert : NLICert6 := mkRad2Cert L2947Lo L2947Hi L2947Cq L2947Wq

def L2947W : Fin 6 → PInt := rad2W L2947Cert

theorem L2947W_le : ∀ i, (L2947Cert.wq i).toQ ≤ (L2947W i).toQ := rad2W_le _

theorem L2947W_nonneg : ∀ i, 0 ≤ (L2947Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2947Wq i).toQ := by fin_cases i <;> norm_num [L2947Wq, QR.toQ]
  exact h

theorem L2947Shape : L2947Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2947Hlo : ∀ i, ((L2947Lo i).toQ : ℝ) ≤ ((L2947Cq i).toQ : ℝ) := by
  intro i
  have h : (L2947Lo i).toQ ≤ (L2947Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2947Hhi : ∀ i, ((L2947Cq i).toQ : ℝ) ≤ ((L2947Hi i).toQ : ℝ) := by
  intro i
  have h : (L2947Cq i).toQ ≤ (L2947Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2947Hwlo : ∀ i, ((L2947Cq i).toQ : ℝ) - ((L2947Lo i).toQ : ℝ) ≤ ((L2947Wq i).toQ : ℝ) := by
  intro i
  have h : (L2947Cq i).toQ - (L2947Lo i).toQ ≤ (L2947Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2947Hwhi : ∀ i, ((L2947Hi i).toQ : ℝ) - ((L2947Cq i).toQ : ℝ) ≤ ((L2947Wq i).toQ : ℝ) := by
  intro i
  have h : (L2947Hi i).toQ - (L2947Cq i).toQ ≤ (L2947Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2947Ctx : NLCtx L2947Cert :=
  mkCtx L2947Cert L2947Hlo L2947Hhi L2947Hwlo L2947Hwhi

/-- **The packed terminal accepts `L2947`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2947Term : pCheckTerm L2947W L2947Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2947TermPos : ∀ x ∈ L2947Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2947Ctx) L2947W_le L2947W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2947Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2947Shape pshapes_len)
    L2947Shape hpos hfoldPS L2947Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2947Bank {x : Fin 6 → ℝ} (hx : x ∈ L2947Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2947TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2948 -/

def L2948Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2948Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2948Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2948Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2948Cert : NLICert6 := mkRad2Cert L2948Lo L2948Hi L2948Cq L2948Wq

def L2948W : Fin 6 → PInt := rad2W L2948Cert

theorem L2948W_le : ∀ i, (L2948Cert.wq i).toQ ≤ (L2948W i).toQ := rad2W_le _

theorem L2948W_nonneg : ∀ i, 0 ≤ (L2948Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2948Wq i).toQ := by fin_cases i <;> norm_num [L2948Wq, QR.toQ]
  exact h

theorem L2948Shape : L2948Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2948Hlo : ∀ i, ((L2948Lo i).toQ : ℝ) ≤ ((L2948Cq i).toQ : ℝ) := by
  intro i
  have h : (L2948Lo i).toQ ≤ (L2948Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2948Hhi : ∀ i, ((L2948Cq i).toQ : ℝ) ≤ ((L2948Hi i).toQ : ℝ) := by
  intro i
  have h : (L2948Cq i).toQ ≤ (L2948Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2948Hwlo : ∀ i, ((L2948Cq i).toQ : ℝ) - ((L2948Lo i).toQ : ℝ) ≤ ((L2948Wq i).toQ : ℝ) := by
  intro i
  have h : (L2948Cq i).toQ - (L2948Lo i).toQ ≤ (L2948Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2948Hwhi : ∀ i, ((L2948Hi i).toQ : ℝ) - ((L2948Cq i).toQ : ℝ) ≤ ((L2948Wq i).toQ : ℝ) := by
  intro i
  have h : (L2948Hi i).toQ - (L2948Cq i).toQ ≤ (L2948Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2948Ctx : NLCtx L2948Cert :=
  mkCtx L2948Cert L2948Hlo L2948Hhi L2948Hwlo L2948Hwhi

/-- **The packed terminal accepts `L2948`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2948Term : pCheckTerm L2948W L2948Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2948TermPos : ∀ x ∈ L2948Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2948Ctx) L2948W_le L2948W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2948Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2948Shape pshapes_len)
    L2948Shape hpos hfoldPS L2948Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2948Bank {x : Fin 6 → ℝ} (hx : x ∈ L2948Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2948TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2949 -/

def L2949Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2949Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2949Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2949Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2949Cert : NLICert6 := mkRad2Cert L2949Lo L2949Hi L2949Cq L2949Wq

def L2949W : Fin 6 → PInt := rad2W L2949Cert

theorem L2949W_le : ∀ i, (L2949Cert.wq i).toQ ≤ (L2949W i).toQ := rad2W_le _

theorem L2949W_nonneg : ∀ i, 0 ≤ (L2949Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2949Wq i).toQ := by fin_cases i <;> norm_num [L2949Wq, QR.toQ]
  exact h

theorem L2949Shape : L2949Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2949Hlo : ∀ i, ((L2949Lo i).toQ : ℝ) ≤ ((L2949Cq i).toQ : ℝ) := by
  intro i
  have h : (L2949Lo i).toQ ≤ (L2949Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2949Hhi : ∀ i, ((L2949Cq i).toQ : ℝ) ≤ ((L2949Hi i).toQ : ℝ) := by
  intro i
  have h : (L2949Cq i).toQ ≤ (L2949Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2949Hwlo : ∀ i, ((L2949Cq i).toQ : ℝ) - ((L2949Lo i).toQ : ℝ) ≤ ((L2949Wq i).toQ : ℝ) := by
  intro i
  have h : (L2949Cq i).toQ - (L2949Lo i).toQ ≤ (L2949Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2949Hwhi : ∀ i, ((L2949Hi i).toQ : ℝ) - ((L2949Cq i).toQ : ℝ) ≤ ((L2949Wq i).toQ : ℝ) := by
  intro i
  have h : (L2949Hi i).toQ - (L2949Cq i).toQ ≤ (L2949Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2949Ctx : NLCtx L2949Cert :=
  mkCtx L2949Cert L2949Hlo L2949Hhi L2949Hwlo L2949Hwhi

/-- **The packed terminal accepts `L2949`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2949Term : pCheckTerm L2949W L2949Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2949TermPos : ∀ x ∈ L2949Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2949Ctx) L2949W_le L2949W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2949Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2949Shape pshapes_len)
    L2949Shape hpos hfoldPS L2949Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2949Bank {x : Fin 6 → ℝ} (hx : x ∈ L2949Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2949TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2950 -/

def L2950Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2950Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2950Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2950Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2950Cert : NLICert6 := mkRad2Cert L2950Lo L2950Hi L2950Cq L2950Wq

def L2950W : Fin 6 → PInt := rad2W L2950Cert

theorem L2950W_le : ∀ i, (L2950Cert.wq i).toQ ≤ (L2950W i).toQ := rad2W_le _

theorem L2950W_nonneg : ∀ i, 0 ≤ (L2950Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2950Wq i).toQ := by fin_cases i <;> norm_num [L2950Wq, QR.toQ]
  exact h

theorem L2950Shape : L2950Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2950Hlo : ∀ i, ((L2950Lo i).toQ : ℝ) ≤ ((L2950Cq i).toQ : ℝ) := by
  intro i
  have h : (L2950Lo i).toQ ≤ (L2950Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2950Hhi : ∀ i, ((L2950Cq i).toQ : ℝ) ≤ ((L2950Hi i).toQ : ℝ) := by
  intro i
  have h : (L2950Cq i).toQ ≤ (L2950Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2950Hwlo : ∀ i, ((L2950Cq i).toQ : ℝ) - ((L2950Lo i).toQ : ℝ) ≤ ((L2950Wq i).toQ : ℝ) := by
  intro i
  have h : (L2950Cq i).toQ - (L2950Lo i).toQ ≤ (L2950Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2950Hwhi : ∀ i, ((L2950Hi i).toQ : ℝ) - ((L2950Cq i).toQ : ℝ) ≤ ((L2950Wq i).toQ : ℝ) := by
  intro i
  have h : (L2950Hi i).toQ - (L2950Cq i).toQ ≤ (L2950Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2950Ctx : NLCtx L2950Cert :=
  mkCtx L2950Cert L2950Hlo L2950Hhi L2950Hwlo L2950Hwhi

/-- **The packed terminal accepts `L2950`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2950Term : pCheckTerm L2950W L2950Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2950TermPos : ∀ x ∈ L2950Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2950Ctx) L2950W_le L2950W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2950Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2950Shape pshapes_len)
    L2950Shape hpos hfoldPS L2950Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2950Bank {x : Fin 6 → ℝ} (hx : x ∈ L2950Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2950TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2951 -/

def L2951Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2951Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2951Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2951Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2951Cert : NLICert6 := mkRad2Cert L2951Lo L2951Hi L2951Cq L2951Wq

def L2951W : Fin 6 → PInt := rad2W L2951Cert

theorem L2951W_le : ∀ i, (L2951Cert.wq i).toQ ≤ (L2951W i).toQ := rad2W_le _

theorem L2951W_nonneg : ∀ i, 0 ≤ (L2951Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2951Wq i).toQ := by fin_cases i <;> norm_num [L2951Wq, QR.toQ]
  exact h

theorem L2951Shape : L2951Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2951Hlo : ∀ i, ((L2951Lo i).toQ : ℝ) ≤ ((L2951Cq i).toQ : ℝ) := by
  intro i
  have h : (L2951Lo i).toQ ≤ (L2951Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2951Hhi : ∀ i, ((L2951Cq i).toQ : ℝ) ≤ ((L2951Hi i).toQ : ℝ) := by
  intro i
  have h : (L2951Cq i).toQ ≤ (L2951Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2951Hwlo : ∀ i, ((L2951Cq i).toQ : ℝ) - ((L2951Lo i).toQ : ℝ) ≤ ((L2951Wq i).toQ : ℝ) := by
  intro i
  have h : (L2951Cq i).toQ - (L2951Lo i).toQ ≤ (L2951Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2951Hwhi : ∀ i, ((L2951Hi i).toQ : ℝ) - ((L2951Cq i).toQ : ℝ) ≤ ((L2951Wq i).toQ : ℝ) := by
  intro i
  have h : (L2951Hi i).toQ - (L2951Cq i).toQ ≤ (L2951Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2951Ctx : NLCtx L2951Cert :=
  mkCtx L2951Cert L2951Hlo L2951Hhi L2951Hwlo L2951Hwhi

/-- **The packed terminal accepts `L2951`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2951Term : pCheckTerm L2951W L2951Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2951TermPos : ∀ x ∈ L2951Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2951Ctx) L2951W_le L2951W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2951Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2951Shape pshapes_len)
    L2951Shape hpos hfoldPS L2951Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2951Bank {x : Fin 6 → ℝ} (hx : x ∈ L2951Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2951TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2952 -/

def L2952Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2952Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2952Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2952Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2952Cert : NLICert6 := mkRad2Cert L2952Lo L2952Hi L2952Cq L2952Wq

def L2952W : Fin 6 → PInt := rad2W L2952Cert

theorem L2952W_le : ∀ i, (L2952Cert.wq i).toQ ≤ (L2952W i).toQ := rad2W_le _

theorem L2952W_nonneg : ∀ i, 0 ≤ (L2952Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2952Wq i).toQ := by fin_cases i <;> norm_num [L2952Wq, QR.toQ]
  exact h

theorem L2952Shape : L2952Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2952Hlo : ∀ i, ((L2952Lo i).toQ : ℝ) ≤ ((L2952Cq i).toQ : ℝ) := by
  intro i
  have h : (L2952Lo i).toQ ≤ (L2952Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2952Hhi : ∀ i, ((L2952Cq i).toQ : ℝ) ≤ ((L2952Hi i).toQ : ℝ) := by
  intro i
  have h : (L2952Cq i).toQ ≤ (L2952Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2952Hwlo : ∀ i, ((L2952Cq i).toQ : ℝ) - ((L2952Lo i).toQ : ℝ) ≤ ((L2952Wq i).toQ : ℝ) := by
  intro i
  have h : (L2952Cq i).toQ - (L2952Lo i).toQ ≤ (L2952Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2952Hwhi : ∀ i, ((L2952Hi i).toQ : ℝ) - ((L2952Cq i).toQ : ℝ) ≤ ((L2952Wq i).toQ : ℝ) := by
  intro i
  have h : (L2952Hi i).toQ - (L2952Cq i).toQ ≤ (L2952Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2952Ctx : NLCtx L2952Cert :=
  mkCtx L2952Cert L2952Hlo L2952Hhi L2952Hwlo L2952Hwhi

/-- **The packed terminal accepts `L2952`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2952Term : pCheckTerm L2952W L2952Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2952TermPos : ∀ x ∈ L2952Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2952Ctx) L2952W_le L2952W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2952Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2952Shape pshapes_len)
    L2952Shape hpos hfoldPS L2952Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2952Bank {x : Fin 6 → ℝ} (hx : x ∈ L2952Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2952TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2953 -/

def L2953Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2953Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2953Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2953Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2953Cert : NLICert6 := mkRad2Cert L2953Lo L2953Hi L2953Cq L2953Wq

def L2953W : Fin 6 → PInt := rad2W L2953Cert

theorem L2953W_le : ∀ i, (L2953Cert.wq i).toQ ≤ (L2953W i).toQ := rad2W_le _

theorem L2953W_nonneg : ∀ i, 0 ≤ (L2953Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2953Wq i).toQ := by fin_cases i <;> norm_num [L2953Wq, QR.toQ]
  exact h

theorem L2953Shape : L2953Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2953Hlo : ∀ i, ((L2953Lo i).toQ : ℝ) ≤ ((L2953Cq i).toQ : ℝ) := by
  intro i
  have h : (L2953Lo i).toQ ≤ (L2953Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2953Hhi : ∀ i, ((L2953Cq i).toQ : ℝ) ≤ ((L2953Hi i).toQ : ℝ) := by
  intro i
  have h : (L2953Cq i).toQ ≤ (L2953Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2953Hwlo : ∀ i, ((L2953Cq i).toQ : ℝ) - ((L2953Lo i).toQ : ℝ) ≤ ((L2953Wq i).toQ : ℝ) := by
  intro i
  have h : (L2953Cq i).toQ - (L2953Lo i).toQ ≤ (L2953Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2953Hwhi : ∀ i, ((L2953Hi i).toQ : ℝ) - ((L2953Cq i).toQ : ℝ) ≤ ((L2953Wq i).toQ : ℝ) := by
  intro i
  have h : (L2953Hi i).toQ - (L2953Cq i).toQ ≤ (L2953Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2953Ctx : NLCtx L2953Cert :=
  mkCtx L2953Cert L2953Hlo L2953Hhi L2953Hwlo L2953Hwhi

/-- **The packed terminal accepts `L2953`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2953Term : pCheckTerm L2953W L2953Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2953TermPos : ∀ x ∈ L2953Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2953Ctx) L2953W_le L2953W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2953Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2953Shape pshapes_len)
    L2953Shape hpos hfoldPS L2953Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2953Bank {x : Fin 6 → ℝ} (hx : x ∈ L2953Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2953TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2954 -/

def L2954Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2954Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2954Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2954Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2954Cert : NLICert6 := mkRad2Cert L2954Lo L2954Hi L2954Cq L2954Wq

def L2954W : Fin 6 → PInt := rad2W L2954Cert

theorem L2954W_le : ∀ i, (L2954Cert.wq i).toQ ≤ (L2954W i).toQ := rad2W_le _

theorem L2954W_nonneg : ∀ i, 0 ≤ (L2954Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2954Wq i).toQ := by fin_cases i <;> norm_num [L2954Wq, QR.toQ]
  exact h

theorem L2954Shape : L2954Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2954Hlo : ∀ i, ((L2954Lo i).toQ : ℝ) ≤ ((L2954Cq i).toQ : ℝ) := by
  intro i
  have h : (L2954Lo i).toQ ≤ (L2954Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2954Hhi : ∀ i, ((L2954Cq i).toQ : ℝ) ≤ ((L2954Hi i).toQ : ℝ) := by
  intro i
  have h : (L2954Cq i).toQ ≤ (L2954Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2954Hwlo : ∀ i, ((L2954Cq i).toQ : ℝ) - ((L2954Lo i).toQ : ℝ) ≤ ((L2954Wq i).toQ : ℝ) := by
  intro i
  have h : (L2954Cq i).toQ - (L2954Lo i).toQ ≤ (L2954Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2954Hwhi : ∀ i, ((L2954Hi i).toQ : ℝ) - ((L2954Cq i).toQ : ℝ) ≤ ((L2954Wq i).toQ : ℝ) := by
  intro i
  have h : (L2954Hi i).toQ - (L2954Cq i).toQ ≤ (L2954Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2954Ctx : NLCtx L2954Cert :=
  mkCtx L2954Cert L2954Hlo L2954Hhi L2954Hwlo L2954Hwhi

/-- **The packed terminal accepts `L2954`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2954Term : pCheckTerm L2954W L2954Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2954TermPos : ∀ x ∈ L2954Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2954Ctx) L2954W_le L2954W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2954Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2954Shape pshapes_len)
    L2954Shape hpos hfoldPS L2954Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2954Bank {x : Fin 6 → ℝ} (hx : x ∈ L2954Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2954TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2955 -/

def L2955Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2955Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2955Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2955Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2955Cert : NLICert6 := mkRad2Cert L2955Lo L2955Hi L2955Cq L2955Wq

def L2955W : Fin 6 → PInt := rad2W L2955Cert

theorem L2955W_le : ∀ i, (L2955Cert.wq i).toQ ≤ (L2955W i).toQ := rad2W_le _

theorem L2955W_nonneg : ∀ i, 0 ≤ (L2955Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2955Wq i).toQ := by fin_cases i <;> norm_num [L2955Wq, QR.toQ]
  exact h

theorem L2955Shape : L2955Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2955Hlo : ∀ i, ((L2955Lo i).toQ : ℝ) ≤ ((L2955Cq i).toQ : ℝ) := by
  intro i
  have h : (L2955Lo i).toQ ≤ (L2955Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2955Hhi : ∀ i, ((L2955Cq i).toQ : ℝ) ≤ ((L2955Hi i).toQ : ℝ) := by
  intro i
  have h : (L2955Cq i).toQ ≤ (L2955Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2955Hwlo : ∀ i, ((L2955Cq i).toQ : ℝ) - ((L2955Lo i).toQ : ℝ) ≤ ((L2955Wq i).toQ : ℝ) := by
  intro i
  have h : (L2955Cq i).toQ - (L2955Lo i).toQ ≤ (L2955Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2955Hwhi : ∀ i, ((L2955Hi i).toQ : ℝ) - ((L2955Cq i).toQ : ℝ) ≤ ((L2955Wq i).toQ : ℝ) := by
  intro i
  have h : (L2955Hi i).toQ - (L2955Cq i).toQ ≤ (L2955Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2955Ctx : NLCtx L2955Cert :=
  mkCtx L2955Cert L2955Hlo L2955Hhi L2955Hwlo L2955Hwhi

/-- **The packed terminal accepts `L2955`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2955Term : pCheckTerm L2955W L2955Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2955TermPos : ∀ x ∈ L2955Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2955Ctx) L2955W_le L2955W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2955Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2955Shape pshapes_len)
    L2955Shape hpos hfoldPS L2955Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2955Bank {x : Fin 6 → ℝ} (hx : x ∈ L2955Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2955TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2956 -/

def L2956Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2956Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2956Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2956Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2956Cert : NLICert6 := mkRad2Cert L2956Lo L2956Hi L2956Cq L2956Wq

def L2956W : Fin 6 → PInt := rad2W L2956Cert

theorem L2956W_le : ∀ i, (L2956Cert.wq i).toQ ≤ (L2956W i).toQ := rad2W_le _

theorem L2956W_nonneg : ∀ i, 0 ≤ (L2956Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2956Wq i).toQ := by fin_cases i <;> norm_num [L2956Wq, QR.toQ]
  exact h

theorem L2956Shape : L2956Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2956Hlo : ∀ i, ((L2956Lo i).toQ : ℝ) ≤ ((L2956Cq i).toQ : ℝ) := by
  intro i
  have h : (L2956Lo i).toQ ≤ (L2956Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2956Hhi : ∀ i, ((L2956Cq i).toQ : ℝ) ≤ ((L2956Hi i).toQ : ℝ) := by
  intro i
  have h : (L2956Cq i).toQ ≤ (L2956Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2956Hwlo : ∀ i, ((L2956Cq i).toQ : ℝ) - ((L2956Lo i).toQ : ℝ) ≤ ((L2956Wq i).toQ : ℝ) := by
  intro i
  have h : (L2956Cq i).toQ - (L2956Lo i).toQ ≤ (L2956Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2956Hwhi : ∀ i, ((L2956Hi i).toQ : ℝ) - ((L2956Cq i).toQ : ℝ) ≤ ((L2956Wq i).toQ : ℝ) := by
  intro i
  have h : (L2956Hi i).toQ - (L2956Cq i).toQ ≤ (L2956Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2956Ctx : NLCtx L2956Cert :=
  mkCtx L2956Cert L2956Hlo L2956Hhi L2956Hwlo L2956Hwhi

/-- **The packed terminal accepts `L2956`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2956Term : pCheckTerm L2956W L2956Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2956TermPos : ∀ x ∈ L2956Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2956Ctx) L2956W_le L2956W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2956Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2956Shape pshapes_len)
    L2956Shape hpos hfoldPS L2956Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2956Bank {x : Fin 6 → ℝ} (hx : x ∈ L2956Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2956TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2957 -/

def L2957Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2957Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2957Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2957Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2957Cert : NLICert6 := mkRad2Cert L2957Lo L2957Hi L2957Cq L2957Wq

def L2957W : Fin 6 → PInt := rad2W L2957Cert

theorem L2957W_le : ∀ i, (L2957Cert.wq i).toQ ≤ (L2957W i).toQ := rad2W_le _

theorem L2957W_nonneg : ∀ i, 0 ≤ (L2957Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2957Wq i).toQ := by fin_cases i <;> norm_num [L2957Wq, QR.toQ]
  exact h

theorem L2957Shape : L2957Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2957Hlo : ∀ i, ((L2957Lo i).toQ : ℝ) ≤ ((L2957Cq i).toQ : ℝ) := by
  intro i
  have h : (L2957Lo i).toQ ≤ (L2957Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2957Hhi : ∀ i, ((L2957Cq i).toQ : ℝ) ≤ ((L2957Hi i).toQ : ℝ) := by
  intro i
  have h : (L2957Cq i).toQ ≤ (L2957Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2957Hwlo : ∀ i, ((L2957Cq i).toQ : ℝ) - ((L2957Lo i).toQ : ℝ) ≤ ((L2957Wq i).toQ : ℝ) := by
  intro i
  have h : (L2957Cq i).toQ - (L2957Lo i).toQ ≤ (L2957Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2957Hwhi : ∀ i, ((L2957Hi i).toQ : ℝ) - ((L2957Cq i).toQ : ℝ) ≤ ((L2957Wq i).toQ : ℝ) := by
  intro i
  have h : (L2957Hi i).toQ - (L2957Cq i).toQ ≤ (L2957Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2957Ctx : NLCtx L2957Cert :=
  mkCtx L2957Cert L2957Hlo L2957Hhi L2957Hwlo L2957Hwhi

/-- **The packed terminal accepts `L2957`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2957Term : pCheckTerm L2957W L2957Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2957TermPos : ∀ x ∈ L2957Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2957Ctx) L2957W_le L2957W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2957Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2957Shape pshapes_len)
    L2957Shape hpos hfoldPS L2957Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2957Bank {x : Fin 6 → ℝ} (hx : x ∈ L2957Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2957TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2958 -/

def L2958Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2958Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2958Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2958Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2958Cert : NLICert6 := mkRad2Cert L2958Lo L2958Hi L2958Cq L2958Wq

def L2958W : Fin 6 → PInt := rad2W L2958Cert

theorem L2958W_le : ∀ i, (L2958Cert.wq i).toQ ≤ (L2958W i).toQ := rad2W_le _

theorem L2958W_nonneg : ∀ i, 0 ≤ (L2958Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2958Wq i).toQ := by fin_cases i <;> norm_num [L2958Wq, QR.toQ]
  exact h

theorem L2958Shape : L2958Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2958Hlo : ∀ i, ((L2958Lo i).toQ : ℝ) ≤ ((L2958Cq i).toQ : ℝ) := by
  intro i
  have h : (L2958Lo i).toQ ≤ (L2958Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2958Hhi : ∀ i, ((L2958Cq i).toQ : ℝ) ≤ ((L2958Hi i).toQ : ℝ) := by
  intro i
  have h : (L2958Cq i).toQ ≤ (L2958Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2958Hwlo : ∀ i, ((L2958Cq i).toQ : ℝ) - ((L2958Lo i).toQ : ℝ) ≤ ((L2958Wq i).toQ : ℝ) := by
  intro i
  have h : (L2958Cq i).toQ - (L2958Lo i).toQ ≤ (L2958Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2958Hwhi : ∀ i, ((L2958Hi i).toQ : ℝ) - ((L2958Cq i).toQ : ℝ) ≤ ((L2958Wq i).toQ : ℝ) := by
  intro i
  have h : (L2958Hi i).toQ - (L2958Cq i).toQ ≤ (L2958Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2958Ctx : NLCtx L2958Cert :=
  mkCtx L2958Cert L2958Hlo L2958Hhi L2958Hwlo L2958Hwhi

/-- **The packed terminal accepts `L2958`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2958Term : pCheckTerm L2958W L2958Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2958TermPos : ∀ x ∈ L2958Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2958Ctx) L2958W_le L2958W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2958Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2958Shape pshapes_len)
    L2958Shape hpos hfoldPS L2958Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2958Bank {x : Fin 6 → ℝ} (hx : x ∈ L2958Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2958TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2959 -/

def L2959Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2959Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2959Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2959Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2959Cert : NLICert6 := mkRad2Cert L2959Lo L2959Hi L2959Cq L2959Wq

def L2959W : Fin 6 → PInt := rad2W L2959Cert

theorem L2959W_le : ∀ i, (L2959Cert.wq i).toQ ≤ (L2959W i).toQ := rad2W_le _

theorem L2959W_nonneg : ∀ i, 0 ≤ (L2959Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2959Wq i).toQ := by fin_cases i <;> norm_num [L2959Wq, QR.toQ]
  exact h

theorem L2959Shape : L2959Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2959Hlo : ∀ i, ((L2959Lo i).toQ : ℝ) ≤ ((L2959Cq i).toQ : ℝ) := by
  intro i
  have h : (L2959Lo i).toQ ≤ (L2959Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2959Hhi : ∀ i, ((L2959Cq i).toQ : ℝ) ≤ ((L2959Hi i).toQ : ℝ) := by
  intro i
  have h : (L2959Cq i).toQ ≤ (L2959Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2959Hwlo : ∀ i, ((L2959Cq i).toQ : ℝ) - ((L2959Lo i).toQ : ℝ) ≤ ((L2959Wq i).toQ : ℝ) := by
  intro i
  have h : (L2959Cq i).toQ - (L2959Lo i).toQ ≤ (L2959Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2959Hwhi : ∀ i, ((L2959Hi i).toQ : ℝ) - ((L2959Cq i).toQ : ℝ) ≤ ((L2959Wq i).toQ : ℝ) := by
  intro i
  have h : (L2959Hi i).toQ - (L2959Cq i).toQ ≤ (L2959Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2959Ctx : NLCtx L2959Cert :=
  mkCtx L2959Cert L2959Hlo L2959Hhi L2959Hwlo L2959Hwhi

/-- **The packed terminal accepts `L2959`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2959Term : pCheckTerm L2959W L2959Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2959TermPos : ∀ x ∈ L2959Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2959Ctx) L2959W_le L2959W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2959Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2959Shape pshapes_len)
    L2959Shape hpos hfoldPS L2959Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2959Bank {x : Fin 6 → ℝ} (hx : x ∈ L2959Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2959TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
