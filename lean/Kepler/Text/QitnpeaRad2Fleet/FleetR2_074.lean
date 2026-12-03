/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_074 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1184 -/

def L1184Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1184Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1184Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1184Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1184Cert : NLICert6 := mkRad2Cert L1184Lo L1184Hi L1184Cq L1184Wq

def L1184W : Fin 6 → PInt := rad2W L1184Cert

theorem L1184W_le : ∀ i, (L1184Cert.wq i).toQ ≤ (L1184W i).toQ := rad2W_le _

theorem L1184W_nonneg : ∀ i, 0 ≤ (L1184Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1184Wq i).toQ := by fin_cases i <;> norm_num [L1184Wq, QR.toQ]
  exact h

theorem L1184Shape : L1184Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1184Hlo : ∀ i, ((L1184Lo i).toQ : ℝ) ≤ ((L1184Cq i).toQ : ℝ) := by
  intro i
  have h : (L1184Lo i).toQ ≤ (L1184Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1184Hhi : ∀ i, ((L1184Cq i).toQ : ℝ) ≤ ((L1184Hi i).toQ : ℝ) := by
  intro i
  have h : (L1184Cq i).toQ ≤ (L1184Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1184Hwlo : ∀ i, ((L1184Cq i).toQ : ℝ) - ((L1184Lo i).toQ : ℝ) ≤ ((L1184Wq i).toQ : ℝ) := by
  intro i
  have h : (L1184Cq i).toQ - (L1184Lo i).toQ ≤ (L1184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1184Hwhi : ∀ i, ((L1184Hi i).toQ : ℝ) - ((L1184Cq i).toQ : ℝ) ≤ ((L1184Wq i).toQ : ℝ) := by
  intro i
  have h : (L1184Hi i).toQ - (L1184Cq i).toQ ≤ (L1184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1184Ctx : NLCtx L1184Cert :=
  mkCtx L1184Cert L1184Hlo L1184Hhi L1184Hwlo L1184Hwhi

/-- **The packed terminal accepts `L1184`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1184Term : pCheckTerm L1184W L1184Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1184TermPos : ∀ x ∈ L1184Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1184Ctx) L1184W_le L1184W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1184Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1184Shape pshapes_len)
    L1184Shape hpos hfoldPS L1184Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1184Bank {x : Fin 6 → ℝ} (hx : x ∈ L1184Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1184TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1185 -/

def L1185Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1185Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1185Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1185Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1185Cert : NLICert6 := mkRad2Cert L1185Lo L1185Hi L1185Cq L1185Wq

def L1185W : Fin 6 → PInt := rad2W L1185Cert

theorem L1185W_le : ∀ i, (L1185Cert.wq i).toQ ≤ (L1185W i).toQ := rad2W_le _

theorem L1185W_nonneg : ∀ i, 0 ≤ (L1185Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1185Wq i).toQ := by fin_cases i <;> norm_num [L1185Wq, QR.toQ]
  exact h

theorem L1185Shape : L1185Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1185Hlo : ∀ i, ((L1185Lo i).toQ : ℝ) ≤ ((L1185Cq i).toQ : ℝ) := by
  intro i
  have h : (L1185Lo i).toQ ≤ (L1185Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1185Hhi : ∀ i, ((L1185Cq i).toQ : ℝ) ≤ ((L1185Hi i).toQ : ℝ) := by
  intro i
  have h : (L1185Cq i).toQ ≤ (L1185Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1185Hwlo : ∀ i, ((L1185Cq i).toQ : ℝ) - ((L1185Lo i).toQ : ℝ) ≤ ((L1185Wq i).toQ : ℝ) := by
  intro i
  have h : (L1185Cq i).toQ - (L1185Lo i).toQ ≤ (L1185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1185Hwhi : ∀ i, ((L1185Hi i).toQ : ℝ) - ((L1185Cq i).toQ : ℝ) ≤ ((L1185Wq i).toQ : ℝ) := by
  intro i
  have h : (L1185Hi i).toQ - (L1185Cq i).toQ ≤ (L1185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1185Ctx : NLCtx L1185Cert :=
  mkCtx L1185Cert L1185Hlo L1185Hhi L1185Hwlo L1185Hwhi

/-- **The packed terminal accepts `L1185`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1185Term : pCheckTerm L1185W L1185Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1185TermPos : ∀ x ∈ L1185Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1185Ctx) L1185W_le L1185W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1185Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1185Shape pshapes_len)
    L1185Shape hpos hfoldPS L1185Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1185Bank {x : Fin 6 → ℝ} (hx : x ∈ L1185Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1185TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1186 -/

def L1186Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1186Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1186Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1186Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1186Cert : NLICert6 := mkRad2Cert L1186Lo L1186Hi L1186Cq L1186Wq

def L1186W : Fin 6 → PInt := rad2W L1186Cert

theorem L1186W_le : ∀ i, (L1186Cert.wq i).toQ ≤ (L1186W i).toQ := rad2W_le _

theorem L1186W_nonneg : ∀ i, 0 ≤ (L1186Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1186Wq i).toQ := by fin_cases i <;> norm_num [L1186Wq, QR.toQ]
  exact h

theorem L1186Shape : L1186Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1186Hlo : ∀ i, ((L1186Lo i).toQ : ℝ) ≤ ((L1186Cq i).toQ : ℝ) := by
  intro i
  have h : (L1186Lo i).toQ ≤ (L1186Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1186Hhi : ∀ i, ((L1186Cq i).toQ : ℝ) ≤ ((L1186Hi i).toQ : ℝ) := by
  intro i
  have h : (L1186Cq i).toQ ≤ (L1186Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1186Hwlo : ∀ i, ((L1186Cq i).toQ : ℝ) - ((L1186Lo i).toQ : ℝ) ≤ ((L1186Wq i).toQ : ℝ) := by
  intro i
  have h : (L1186Cq i).toQ - (L1186Lo i).toQ ≤ (L1186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1186Hwhi : ∀ i, ((L1186Hi i).toQ : ℝ) - ((L1186Cq i).toQ : ℝ) ≤ ((L1186Wq i).toQ : ℝ) := by
  intro i
  have h : (L1186Hi i).toQ - (L1186Cq i).toQ ≤ (L1186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1186Ctx : NLCtx L1186Cert :=
  mkCtx L1186Cert L1186Hlo L1186Hhi L1186Hwlo L1186Hwhi

/-- **The packed terminal accepts `L1186`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1186Term : pCheckTerm L1186W L1186Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1186TermPos : ∀ x ∈ L1186Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1186Ctx) L1186W_le L1186W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1186Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1186Shape pshapes_len)
    L1186Shape hpos hfoldPS L1186Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1186Bank {x : Fin 6 → ℝ} (hx : x ∈ L1186Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1186TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1187 -/

def L1187Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1187Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1187Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1187Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1187Cert : NLICert6 := mkRad2Cert L1187Lo L1187Hi L1187Cq L1187Wq

def L1187W : Fin 6 → PInt := rad2W L1187Cert

theorem L1187W_le : ∀ i, (L1187Cert.wq i).toQ ≤ (L1187W i).toQ := rad2W_le _

theorem L1187W_nonneg : ∀ i, 0 ≤ (L1187Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1187Wq i).toQ := by fin_cases i <;> norm_num [L1187Wq, QR.toQ]
  exact h

theorem L1187Shape : L1187Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1187Hlo : ∀ i, ((L1187Lo i).toQ : ℝ) ≤ ((L1187Cq i).toQ : ℝ) := by
  intro i
  have h : (L1187Lo i).toQ ≤ (L1187Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1187Hhi : ∀ i, ((L1187Cq i).toQ : ℝ) ≤ ((L1187Hi i).toQ : ℝ) := by
  intro i
  have h : (L1187Cq i).toQ ≤ (L1187Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1187Hwlo : ∀ i, ((L1187Cq i).toQ : ℝ) - ((L1187Lo i).toQ : ℝ) ≤ ((L1187Wq i).toQ : ℝ) := by
  intro i
  have h : (L1187Cq i).toQ - (L1187Lo i).toQ ≤ (L1187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1187Hwhi : ∀ i, ((L1187Hi i).toQ : ℝ) - ((L1187Cq i).toQ : ℝ) ≤ ((L1187Wq i).toQ : ℝ) := by
  intro i
  have h : (L1187Hi i).toQ - (L1187Cq i).toQ ≤ (L1187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1187Ctx : NLCtx L1187Cert :=
  mkCtx L1187Cert L1187Hlo L1187Hhi L1187Hwlo L1187Hwhi

/-- **The packed terminal accepts `L1187`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1187Term : pCheckTerm L1187W L1187Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1187TermPos : ∀ x ∈ L1187Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1187Ctx) L1187W_le L1187W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1187Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1187Shape pshapes_len)
    L1187Shape hpos hfoldPS L1187Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1187Bank {x : Fin 6 → ℝ} (hx : x ∈ L1187Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1187TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1188 -/

def L1188Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1188Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1188Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1188Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1188Cert : NLICert6 := mkRad2Cert L1188Lo L1188Hi L1188Cq L1188Wq

def L1188W : Fin 6 → PInt := rad2W L1188Cert

theorem L1188W_le : ∀ i, (L1188Cert.wq i).toQ ≤ (L1188W i).toQ := rad2W_le _

theorem L1188W_nonneg : ∀ i, 0 ≤ (L1188Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1188Wq i).toQ := by fin_cases i <;> norm_num [L1188Wq, QR.toQ]
  exact h

theorem L1188Shape : L1188Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1188Hlo : ∀ i, ((L1188Lo i).toQ : ℝ) ≤ ((L1188Cq i).toQ : ℝ) := by
  intro i
  have h : (L1188Lo i).toQ ≤ (L1188Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1188Hhi : ∀ i, ((L1188Cq i).toQ : ℝ) ≤ ((L1188Hi i).toQ : ℝ) := by
  intro i
  have h : (L1188Cq i).toQ ≤ (L1188Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1188Hwlo : ∀ i, ((L1188Cq i).toQ : ℝ) - ((L1188Lo i).toQ : ℝ) ≤ ((L1188Wq i).toQ : ℝ) := by
  intro i
  have h : (L1188Cq i).toQ - (L1188Lo i).toQ ≤ (L1188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1188Hwhi : ∀ i, ((L1188Hi i).toQ : ℝ) - ((L1188Cq i).toQ : ℝ) ≤ ((L1188Wq i).toQ : ℝ) := by
  intro i
  have h : (L1188Hi i).toQ - (L1188Cq i).toQ ≤ (L1188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1188Ctx : NLCtx L1188Cert :=
  mkCtx L1188Cert L1188Hlo L1188Hhi L1188Hwlo L1188Hwhi

/-- **The packed terminal accepts `L1188`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1188Term : pCheckTerm L1188W L1188Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1188TermPos : ∀ x ∈ L1188Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1188Ctx) L1188W_le L1188W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1188Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1188Shape pshapes_len)
    L1188Shape hpos hfoldPS L1188Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1188Bank {x : Fin 6 → ℝ} (hx : x ∈ L1188Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1188TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1189 -/

def L1189Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1189Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1189Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1189Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1189Cert : NLICert6 := mkRad2Cert L1189Lo L1189Hi L1189Cq L1189Wq

def L1189W : Fin 6 → PInt := rad2W L1189Cert

theorem L1189W_le : ∀ i, (L1189Cert.wq i).toQ ≤ (L1189W i).toQ := rad2W_le _

theorem L1189W_nonneg : ∀ i, 0 ≤ (L1189Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1189Wq i).toQ := by fin_cases i <;> norm_num [L1189Wq, QR.toQ]
  exact h

theorem L1189Shape : L1189Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1189Hlo : ∀ i, ((L1189Lo i).toQ : ℝ) ≤ ((L1189Cq i).toQ : ℝ) := by
  intro i
  have h : (L1189Lo i).toQ ≤ (L1189Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1189Hhi : ∀ i, ((L1189Cq i).toQ : ℝ) ≤ ((L1189Hi i).toQ : ℝ) := by
  intro i
  have h : (L1189Cq i).toQ ≤ (L1189Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1189Hwlo : ∀ i, ((L1189Cq i).toQ : ℝ) - ((L1189Lo i).toQ : ℝ) ≤ ((L1189Wq i).toQ : ℝ) := by
  intro i
  have h : (L1189Cq i).toQ - (L1189Lo i).toQ ≤ (L1189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1189Hwhi : ∀ i, ((L1189Hi i).toQ : ℝ) - ((L1189Cq i).toQ : ℝ) ≤ ((L1189Wq i).toQ : ℝ) := by
  intro i
  have h : (L1189Hi i).toQ - (L1189Cq i).toQ ≤ (L1189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1189Ctx : NLCtx L1189Cert :=
  mkCtx L1189Cert L1189Hlo L1189Hhi L1189Hwlo L1189Hwhi

/-- **The packed terminal accepts `L1189`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1189Term : pCheckTerm L1189W L1189Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1189TermPos : ∀ x ∈ L1189Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1189Ctx) L1189W_le L1189W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1189Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1189Shape pshapes_len)
    L1189Shape hpos hfoldPS L1189Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1189Bank {x : Fin 6 → ℝ} (hx : x ∈ L1189Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1189TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1190 -/

def L1190Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1190Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1190Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1190Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1190Cert : NLICert6 := mkRad2Cert L1190Lo L1190Hi L1190Cq L1190Wq

def L1190W : Fin 6 → PInt := rad2W L1190Cert

theorem L1190W_le : ∀ i, (L1190Cert.wq i).toQ ≤ (L1190W i).toQ := rad2W_le _

theorem L1190W_nonneg : ∀ i, 0 ≤ (L1190Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1190Wq i).toQ := by fin_cases i <;> norm_num [L1190Wq, QR.toQ]
  exact h

theorem L1190Shape : L1190Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1190Hlo : ∀ i, ((L1190Lo i).toQ : ℝ) ≤ ((L1190Cq i).toQ : ℝ) := by
  intro i
  have h : (L1190Lo i).toQ ≤ (L1190Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1190Hhi : ∀ i, ((L1190Cq i).toQ : ℝ) ≤ ((L1190Hi i).toQ : ℝ) := by
  intro i
  have h : (L1190Cq i).toQ ≤ (L1190Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1190Hwlo : ∀ i, ((L1190Cq i).toQ : ℝ) - ((L1190Lo i).toQ : ℝ) ≤ ((L1190Wq i).toQ : ℝ) := by
  intro i
  have h : (L1190Cq i).toQ - (L1190Lo i).toQ ≤ (L1190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1190Hwhi : ∀ i, ((L1190Hi i).toQ : ℝ) - ((L1190Cq i).toQ : ℝ) ≤ ((L1190Wq i).toQ : ℝ) := by
  intro i
  have h : (L1190Hi i).toQ - (L1190Cq i).toQ ≤ (L1190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1190Ctx : NLCtx L1190Cert :=
  mkCtx L1190Cert L1190Hlo L1190Hhi L1190Hwlo L1190Hwhi

/-- **The packed terminal accepts `L1190`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1190Term : pCheckTerm L1190W L1190Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1190TermPos : ∀ x ∈ L1190Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1190Ctx) L1190W_le L1190W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1190Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1190Shape pshapes_len)
    L1190Shape hpos hfoldPS L1190Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1190Bank {x : Fin 6 → ℝ} (hx : x ∈ L1190Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1190TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1191 -/

def L1191Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1191Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1191Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1191Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1191Cert : NLICert6 := mkRad2Cert L1191Lo L1191Hi L1191Cq L1191Wq

def L1191W : Fin 6 → PInt := rad2W L1191Cert

theorem L1191W_le : ∀ i, (L1191Cert.wq i).toQ ≤ (L1191W i).toQ := rad2W_le _

theorem L1191W_nonneg : ∀ i, 0 ≤ (L1191Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1191Wq i).toQ := by fin_cases i <;> norm_num [L1191Wq, QR.toQ]
  exact h

theorem L1191Shape : L1191Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1191Hlo : ∀ i, ((L1191Lo i).toQ : ℝ) ≤ ((L1191Cq i).toQ : ℝ) := by
  intro i
  have h : (L1191Lo i).toQ ≤ (L1191Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1191Hhi : ∀ i, ((L1191Cq i).toQ : ℝ) ≤ ((L1191Hi i).toQ : ℝ) := by
  intro i
  have h : (L1191Cq i).toQ ≤ (L1191Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1191Hwlo : ∀ i, ((L1191Cq i).toQ : ℝ) - ((L1191Lo i).toQ : ℝ) ≤ ((L1191Wq i).toQ : ℝ) := by
  intro i
  have h : (L1191Cq i).toQ - (L1191Lo i).toQ ≤ (L1191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1191Hwhi : ∀ i, ((L1191Hi i).toQ : ℝ) - ((L1191Cq i).toQ : ℝ) ≤ ((L1191Wq i).toQ : ℝ) := by
  intro i
  have h : (L1191Hi i).toQ - (L1191Cq i).toQ ≤ (L1191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1191Ctx : NLCtx L1191Cert :=
  mkCtx L1191Cert L1191Hlo L1191Hhi L1191Hwlo L1191Hwhi

/-- **The packed terminal accepts `L1191`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1191Term : pCheckTerm L1191W L1191Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1191TermPos : ∀ x ∈ L1191Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1191Ctx) L1191W_le L1191W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1191Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1191Shape pshapes_len)
    L1191Shape hpos hfoldPS L1191Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1191Bank {x : Fin 6 → ℝ} (hx : x ∈ L1191Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1191TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1192 -/

def L1192Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1192Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1192Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1192Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1192Cert : NLICert6 := mkRad2Cert L1192Lo L1192Hi L1192Cq L1192Wq

def L1192W : Fin 6 → PInt := rad2W L1192Cert

theorem L1192W_le : ∀ i, (L1192Cert.wq i).toQ ≤ (L1192W i).toQ := rad2W_le _

theorem L1192W_nonneg : ∀ i, 0 ≤ (L1192Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1192Wq i).toQ := by fin_cases i <;> norm_num [L1192Wq, QR.toQ]
  exact h

theorem L1192Shape : L1192Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1192Hlo : ∀ i, ((L1192Lo i).toQ : ℝ) ≤ ((L1192Cq i).toQ : ℝ) := by
  intro i
  have h : (L1192Lo i).toQ ≤ (L1192Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1192Hhi : ∀ i, ((L1192Cq i).toQ : ℝ) ≤ ((L1192Hi i).toQ : ℝ) := by
  intro i
  have h : (L1192Cq i).toQ ≤ (L1192Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1192Hwlo : ∀ i, ((L1192Cq i).toQ : ℝ) - ((L1192Lo i).toQ : ℝ) ≤ ((L1192Wq i).toQ : ℝ) := by
  intro i
  have h : (L1192Cq i).toQ - (L1192Lo i).toQ ≤ (L1192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1192Hwhi : ∀ i, ((L1192Hi i).toQ : ℝ) - ((L1192Cq i).toQ : ℝ) ≤ ((L1192Wq i).toQ : ℝ) := by
  intro i
  have h : (L1192Hi i).toQ - (L1192Cq i).toQ ≤ (L1192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1192Ctx : NLCtx L1192Cert :=
  mkCtx L1192Cert L1192Hlo L1192Hhi L1192Hwlo L1192Hwhi

/-- **The packed terminal accepts `L1192`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1192Term : pCheckTerm L1192W L1192Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1192TermPos : ∀ x ∈ L1192Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1192Ctx) L1192W_le L1192W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1192Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1192Shape pshapes_len)
    L1192Shape hpos hfoldPS L1192Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1192Bank {x : Fin 6 → ℝ} (hx : x ∈ L1192Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1192TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1193 -/

def L1193Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1193Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1193Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1193Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1193Cert : NLICert6 := mkRad2Cert L1193Lo L1193Hi L1193Cq L1193Wq

def L1193W : Fin 6 → PInt := rad2W L1193Cert

theorem L1193W_le : ∀ i, (L1193Cert.wq i).toQ ≤ (L1193W i).toQ := rad2W_le _

theorem L1193W_nonneg : ∀ i, 0 ≤ (L1193Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1193Wq i).toQ := by fin_cases i <;> norm_num [L1193Wq, QR.toQ]
  exact h

theorem L1193Shape : L1193Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1193Hlo : ∀ i, ((L1193Lo i).toQ : ℝ) ≤ ((L1193Cq i).toQ : ℝ) := by
  intro i
  have h : (L1193Lo i).toQ ≤ (L1193Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1193Hhi : ∀ i, ((L1193Cq i).toQ : ℝ) ≤ ((L1193Hi i).toQ : ℝ) := by
  intro i
  have h : (L1193Cq i).toQ ≤ (L1193Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1193Hwlo : ∀ i, ((L1193Cq i).toQ : ℝ) - ((L1193Lo i).toQ : ℝ) ≤ ((L1193Wq i).toQ : ℝ) := by
  intro i
  have h : (L1193Cq i).toQ - (L1193Lo i).toQ ≤ (L1193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1193Hwhi : ∀ i, ((L1193Hi i).toQ : ℝ) - ((L1193Cq i).toQ : ℝ) ≤ ((L1193Wq i).toQ : ℝ) := by
  intro i
  have h : (L1193Hi i).toQ - (L1193Cq i).toQ ≤ (L1193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1193Ctx : NLCtx L1193Cert :=
  mkCtx L1193Cert L1193Hlo L1193Hhi L1193Hwlo L1193Hwhi

/-- **The packed terminal accepts `L1193`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1193Term : pCheckTerm L1193W L1193Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1193TermPos : ∀ x ∈ L1193Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1193Ctx) L1193W_le L1193W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1193Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1193Shape pshapes_len)
    L1193Shape hpos hfoldPS L1193Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1193Bank {x : Fin 6 → ℝ} (hx : x ∈ L1193Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1193TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1194 -/

def L1194Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1194Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1194Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1194Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1194Cert : NLICert6 := mkRad2Cert L1194Lo L1194Hi L1194Cq L1194Wq

def L1194W : Fin 6 → PInt := rad2W L1194Cert

theorem L1194W_le : ∀ i, (L1194Cert.wq i).toQ ≤ (L1194W i).toQ := rad2W_le _

theorem L1194W_nonneg : ∀ i, 0 ≤ (L1194Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1194Wq i).toQ := by fin_cases i <;> norm_num [L1194Wq, QR.toQ]
  exact h

theorem L1194Shape : L1194Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1194Hlo : ∀ i, ((L1194Lo i).toQ : ℝ) ≤ ((L1194Cq i).toQ : ℝ) := by
  intro i
  have h : (L1194Lo i).toQ ≤ (L1194Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1194Hhi : ∀ i, ((L1194Cq i).toQ : ℝ) ≤ ((L1194Hi i).toQ : ℝ) := by
  intro i
  have h : (L1194Cq i).toQ ≤ (L1194Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1194Hwlo : ∀ i, ((L1194Cq i).toQ : ℝ) - ((L1194Lo i).toQ : ℝ) ≤ ((L1194Wq i).toQ : ℝ) := by
  intro i
  have h : (L1194Cq i).toQ - (L1194Lo i).toQ ≤ (L1194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1194Hwhi : ∀ i, ((L1194Hi i).toQ : ℝ) - ((L1194Cq i).toQ : ℝ) ≤ ((L1194Wq i).toQ : ℝ) := by
  intro i
  have h : (L1194Hi i).toQ - (L1194Cq i).toQ ≤ (L1194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1194Ctx : NLCtx L1194Cert :=
  mkCtx L1194Cert L1194Hlo L1194Hhi L1194Hwlo L1194Hwhi

/-- **The packed terminal accepts `L1194`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1194Term : pCheckTerm L1194W L1194Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1194TermPos : ∀ x ∈ L1194Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1194Ctx) L1194W_le L1194W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1194Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1194Shape pshapes_len)
    L1194Shape hpos hfoldPS L1194Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1194Bank {x : Fin 6 → ℝ} (hx : x ∈ L1194Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1194TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1195 -/

def L1195Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1195Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1195Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1195Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1195Cert : NLICert6 := mkRad2Cert L1195Lo L1195Hi L1195Cq L1195Wq

def L1195W : Fin 6 → PInt := rad2W L1195Cert

theorem L1195W_le : ∀ i, (L1195Cert.wq i).toQ ≤ (L1195W i).toQ := rad2W_le _

theorem L1195W_nonneg : ∀ i, 0 ≤ (L1195Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1195Wq i).toQ := by fin_cases i <;> norm_num [L1195Wq, QR.toQ]
  exact h

theorem L1195Shape : L1195Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1195Hlo : ∀ i, ((L1195Lo i).toQ : ℝ) ≤ ((L1195Cq i).toQ : ℝ) := by
  intro i
  have h : (L1195Lo i).toQ ≤ (L1195Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1195Hhi : ∀ i, ((L1195Cq i).toQ : ℝ) ≤ ((L1195Hi i).toQ : ℝ) := by
  intro i
  have h : (L1195Cq i).toQ ≤ (L1195Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1195Hwlo : ∀ i, ((L1195Cq i).toQ : ℝ) - ((L1195Lo i).toQ : ℝ) ≤ ((L1195Wq i).toQ : ℝ) := by
  intro i
  have h : (L1195Cq i).toQ - (L1195Lo i).toQ ≤ (L1195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1195Hwhi : ∀ i, ((L1195Hi i).toQ : ℝ) - ((L1195Cq i).toQ : ℝ) ≤ ((L1195Wq i).toQ : ℝ) := by
  intro i
  have h : (L1195Hi i).toQ - (L1195Cq i).toQ ≤ (L1195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1195Ctx : NLCtx L1195Cert :=
  mkCtx L1195Cert L1195Hlo L1195Hhi L1195Hwlo L1195Hwhi

/-- **The packed terminal accepts `L1195`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1195Term : pCheckTerm L1195W L1195Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1195TermPos : ∀ x ∈ L1195Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1195Ctx) L1195W_le L1195W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1195Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1195Shape pshapes_len)
    L1195Shape hpos hfoldPS L1195Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1195Bank {x : Fin 6 → ℝ} (hx : x ∈ L1195Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1195TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1196 -/

def L1196Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1196Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1196Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1196Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1196Cert : NLICert6 := mkRad2Cert L1196Lo L1196Hi L1196Cq L1196Wq

def L1196W : Fin 6 → PInt := rad2W L1196Cert

theorem L1196W_le : ∀ i, (L1196Cert.wq i).toQ ≤ (L1196W i).toQ := rad2W_le _

theorem L1196W_nonneg : ∀ i, 0 ≤ (L1196Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1196Wq i).toQ := by fin_cases i <;> norm_num [L1196Wq, QR.toQ]
  exact h

theorem L1196Shape : L1196Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1196Hlo : ∀ i, ((L1196Lo i).toQ : ℝ) ≤ ((L1196Cq i).toQ : ℝ) := by
  intro i
  have h : (L1196Lo i).toQ ≤ (L1196Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1196Hhi : ∀ i, ((L1196Cq i).toQ : ℝ) ≤ ((L1196Hi i).toQ : ℝ) := by
  intro i
  have h : (L1196Cq i).toQ ≤ (L1196Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1196Hwlo : ∀ i, ((L1196Cq i).toQ : ℝ) - ((L1196Lo i).toQ : ℝ) ≤ ((L1196Wq i).toQ : ℝ) := by
  intro i
  have h : (L1196Cq i).toQ - (L1196Lo i).toQ ≤ (L1196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1196Hwhi : ∀ i, ((L1196Hi i).toQ : ℝ) - ((L1196Cq i).toQ : ℝ) ≤ ((L1196Wq i).toQ : ℝ) := by
  intro i
  have h : (L1196Hi i).toQ - (L1196Cq i).toQ ≤ (L1196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1196Ctx : NLCtx L1196Cert :=
  mkCtx L1196Cert L1196Hlo L1196Hhi L1196Hwlo L1196Hwhi

/-- **The packed terminal accepts `L1196`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1196Term : pCheckTerm L1196W L1196Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1196TermPos : ∀ x ∈ L1196Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1196Ctx) L1196W_le L1196W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1196Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1196Shape pshapes_len)
    L1196Shape hpos hfoldPS L1196Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1196Bank {x : Fin 6 → ℝ} (hx : x ∈ L1196Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1196TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1197 -/

def L1197Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1197Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1197Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1197Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1197Cert : NLICert6 := mkRad2Cert L1197Lo L1197Hi L1197Cq L1197Wq

def L1197W : Fin 6 → PInt := rad2W L1197Cert

theorem L1197W_le : ∀ i, (L1197Cert.wq i).toQ ≤ (L1197W i).toQ := rad2W_le _

theorem L1197W_nonneg : ∀ i, 0 ≤ (L1197Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1197Wq i).toQ := by fin_cases i <;> norm_num [L1197Wq, QR.toQ]
  exact h

theorem L1197Shape : L1197Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1197Hlo : ∀ i, ((L1197Lo i).toQ : ℝ) ≤ ((L1197Cq i).toQ : ℝ) := by
  intro i
  have h : (L1197Lo i).toQ ≤ (L1197Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1197Hhi : ∀ i, ((L1197Cq i).toQ : ℝ) ≤ ((L1197Hi i).toQ : ℝ) := by
  intro i
  have h : (L1197Cq i).toQ ≤ (L1197Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1197Hwlo : ∀ i, ((L1197Cq i).toQ : ℝ) - ((L1197Lo i).toQ : ℝ) ≤ ((L1197Wq i).toQ : ℝ) := by
  intro i
  have h : (L1197Cq i).toQ - (L1197Lo i).toQ ≤ (L1197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1197Hwhi : ∀ i, ((L1197Hi i).toQ : ℝ) - ((L1197Cq i).toQ : ℝ) ≤ ((L1197Wq i).toQ : ℝ) := by
  intro i
  have h : (L1197Hi i).toQ - (L1197Cq i).toQ ≤ (L1197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1197Ctx : NLCtx L1197Cert :=
  mkCtx L1197Cert L1197Hlo L1197Hhi L1197Hwlo L1197Hwhi

/-- **The packed terminal accepts `L1197`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1197Term : pCheckTerm L1197W L1197Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1197TermPos : ∀ x ∈ L1197Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1197Ctx) L1197W_le L1197W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1197Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1197Shape pshapes_len)
    L1197Shape hpos hfoldPS L1197Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1197Bank {x : Fin 6 → ℝ} (hx : x ∈ L1197Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1197TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1198 -/

def L1198Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1198Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1198Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1198Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1198Cert : NLICert6 := mkRad2Cert L1198Lo L1198Hi L1198Cq L1198Wq

def L1198W : Fin 6 → PInt := rad2W L1198Cert

theorem L1198W_le : ∀ i, (L1198Cert.wq i).toQ ≤ (L1198W i).toQ := rad2W_le _

theorem L1198W_nonneg : ∀ i, 0 ≤ (L1198Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1198Wq i).toQ := by fin_cases i <;> norm_num [L1198Wq, QR.toQ]
  exact h

theorem L1198Shape : L1198Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1198Hlo : ∀ i, ((L1198Lo i).toQ : ℝ) ≤ ((L1198Cq i).toQ : ℝ) := by
  intro i
  have h : (L1198Lo i).toQ ≤ (L1198Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1198Hhi : ∀ i, ((L1198Cq i).toQ : ℝ) ≤ ((L1198Hi i).toQ : ℝ) := by
  intro i
  have h : (L1198Cq i).toQ ≤ (L1198Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1198Hwlo : ∀ i, ((L1198Cq i).toQ : ℝ) - ((L1198Lo i).toQ : ℝ) ≤ ((L1198Wq i).toQ : ℝ) := by
  intro i
  have h : (L1198Cq i).toQ - (L1198Lo i).toQ ≤ (L1198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1198Hwhi : ∀ i, ((L1198Hi i).toQ : ℝ) - ((L1198Cq i).toQ : ℝ) ≤ ((L1198Wq i).toQ : ℝ) := by
  intro i
  have h : (L1198Hi i).toQ - (L1198Cq i).toQ ≤ (L1198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1198Ctx : NLCtx L1198Cert :=
  mkCtx L1198Cert L1198Hlo L1198Hhi L1198Hwlo L1198Hwhi

/-- **The packed terminal accepts `L1198`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1198Term : pCheckTerm L1198W L1198Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1198TermPos : ∀ x ∈ L1198Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1198Ctx) L1198W_le L1198W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1198Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1198Shape pshapes_len)
    L1198Shape hpos hfoldPS L1198Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1198Bank {x : Fin 6 → ℝ} (hx : x ∈ L1198Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1198TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1199 -/

def L1199Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1199Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1199Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1199Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1199Cert : NLICert6 := mkRad2Cert L1199Lo L1199Hi L1199Cq L1199Wq

def L1199W : Fin 6 → PInt := rad2W L1199Cert

theorem L1199W_le : ∀ i, (L1199Cert.wq i).toQ ≤ (L1199W i).toQ := rad2W_le _

theorem L1199W_nonneg : ∀ i, 0 ≤ (L1199Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1199Wq i).toQ := by fin_cases i <;> norm_num [L1199Wq, QR.toQ]
  exact h

theorem L1199Shape : L1199Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1199Hlo : ∀ i, ((L1199Lo i).toQ : ℝ) ≤ ((L1199Cq i).toQ : ℝ) := by
  intro i
  have h : (L1199Lo i).toQ ≤ (L1199Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1199Hhi : ∀ i, ((L1199Cq i).toQ : ℝ) ≤ ((L1199Hi i).toQ : ℝ) := by
  intro i
  have h : (L1199Cq i).toQ ≤ (L1199Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1199Hwlo : ∀ i, ((L1199Cq i).toQ : ℝ) - ((L1199Lo i).toQ : ℝ) ≤ ((L1199Wq i).toQ : ℝ) := by
  intro i
  have h : (L1199Cq i).toQ - (L1199Lo i).toQ ≤ (L1199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1199Hwhi : ∀ i, ((L1199Hi i).toQ : ℝ) - ((L1199Cq i).toQ : ℝ) ≤ ((L1199Wq i).toQ : ℝ) := by
  intro i
  have h : (L1199Hi i).toQ - (L1199Cq i).toQ ≤ (L1199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1199Ctx : NLCtx L1199Cert :=
  mkCtx L1199Cert L1199Hlo L1199Hhi L1199Hwlo L1199Hwhi

/-- **The packed terminal accepts `L1199`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1199Term : pCheckTerm L1199W L1199Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1199TermPos : ∀ x ∈ L1199Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1199Ctx) L1199W_le L1199W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1199Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1199Shape pshapes_len)
    L1199Shape hpos hfoldPS L1199Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1199Bank {x : Fin 6 → ℝ} (hx : x ∈ L1199Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1199TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
