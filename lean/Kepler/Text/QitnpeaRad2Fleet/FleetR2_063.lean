/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_063 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1008 -/

def L1008Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1008Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1008Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1008Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1008Cert : NLICert6 := mkRad2Cert L1008Lo L1008Hi L1008Cq L1008Wq

def L1008W : Fin 6 → PInt := rad2W L1008Cert

theorem L1008W_le : ∀ i, (L1008Cert.wq i).toQ ≤ (L1008W i).toQ := rad2W_le _

theorem L1008W_nonneg : ∀ i, 0 ≤ (L1008Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1008Wq i).toQ := by fin_cases i <;> norm_num [L1008Wq, QR.toQ]
  exact h

theorem L1008Shape : L1008Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1008Hlo : ∀ i, ((L1008Lo i).toQ : ℝ) ≤ ((L1008Cq i).toQ : ℝ) := by
  intro i
  have h : (L1008Lo i).toQ ≤ (L1008Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1008Hhi : ∀ i, ((L1008Cq i).toQ : ℝ) ≤ ((L1008Hi i).toQ : ℝ) := by
  intro i
  have h : (L1008Cq i).toQ ≤ (L1008Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1008Hwlo : ∀ i, ((L1008Cq i).toQ : ℝ) - ((L1008Lo i).toQ : ℝ) ≤ ((L1008Wq i).toQ : ℝ) := by
  intro i
  have h : (L1008Cq i).toQ - (L1008Lo i).toQ ≤ (L1008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1008Hwhi : ∀ i, ((L1008Hi i).toQ : ℝ) - ((L1008Cq i).toQ : ℝ) ≤ ((L1008Wq i).toQ : ℝ) := by
  intro i
  have h : (L1008Hi i).toQ - (L1008Cq i).toQ ≤ (L1008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1008Ctx : NLCtx L1008Cert :=
  mkCtx L1008Cert L1008Hlo L1008Hhi L1008Hwlo L1008Hwhi

/-- **The packed terminal accepts `L1008`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1008Term : pCheckTerm L1008W L1008Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1008TermPos : ∀ x ∈ L1008Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1008Ctx) L1008W_le L1008W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1008Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1008Shape pshapes_len)
    L1008Shape hpos hfoldPS L1008Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1008Bank {x : Fin 6 → ℝ} (hx : x ∈ L1008Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1008TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1009 -/

def L1009Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1009Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1009Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1009Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1009Cert : NLICert6 := mkRad2Cert L1009Lo L1009Hi L1009Cq L1009Wq

def L1009W : Fin 6 → PInt := rad2W L1009Cert

theorem L1009W_le : ∀ i, (L1009Cert.wq i).toQ ≤ (L1009W i).toQ := rad2W_le _

theorem L1009W_nonneg : ∀ i, 0 ≤ (L1009Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1009Wq i).toQ := by fin_cases i <;> norm_num [L1009Wq, QR.toQ]
  exact h

theorem L1009Shape : L1009Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1009Hlo : ∀ i, ((L1009Lo i).toQ : ℝ) ≤ ((L1009Cq i).toQ : ℝ) := by
  intro i
  have h : (L1009Lo i).toQ ≤ (L1009Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1009Hhi : ∀ i, ((L1009Cq i).toQ : ℝ) ≤ ((L1009Hi i).toQ : ℝ) := by
  intro i
  have h : (L1009Cq i).toQ ≤ (L1009Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1009Hwlo : ∀ i, ((L1009Cq i).toQ : ℝ) - ((L1009Lo i).toQ : ℝ) ≤ ((L1009Wq i).toQ : ℝ) := by
  intro i
  have h : (L1009Cq i).toQ - (L1009Lo i).toQ ≤ (L1009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1009Hwhi : ∀ i, ((L1009Hi i).toQ : ℝ) - ((L1009Cq i).toQ : ℝ) ≤ ((L1009Wq i).toQ : ℝ) := by
  intro i
  have h : (L1009Hi i).toQ - (L1009Cq i).toQ ≤ (L1009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1009Ctx : NLCtx L1009Cert :=
  mkCtx L1009Cert L1009Hlo L1009Hhi L1009Hwlo L1009Hwhi

/-- **The packed terminal accepts `L1009`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1009Term : pCheckTerm L1009W L1009Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1009TermPos : ∀ x ∈ L1009Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1009Ctx) L1009W_le L1009W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1009Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1009Shape pshapes_len)
    L1009Shape hpos hfoldPS L1009Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1009Bank {x : Fin 6 → ℝ} (hx : x ∈ L1009Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1009TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1010 -/

def L1010Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1010Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1010Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1010Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1010Cert : NLICert6 := mkRad2Cert L1010Lo L1010Hi L1010Cq L1010Wq

def L1010W : Fin 6 → PInt := rad2W L1010Cert

theorem L1010W_le : ∀ i, (L1010Cert.wq i).toQ ≤ (L1010W i).toQ := rad2W_le _

theorem L1010W_nonneg : ∀ i, 0 ≤ (L1010Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1010Wq i).toQ := by fin_cases i <;> norm_num [L1010Wq, QR.toQ]
  exact h

theorem L1010Shape : L1010Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1010Hlo : ∀ i, ((L1010Lo i).toQ : ℝ) ≤ ((L1010Cq i).toQ : ℝ) := by
  intro i
  have h : (L1010Lo i).toQ ≤ (L1010Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1010Hhi : ∀ i, ((L1010Cq i).toQ : ℝ) ≤ ((L1010Hi i).toQ : ℝ) := by
  intro i
  have h : (L1010Cq i).toQ ≤ (L1010Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1010Hwlo : ∀ i, ((L1010Cq i).toQ : ℝ) - ((L1010Lo i).toQ : ℝ) ≤ ((L1010Wq i).toQ : ℝ) := by
  intro i
  have h : (L1010Cq i).toQ - (L1010Lo i).toQ ≤ (L1010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1010Hwhi : ∀ i, ((L1010Hi i).toQ : ℝ) - ((L1010Cq i).toQ : ℝ) ≤ ((L1010Wq i).toQ : ℝ) := by
  intro i
  have h : (L1010Hi i).toQ - (L1010Cq i).toQ ≤ (L1010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1010Ctx : NLCtx L1010Cert :=
  mkCtx L1010Cert L1010Hlo L1010Hhi L1010Hwlo L1010Hwhi

/-- **The packed terminal accepts `L1010`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1010Term : pCheckTerm L1010W L1010Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1010TermPos : ∀ x ∈ L1010Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1010Ctx) L1010W_le L1010W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1010Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1010Shape pshapes_len)
    L1010Shape hpos hfoldPS L1010Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1010Bank {x : Fin 6 → ℝ} (hx : x ∈ L1010Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1010TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1011 -/

def L1011Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1011Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1011Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1011Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1011Cert : NLICert6 := mkRad2Cert L1011Lo L1011Hi L1011Cq L1011Wq

def L1011W : Fin 6 → PInt := rad2W L1011Cert

theorem L1011W_le : ∀ i, (L1011Cert.wq i).toQ ≤ (L1011W i).toQ := rad2W_le _

theorem L1011W_nonneg : ∀ i, 0 ≤ (L1011Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1011Wq i).toQ := by fin_cases i <;> norm_num [L1011Wq, QR.toQ]
  exact h

theorem L1011Shape : L1011Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1011Hlo : ∀ i, ((L1011Lo i).toQ : ℝ) ≤ ((L1011Cq i).toQ : ℝ) := by
  intro i
  have h : (L1011Lo i).toQ ≤ (L1011Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1011Hhi : ∀ i, ((L1011Cq i).toQ : ℝ) ≤ ((L1011Hi i).toQ : ℝ) := by
  intro i
  have h : (L1011Cq i).toQ ≤ (L1011Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1011Hwlo : ∀ i, ((L1011Cq i).toQ : ℝ) - ((L1011Lo i).toQ : ℝ) ≤ ((L1011Wq i).toQ : ℝ) := by
  intro i
  have h : (L1011Cq i).toQ - (L1011Lo i).toQ ≤ (L1011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1011Hwhi : ∀ i, ((L1011Hi i).toQ : ℝ) - ((L1011Cq i).toQ : ℝ) ≤ ((L1011Wq i).toQ : ℝ) := by
  intro i
  have h : (L1011Hi i).toQ - (L1011Cq i).toQ ≤ (L1011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1011Ctx : NLCtx L1011Cert :=
  mkCtx L1011Cert L1011Hlo L1011Hhi L1011Hwlo L1011Hwhi

/-- **The packed terminal accepts `L1011`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1011Term : pCheckTerm L1011W L1011Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1011TermPos : ∀ x ∈ L1011Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1011Ctx) L1011W_le L1011W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1011Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1011Shape pshapes_len)
    L1011Shape hpos hfoldPS L1011Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1011Bank {x : Fin 6 → ℝ} (hx : x ∈ L1011Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1011TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1012 -/

def L1012Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1012Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1012Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1012Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1012Cert : NLICert6 := mkRad2Cert L1012Lo L1012Hi L1012Cq L1012Wq

def L1012W : Fin 6 → PInt := rad2W L1012Cert

theorem L1012W_le : ∀ i, (L1012Cert.wq i).toQ ≤ (L1012W i).toQ := rad2W_le _

theorem L1012W_nonneg : ∀ i, 0 ≤ (L1012Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1012Wq i).toQ := by fin_cases i <;> norm_num [L1012Wq, QR.toQ]
  exact h

theorem L1012Shape : L1012Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1012Hlo : ∀ i, ((L1012Lo i).toQ : ℝ) ≤ ((L1012Cq i).toQ : ℝ) := by
  intro i
  have h : (L1012Lo i).toQ ≤ (L1012Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1012Hhi : ∀ i, ((L1012Cq i).toQ : ℝ) ≤ ((L1012Hi i).toQ : ℝ) := by
  intro i
  have h : (L1012Cq i).toQ ≤ (L1012Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1012Hwlo : ∀ i, ((L1012Cq i).toQ : ℝ) - ((L1012Lo i).toQ : ℝ) ≤ ((L1012Wq i).toQ : ℝ) := by
  intro i
  have h : (L1012Cq i).toQ - (L1012Lo i).toQ ≤ (L1012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1012Hwhi : ∀ i, ((L1012Hi i).toQ : ℝ) - ((L1012Cq i).toQ : ℝ) ≤ ((L1012Wq i).toQ : ℝ) := by
  intro i
  have h : (L1012Hi i).toQ - (L1012Cq i).toQ ≤ (L1012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1012Ctx : NLCtx L1012Cert :=
  mkCtx L1012Cert L1012Hlo L1012Hhi L1012Hwlo L1012Hwhi

/-- **The packed terminal accepts `L1012`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1012Term : pCheckTerm L1012W L1012Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1012TermPos : ∀ x ∈ L1012Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1012Ctx) L1012W_le L1012W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1012Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1012Shape pshapes_len)
    L1012Shape hpos hfoldPS L1012Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1012Bank {x : Fin 6 → ℝ} (hx : x ∈ L1012Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1012TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1013 -/

def L1013Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1013Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1013Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1013Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1013Cert : NLICert6 := mkRad2Cert L1013Lo L1013Hi L1013Cq L1013Wq

def L1013W : Fin 6 → PInt := rad2W L1013Cert

theorem L1013W_le : ∀ i, (L1013Cert.wq i).toQ ≤ (L1013W i).toQ := rad2W_le _

theorem L1013W_nonneg : ∀ i, 0 ≤ (L1013Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1013Wq i).toQ := by fin_cases i <;> norm_num [L1013Wq, QR.toQ]
  exact h

theorem L1013Shape : L1013Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1013Hlo : ∀ i, ((L1013Lo i).toQ : ℝ) ≤ ((L1013Cq i).toQ : ℝ) := by
  intro i
  have h : (L1013Lo i).toQ ≤ (L1013Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1013Hhi : ∀ i, ((L1013Cq i).toQ : ℝ) ≤ ((L1013Hi i).toQ : ℝ) := by
  intro i
  have h : (L1013Cq i).toQ ≤ (L1013Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1013Hwlo : ∀ i, ((L1013Cq i).toQ : ℝ) - ((L1013Lo i).toQ : ℝ) ≤ ((L1013Wq i).toQ : ℝ) := by
  intro i
  have h : (L1013Cq i).toQ - (L1013Lo i).toQ ≤ (L1013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1013Hwhi : ∀ i, ((L1013Hi i).toQ : ℝ) - ((L1013Cq i).toQ : ℝ) ≤ ((L1013Wq i).toQ : ℝ) := by
  intro i
  have h : (L1013Hi i).toQ - (L1013Cq i).toQ ≤ (L1013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1013Ctx : NLCtx L1013Cert :=
  mkCtx L1013Cert L1013Hlo L1013Hhi L1013Hwlo L1013Hwhi

/-- **The packed terminal accepts `L1013`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1013Term : pCheckTerm L1013W L1013Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1013TermPos : ∀ x ∈ L1013Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1013Ctx) L1013W_le L1013W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1013Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1013Shape pshapes_len)
    L1013Shape hpos hfoldPS L1013Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1013Bank {x : Fin 6 → ℝ} (hx : x ∈ L1013Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1013TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1014 -/

def L1014Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1014Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1014Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1014Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1014Cert : NLICert6 := mkRad2Cert L1014Lo L1014Hi L1014Cq L1014Wq

def L1014W : Fin 6 → PInt := rad2W L1014Cert

theorem L1014W_le : ∀ i, (L1014Cert.wq i).toQ ≤ (L1014W i).toQ := rad2W_le _

theorem L1014W_nonneg : ∀ i, 0 ≤ (L1014Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1014Wq i).toQ := by fin_cases i <;> norm_num [L1014Wq, QR.toQ]
  exact h

theorem L1014Shape : L1014Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1014Hlo : ∀ i, ((L1014Lo i).toQ : ℝ) ≤ ((L1014Cq i).toQ : ℝ) := by
  intro i
  have h : (L1014Lo i).toQ ≤ (L1014Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1014Hhi : ∀ i, ((L1014Cq i).toQ : ℝ) ≤ ((L1014Hi i).toQ : ℝ) := by
  intro i
  have h : (L1014Cq i).toQ ≤ (L1014Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1014Hwlo : ∀ i, ((L1014Cq i).toQ : ℝ) - ((L1014Lo i).toQ : ℝ) ≤ ((L1014Wq i).toQ : ℝ) := by
  intro i
  have h : (L1014Cq i).toQ - (L1014Lo i).toQ ≤ (L1014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1014Hwhi : ∀ i, ((L1014Hi i).toQ : ℝ) - ((L1014Cq i).toQ : ℝ) ≤ ((L1014Wq i).toQ : ℝ) := by
  intro i
  have h : (L1014Hi i).toQ - (L1014Cq i).toQ ≤ (L1014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1014Ctx : NLCtx L1014Cert :=
  mkCtx L1014Cert L1014Hlo L1014Hhi L1014Hwlo L1014Hwhi

/-- **The packed terminal accepts `L1014`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1014Term : pCheckTerm L1014W L1014Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1014TermPos : ∀ x ∈ L1014Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1014Ctx) L1014W_le L1014W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1014Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1014Shape pshapes_len)
    L1014Shape hpos hfoldPS L1014Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1014Bank {x : Fin 6 → ℝ} (hx : x ∈ L1014Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1014TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1015 -/

def L1015Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1015Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1015Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1015Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1015Cert : NLICert6 := mkRad2Cert L1015Lo L1015Hi L1015Cq L1015Wq

def L1015W : Fin 6 → PInt := rad2W L1015Cert

theorem L1015W_le : ∀ i, (L1015Cert.wq i).toQ ≤ (L1015W i).toQ := rad2W_le _

theorem L1015W_nonneg : ∀ i, 0 ≤ (L1015Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1015Wq i).toQ := by fin_cases i <;> norm_num [L1015Wq, QR.toQ]
  exact h

theorem L1015Shape : L1015Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1015Hlo : ∀ i, ((L1015Lo i).toQ : ℝ) ≤ ((L1015Cq i).toQ : ℝ) := by
  intro i
  have h : (L1015Lo i).toQ ≤ (L1015Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1015Hhi : ∀ i, ((L1015Cq i).toQ : ℝ) ≤ ((L1015Hi i).toQ : ℝ) := by
  intro i
  have h : (L1015Cq i).toQ ≤ (L1015Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1015Hwlo : ∀ i, ((L1015Cq i).toQ : ℝ) - ((L1015Lo i).toQ : ℝ) ≤ ((L1015Wq i).toQ : ℝ) := by
  intro i
  have h : (L1015Cq i).toQ - (L1015Lo i).toQ ≤ (L1015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1015Hwhi : ∀ i, ((L1015Hi i).toQ : ℝ) - ((L1015Cq i).toQ : ℝ) ≤ ((L1015Wq i).toQ : ℝ) := by
  intro i
  have h : (L1015Hi i).toQ - (L1015Cq i).toQ ≤ (L1015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1015Ctx : NLCtx L1015Cert :=
  mkCtx L1015Cert L1015Hlo L1015Hhi L1015Hwlo L1015Hwhi

/-- **The packed terminal accepts `L1015`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1015Term : pCheckTerm L1015W L1015Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1015TermPos : ∀ x ∈ L1015Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1015Ctx) L1015W_le L1015W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1015Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1015Shape pshapes_len)
    L1015Shape hpos hfoldPS L1015Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1015Bank {x : Fin 6 → ℝ} (hx : x ∈ L1015Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1015TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1016 -/

def L1016Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1016Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1016Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1016Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1016Cert : NLICert6 := mkRad2Cert L1016Lo L1016Hi L1016Cq L1016Wq

def L1016W : Fin 6 → PInt := rad2W L1016Cert

theorem L1016W_le : ∀ i, (L1016Cert.wq i).toQ ≤ (L1016W i).toQ := rad2W_le _

theorem L1016W_nonneg : ∀ i, 0 ≤ (L1016Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1016Wq i).toQ := by fin_cases i <;> norm_num [L1016Wq, QR.toQ]
  exact h

theorem L1016Shape : L1016Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1016Hlo : ∀ i, ((L1016Lo i).toQ : ℝ) ≤ ((L1016Cq i).toQ : ℝ) := by
  intro i
  have h : (L1016Lo i).toQ ≤ (L1016Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1016Hhi : ∀ i, ((L1016Cq i).toQ : ℝ) ≤ ((L1016Hi i).toQ : ℝ) := by
  intro i
  have h : (L1016Cq i).toQ ≤ (L1016Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1016Hwlo : ∀ i, ((L1016Cq i).toQ : ℝ) - ((L1016Lo i).toQ : ℝ) ≤ ((L1016Wq i).toQ : ℝ) := by
  intro i
  have h : (L1016Cq i).toQ - (L1016Lo i).toQ ≤ (L1016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1016Hwhi : ∀ i, ((L1016Hi i).toQ : ℝ) - ((L1016Cq i).toQ : ℝ) ≤ ((L1016Wq i).toQ : ℝ) := by
  intro i
  have h : (L1016Hi i).toQ - (L1016Cq i).toQ ≤ (L1016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1016Ctx : NLCtx L1016Cert :=
  mkCtx L1016Cert L1016Hlo L1016Hhi L1016Hwlo L1016Hwhi

/-- **The packed terminal accepts `L1016`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1016Term : pCheckTerm L1016W L1016Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1016TermPos : ∀ x ∈ L1016Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1016Ctx) L1016W_le L1016W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1016Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1016Shape pshapes_len)
    L1016Shape hpos hfoldPS L1016Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1016Bank {x : Fin 6 → ℝ} (hx : x ∈ L1016Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1016TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1017 -/

def L1017Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1017Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1017Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1017Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1017Cert : NLICert6 := mkRad2Cert L1017Lo L1017Hi L1017Cq L1017Wq

def L1017W : Fin 6 → PInt := rad2W L1017Cert

theorem L1017W_le : ∀ i, (L1017Cert.wq i).toQ ≤ (L1017W i).toQ := rad2W_le _

theorem L1017W_nonneg : ∀ i, 0 ≤ (L1017Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1017Wq i).toQ := by fin_cases i <;> norm_num [L1017Wq, QR.toQ]
  exact h

theorem L1017Shape : L1017Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1017Hlo : ∀ i, ((L1017Lo i).toQ : ℝ) ≤ ((L1017Cq i).toQ : ℝ) := by
  intro i
  have h : (L1017Lo i).toQ ≤ (L1017Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1017Hhi : ∀ i, ((L1017Cq i).toQ : ℝ) ≤ ((L1017Hi i).toQ : ℝ) := by
  intro i
  have h : (L1017Cq i).toQ ≤ (L1017Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1017Hwlo : ∀ i, ((L1017Cq i).toQ : ℝ) - ((L1017Lo i).toQ : ℝ) ≤ ((L1017Wq i).toQ : ℝ) := by
  intro i
  have h : (L1017Cq i).toQ - (L1017Lo i).toQ ≤ (L1017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1017Hwhi : ∀ i, ((L1017Hi i).toQ : ℝ) - ((L1017Cq i).toQ : ℝ) ≤ ((L1017Wq i).toQ : ℝ) := by
  intro i
  have h : (L1017Hi i).toQ - (L1017Cq i).toQ ≤ (L1017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1017Ctx : NLCtx L1017Cert :=
  mkCtx L1017Cert L1017Hlo L1017Hhi L1017Hwlo L1017Hwhi

/-- **The packed terminal accepts `L1017`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1017Term : pCheckTerm L1017W L1017Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1017TermPos : ∀ x ∈ L1017Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1017Ctx) L1017W_le L1017W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1017Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1017Shape pshapes_len)
    L1017Shape hpos hfoldPS L1017Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1017Bank {x : Fin 6 → ℝ} (hx : x ∈ L1017Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1017TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1018 -/

def L1018Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1018Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1018Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1018Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1018Cert : NLICert6 := mkRad2Cert L1018Lo L1018Hi L1018Cq L1018Wq

def L1018W : Fin 6 → PInt := rad2W L1018Cert

theorem L1018W_le : ∀ i, (L1018Cert.wq i).toQ ≤ (L1018W i).toQ := rad2W_le _

theorem L1018W_nonneg : ∀ i, 0 ≤ (L1018Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1018Wq i).toQ := by fin_cases i <;> norm_num [L1018Wq, QR.toQ]
  exact h

theorem L1018Shape : L1018Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1018Hlo : ∀ i, ((L1018Lo i).toQ : ℝ) ≤ ((L1018Cq i).toQ : ℝ) := by
  intro i
  have h : (L1018Lo i).toQ ≤ (L1018Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1018Hhi : ∀ i, ((L1018Cq i).toQ : ℝ) ≤ ((L1018Hi i).toQ : ℝ) := by
  intro i
  have h : (L1018Cq i).toQ ≤ (L1018Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1018Hwlo : ∀ i, ((L1018Cq i).toQ : ℝ) - ((L1018Lo i).toQ : ℝ) ≤ ((L1018Wq i).toQ : ℝ) := by
  intro i
  have h : (L1018Cq i).toQ - (L1018Lo i).toQ ≤ (L1018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1018Hwhi : ∀ i, ((L1018Hi i).toQ : ℝ) - ((L1018Cq i).toQ : ℝ) ≤ ((L1018Wq i).toQ : ℝ) := by
  intro i
  have h : (L1018Hi i).toQ - (L1018Cq i).toQ ≤ (L1018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1018Ctx : NLCtx L1018Cert :=
  mkCtx L1018Cert L1018Hlo L1018Hhi L1018Hwlo L1018Hwhi

/-- **The packed terminal accepts `L1018`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1018Term : pCheckTerm L1018W L1018Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1018TermPos : ∀ x ∈ L1018Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1018Ctx) L1018W_le L1018W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1018Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1018Shape pshapes_len)
    L1018Shape hpos hfoldPS L1018Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1018Bank {x : Fin 6 → ℝ} (hx : x ∈ L1018Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1018TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1019 -/

def L1019Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1019Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1019Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1019Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1019Cert : NLICert6 := mkRad2Cert L1019Lo L1019Hi L1019Cq L1019Wq

def L1019W : Fin 6 → PInt := rad2W L1019Cert

theorem L1019W_le : ∀ i, (L1019Cert.wq i).toQ ≤ (L1019W i).toQ := rad2W_le _

theorem L1019W_nonneg : ∀ i, 0 ≤ (L1019Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1019Wq i).toQ := by fin_cases i <;> norm_num [L1019Wq, QR.toQ]
  exact h

theorem L1019Shape : L1019Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1019Hlo : ∀ i, ((L1019Lo i).toQ : ℝ) ≤ ((L1019Cq i).toQ : ℝ) := by
  intro i
  have h : (L1019Lo i).toQ ≤ (L1019Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1019Hhi : ∀ i, ((L1019Cq i).toQ : ℝ) ≤ ((L1019Hi i).toQ : ℝ) := by
  intro i
  have h : (L1019Cq i).toQ ≤ (L1019Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1019Hwlo : ∀ i, ((L1019Cq i).toQ : ℝ) - ((L1019Lo i).toQ : ℝ) ≤ ((L1019Wq i).toQ : ℝ) := by
  intro i
  have h : (L1019Cq i).toQ - (L1019Lo i).toQ ≤ (L1019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1019Hwhi : ∀ i, ((L1019Hi i).toQ : ℝ) - ((L1019Cq i).toQ : ℝ) ≤ ((L1019Wq i).toQ : ℝ) := by
  intro i
  have h : (L1019Hi i).toQ - (L1019Cq i).toQ ≤ (L1019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1019Ctx : NLCtx L1019Cert :=
  mkCtx L1019Cert L1019Hlo L1019Hhi L1019Hwlo L1019Hwhi

/-- **The packed terminal accepts `L1019`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1019Term : pCheckTerm L1019W L1019Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1019TermPos : ∀ x ∈ L1019Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1019Ctx) L1019W_le L1019W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1019Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1019Shape pshapes_len)
    L1019Shape hpos hfoldPS L1019Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1019Bank {x : Fin 6 → ℝ} (hx : x ∈ L1019Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1019TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1020 -/

def L1020Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1020Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1020Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1020Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1020Cert : NLICert6 := mkRad2Cert L1020Lo L1020Hi L1020Cq L1020Wq

def L1020W : Fin 6 → PInt := rad2W L1020Cert

theorem L1020W_le : ∀ i, (L1020Cert.wq i).toQ ≤ (L1020W i).toQ := rad2W_le _

theorem L1020W_nonneg : ∀ i, 0 ≤ (L1020Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1020Wq i).toQ := by fin_cases i <;> norm_num [L1020Wq, QR.toQ]
  exact h

theorem L1020Shape : L1020Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1020Hlo : ∀ i, ((L1020Lo i).toQ : ℝ) ≤ ((L1020Cq i).toQ : ℝ) := by
  intro i
  have h : (L1020Lo i).toQ ≤ (L1020Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1020Hhi : ∀ i, ((L1020Cq i).toQ : ℝ) ≤ ((L1020Hi i).toQ : ℝ) := by
  intro i
  have h : (L1020Cq i).toQ ≤ (L1020Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1020Hwlo : ∀ i, ((L1020Cq i).toQ : ℝ) - ((L1020Lo i).toQ : ℝ) ≤ ((L1020Wq i).toQ : ℝ) := by
  intro i
  have h : (L1020Cq i).toQ - (L1020Lo i).toQ ≤ (L1020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1020Hwhi : ∀ i, ((L1020Hi i).toQ : ℝ) - ((L1020Cq i).toQ : ℝ) ≤ ((L1020Wq i).toQ : ℝ) := by
  intro i
  have h : (L1020Hi i).toQ - (L1020Cq i).toQ ≤ (L1020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1020Ctx : NLCtx L1020Cert :=
  mkCtx L1020Cert L1020Hlo L1020Hhi L1020Hwlo L1020Hwhi

/-- **The packed terminal accepts `L1020`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1020Term : pCheckTerm L1020W L1020Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1020TermPos : ∀ x ∈ L1020Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1020Ctx) L1020W_le L1020W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1020Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1020Shape pshapes_len)
    L1020Shape hpos hfoldPS L1020Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1020Bank {x : Fin 6 → ℝ} (hx : x ∈ L1020Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1020TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1021 -/

def L1021Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1021Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1021Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1021Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1021Cert : NLICert6 := mkRad2Cert L1021Lo L1021Hi L1021Cq L1021Wq

def L1021W : Fin 6 → PInt := rad2W L1021Cert

theorem L1021W_le : ∀ i, (L1021Cert.wq i).toQ ≤ (L1021W i).toQ := rad2W_le _

theorem L1021W_nonneg : ∀ i, 0 ≤ (L1021Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1021Wq i).toQ := by fin_cases i <;> norm_num [L1021Wq, QR.toQ]
  exact h

theorem L1021Shape : L1021Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1021Hlo : ∀ i, ((L1021Lo i).toQ : ℝ) ≤ ((L1021Cq i).toQ : ℝ) := by
  intro i
  have h : (L1021Lo i).toQ ≤ (L1021Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1021Hhi : ∀ i, ((L1021Cq i).toQ : ℝ) ≤ ((L1021Hi i).toQ : ℝ) := by
  intro i
  have h : (L1021Cq i).toQ ≤ (L1021Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1021Hwlo : ∀ i, ((L1021Cq i).toQ : ℝ) - ((L1021Lo i).toQ : ℝ) ≤ ((L1021Wq i).toQ : ℝ) := by
  intro i
  have h : (L1021Cq i).toQ - (L1021Lo i).toQ ≤ (L1021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1021Hwhi : ∀ i, ((L1021Hi i).toQ : ℝ) - ((L1021Cq i).toQ : ℝ) ≤ ((L1021Wq i).toQ : ℝ) := by
  intro i
  have h : (L1021Hi i).toQ - (L1021Cq i).toQ ≤ (L1021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1021Ctx : NLCtx L1021Cert :=
  mkCtx L1021Cert L1021Hlo L1021Hhi L1021Hwlo L1021Hwhi

/-- **The packed terminal accepts `L1021`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1021Term : pCheckTerm L1021W L1021Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1021TermPos : ∀ x ∈ L1021Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1021Ctx) L1021W_le L1021W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1021Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1021Shape pshapes_len)
    L1021Shape hpos hfoldPS L1021Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1021Bank {x : Fin 6 → ℝ} (hx : x ∈ L1021Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1021TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1022 -/

def L1022Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1022Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1022Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1022Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1022Cert : NLICert6 := mkRad2Cert L1022Lo L1022Hi L1022Cq L1022Wq

def L1022W : Fin 6 → PInt := rad2W L1022Cert

theorem L1022W_le : ∀ i, (L1022Cert.wq i).toQ ≤ (L1022W i).toQ := rad2W_le _

theorem L1022W_nonneg : ∀ i, 0 ≤ (L1022Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1022Wq i).toQ := by fin_cases i <;> norm_num [L1022Wq, QR.toQ]
  exact h

theorem L1022Shape : L1022Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1022Hlo : ∀ i, ((L1022Lo i).toQ : ℝ) ≤ ((L1022Cq i).toQ : ℝ) := by
  intro i
  have h : (L1022Lo i).toQ ≤ (L1022Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1022Hhi : ∀ i, ((L1022Cq i).toQ : ℝ) ≤ ((L1022Hi i).toQ : ℝ) := by
  intro i
  have h : (L1022Cq i).toQ ≤ (L1022Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1022Hwlo : ∀ i, ((L1022Cq i).toQ : ℝ) - ((L1022Lo i).toQ : ℝ) ≤ ((L1022Wq i).toQ : ℝ) := by
  intro i
  have h : (L1022Cq i).toQ - (L1022Lo i).toQ ≤ (L1022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1022Hwhi : ∀ i, ((L1022Hi i).toQ : ℝ) - ((L1022Cq i).toQ : ℝ) ≤ ((L1022Wq i).toQ : ℝ) := by
  intro i
  have h : (L1022Hi i).toQ - (L1022Cq i).toQ ≤ (L1022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1022Ctx : NLCtx L1022Cert :=
  mkCtx L1022Cert L1022Hlo L1022Hhi L1022Hwlo L1022Hwhi

/-- **The packed terminal accepts `L1022`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1022Term : pCheckTerm L1022W L1022Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1022TermPos : ∀ x ∈ L1022Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1022Ctx) L1022W_le L1022W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1022Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1022Shape pshapes_len)
    L1022Shape hpos hfoldPS L1022Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1022Bank {x : Fin 6 → ℝ} (hx : x ∈ L1022Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1022TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1023 -/

def L1023Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1023Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1023Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1023Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1023Cert : NLICert6 := mkRad2Cert L1023Lo L1023Hi L1023Cq L1023Wq

def L1023W : Fin 6 → PInt := rad2W L1023Cert

theorem L1023W_le : ∀ i, (L1023Cert.wq i).toQ ≤ (L1023W i).toQ := rad2W_le _

theorem L1023W_nonneg : ∀ i, 0 ≤ (L1023Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1023Wq i).toQ := by fin_cases i <;> norm_num [L1023Wq, QR.toQ]
  exact h

theorem L1023Shape : L1023Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1023Hlo : ∀ i, ((L1023Lo i).toQ : ℝ) ≤ ((L1023Cq i).toQ : ℝ) := by
  intro i
  have h : (L1023Lo i).toQ ≤ (L1023Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1023Hhi : ∀ i, ((L1023Cq i).toQ : ℝ) ≤ ((L1023Hi i).toQ : ℝ) := by
  intro i
  have h : (L1023Cq i).toQ ≤ (L1023Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1023Hwlo : ∀ i, ((L1023Cq i).toQ : ℝ) - ((L1023Lo i).toQ : ℝ) ≤ ((L1023Wq i).toQ : ℝ) := by
  intro i
  have h : (L1023Cq i).toQ - (L1023Lo i).toQ ≤ (L1023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1023Hwhi : ∀ i, ((L1023Hi i).toQ : ℝ) - ((L1023Cq i).toQ : ℝ) ≤ ((L1023Wq i).toQ : ℝ) := by
  intro i
  have h : (L1023Hi i).toQ - (L1023Cq i).toQ ≤ (L1023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1023Ctx : NLCtx L1023Cert :=
  mkCtx L1023Cert L1023Hlo L1023Hhi L1023Hwlo L1023Hwhi

/-- **The packed terminal accepts `L1023`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1023Term : pCheckTerm L1023W L1023Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1023TermPos : ∀ x ∈ L1023Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1023Ctx) L1023W_le L1023W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1023Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1023Shape pshapes_len)
    L1023Shape hpos hfoldPS L1023Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1023Bank {x : Fin 6 → ℝ} (hx : x ∈ L1023Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1023TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
