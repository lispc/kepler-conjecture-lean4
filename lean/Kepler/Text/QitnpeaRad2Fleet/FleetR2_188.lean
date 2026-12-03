/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_188 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3008 -/

def L3008Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3008Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3008Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3008Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3008Cert : NLICert6 := mkRad2Cert L3008Lo L3008Hi L3008Cq L3008Wq

def L3008W : Fin 6 → PInt := rad2W L3008Cert

theorem L3008W_le : ∀ i, (L3008Cert.wq i).toQ ≤ (L3008W i).toQ := rad2W_le _

theorem L3008W_nonneg : ∀ i, 0 ≤ (L3008Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3008Wq i).toQ := by fin_cases i <;> norm_num [L3008Wq, QR.toQ]
  exact h

theorem L3008Shape : L3008Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3008Hlo : ∀ i, ((L3008Lo i).toQ : ℝ) ≤ ((L3008Cq i).toQ : ℝ) := by
  intro i
  have h : (L3008Lo i).toQ ≤ (L3008Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3008Hhi : ∀ i, ((L3008Cq i).toQ : ℝ) ≤ ((L3008Hi i).toQ : ℝ) := by
  intro i
  have h : (L3008Cq i).toQ ≤ (L3008Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3008Hwlo : ∀ i, ((L3008Cq i).toQ : ℝ) - ((L3008Lo i).toQ : ℝ) ≤ ((L3008Wq i).toQ : ℝ) := by
  intro i
  have h : (L3008Cq i).toQ - (L3008Lo i).toQ ≤ (L3008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3008Hwhi : ∀ i, ((L3008Hi i).toQ : ℝ) - ((L3008Cq i).toQ : ℝ) ≤ ((L3008Wq i).toQ : ℝ) := by
  intro i
  have h : (L3008Hi i).toQ - (L3008Cq i).toQ ≤ (L3008Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3008Ctx : NLCtx L3008Cert :=
  mkCtx L3008Cert L3008Hlo L3008Hhi L3008Hwlo L3008Hwhi

/-- **The packed terminal accepts `L3008`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3008Term : pCheckTerm L3008W L3008Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3008TermPos : ∀ x ∈ L3008Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3008Ctx) L3008W_le L3008W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3008Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3008Shape pshapes_len)
    L3008Shape hpos hfoldPS L3008Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3008Bank {x : Fin 6 → ℝ} (hx : x ∈ L3008Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3008TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3009 -/

def L3009Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3009Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3009Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3009Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3009Cert : NLICert6 := mkRad2Cert L3009Lo L3009Hi L3009Cq L3009Wq

def L3009W : Fin 6 → PInt := rad2W L3009Cert

theorem L3009W_le : ∀ i, (L3009Cert.wq i).toQ ≤ (L3009W i).toQ := rad2W_le _

theorem L3009W_nonneg : ∀ i, 0 ≤ (L3009Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3009Wq i).toQ := by fin_cases i <;> norm_num [L3009Wq, QR.toQ]
  exact h

theorem L3009Shape : L3009Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3009Hlo : ∀ i, ((L3009Lo i).toQ : ℝ) ≤ ((L3009Cq i).toQ : ℝ) := by
  intro i
  have h : (L3009Lo i).toQ ≤ (L3009Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3009Hhi : ∀ i, ((L3009Cq i).toQ : ℝ) ≤ ((L3009Hi i).toQ : ℝ) := by
  intro i
  have h : (L3009Cq i).toQ ≤ (L3009Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3009Hwlo : ∀ i, ((L3009Cq i).toQ : ℝ) - ((L3009Lo i).toQ : ℝ) ≤ ((L3009Wq i).toQ : ℝ) := by
  intro i
  have h : (L3009Cq i).toQ - (L3009Lo i).toQ ≤ (L3009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3009Hwhi : ∀ i, ((L3009Hi i).toQ : ℝ) - ((L3009Cq i).toQ : ℝ) ≤ ((L3009Wq i).toQ : ℝ) := by
  intro i
  have h : (L3009Hi i).toQ - (L3009Cq i).toQ ≤ (L3009Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3009Ctx : NLCtx L3009Cert :=
  mkCtx L3009Cert L3009Hlo L3009Hhi L3009Hwlo L3009Hwhi

/-- **The packed terminal accepts `L3009`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3009Term : pCheckTerm L3009W L3009Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3009TermPos : ∀ x ∈ L3009Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3009Ctx) L3009W_le L3009W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3009Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3009Shape pshapes_len)
    L3009Shape hpos hfoldPS L3009Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3009Bank {x : Fin 6 → ℝ} (hx : x ∈ L3009Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3009TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3010 -/

def L3010Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3010Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3010Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3010Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3010Cert : NLICert6 := mkRad2Cert L3010Lo L3010Hi L3010Cq L3010Wq

def L3010W : Fin 6 → PInt := rad2W L3010Cert

theorem L3010W_le : ∀ i, (L3010Cert.wq i).toQ ≤ (L3010W i).toQ := rad2W_le _

theorem L3010W_nonneg : ∀ i, 0 ≤ (L3010Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3010Wq i).toQ := by fin_cases i <;> norm_num [L3010Wq, QR.toQ]
  exact h

theorem L3010Shape : L3010Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3010Hlo : ∀ i, ((L3010Lo i).toQ : ℝ) ≤ ((L3010Cq i).toQ : ℝ) := by
  intro i
  have h : (L3010Lo i).toQ ≤ (L3010Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3010Hhi : ∀ i, ((L3010Cq i).toQ : ℝ) ≤ ((L3010Hi i).toQ : ℝ) := by
  intro i
  have h : (L3010Cq i).toQ ≤ (L3010Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3010Hwlo : ∀ i, ((L3010Cq i).toQ : ℝ) - ((L3010Lo i).toQ : ℝ) ≤ ((L3010Wq i).toQ : ℝ) := by
  intro i
  have h : (L3010Cq i).toQ - (L3010Lo i).toQ ≤ (L3010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3010Hwhi : ∀ i, ((L3010Hi i).toQ : ℝ) - ((L3010Cq i).toQ : ℝ) ≤ ((L3010Wq i).toQ : ℝ) := by
  intro i
  have h : (L3010Hi i).toQ - (L3010Cq i).toQ ≤ (L3010Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3010Ctx : NLCtx L3010Cert :=
  mkCtx L3010Cert L3010Hlo L3010Hhi L3010Hwlo L3010Hwhi

/-- **The packed terminal accepts `L3010`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3010Term : pCheckTerm L3010W L3010Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3010TermPos : ∀ x ∈ L3010Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3010Ctx) L3010W_le L3010W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3010Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3010Shape pshapes_len)
    L3010Shape hpos hfoldPS L3010Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3010Bank {x : Fin 6 → ℝ} (hx : x ∈ L3010Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3010TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3011 -/

def L3011Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L3011Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3011Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3011Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3011Cert : NLICert6 := mkRad2Cert L3011Lo L3011Hi L3011Cq L3011Wq

def L3011W : Fin 6 → PInt := rad2W L3011Cert

theorem L3011W_le : ∀ i, (L3011Cert.wq i).toQ ≤ (L3011W i).toQ := rad2W_le _

theorem L3011W_nonneg : ∀ i, 0 ≤ (L3011Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3011Wq i).toQ := by fin_cases i <;> norm_num [L3011Wq, QR.toQ]
  exact h

theorem L3011Shape : L3011Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3011Hlo : ∀ i, ((L3011Lo i).toQ : ℝ) ≤ ((L3011Cq i).toQ : ℝ) := by
  intro i
  have h : (L3011Lo i).toQ ≤ (L3011Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3011Hhi : ∀ i, ((L3011Cq i).toQ : ℝ) ≤ ((L3011Hi i).toQ : ℝ) := by
  intro i
  have h : (L3011Cq i).toQ ≤ (L3011Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3011Hwlo : ∀ i, ((L3011Cq i).toQ : ℝ) - ((L3011Lo i).toQ : ℝ) ≤ ((L3011Wq i).toQ : ℝ) := by
  intro i
  have h : (L3011Cq i).toQ - (L3011Lo i).toQ ≤ (L3011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3011Hwhi : ∀ i, ((L3011Hi i).toQ : ℝ) - ((L3011Cq i).toQ : ℝ) ≤ ((L3011Wq i).toQ : ℝ) := by
  intro i
  have h : (L3011Hi i).toQ - (L3011Cq i).toQ ≤ (L3011Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3011Ctx : NLCtx L3011Cert :=
  mkCtx L3011Cert L3011Hlo L3011Hhi L3011Hwlo L3011Hwhi

/-- **The packed terminal accepts `L3011`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3011Term : pCheckTerm L3011W L3011Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3011TermPos : ∀ x ∈ L3011Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3011Ctx) L3011W_le L3011W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3011Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3011Shape pshapes_len)
    L3011Shape hpos hfoldPS L3011Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3011Bank {x : Fin 6 → ℝ} (hx : x ∈ L3011Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3011TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3012 -/

def L3012Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L3012Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3012Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3012Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3012Cert : NLICert6 := mkRad2Cert L3012Lo L3012Hi L3012Cq L3012Wq

def L3012W : Fin 6 → PInt := rad2W L3012Cert

theorem L3012W_le : ∀ i, (L3012Cert.wq i).toQ ≤ (L3012W i).toQ := rad2W_le _

theorem L3012W_nonneg : ∀ i, 0 ≤ (L3012Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3012Wq i).toQ := by fin_cases i <;> norm_num [L3012Wq, QR.toQ]
  exact h

theorem L3012Shape : L3012Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3012Hlo : ∀ i, ((L3012Lo i).toQ : ℝ) ≤ ((L3012Cq i).toQ : ℝ) := by
  intro i
  have h : (L3012Lo i).toQ ≤ (L3012Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3012Hhi : ∀ i, ((L3012Cq i).toQ : ℝ) ≤ ((L3012Hi i).toQ : ℝ) := by
  intro i
  have h : (L3012Cq i).toQ ≤ (L3012Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3012Hwlo : ∀ i, ((L3012Cq i).toQ : ℝ) - ((L3012Lo i).toQ : ℝ) ≤ ((L3012Wq i).toQ : ℝ) := by
  intro i
  have h : (L3012Cq i).toQ - (L3012Lo i).toQ ≤ (L3012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3012Hwhi : ∀ i, ((L3012Hi i).toQ : ℝ) - ((L3012Cq i).toQ : ℝ) ≤ ((L3012Wq i).toQ : ℝ) := by
  intro i
  have h : (L3012Hi i).toQ - (L3012Cq i).toQ ≤ (L3012Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3012Ctx : NLCtx L3012Cert :=
  mkCtx L3012Cert L3012Hlo L3012Hhi L3012Hwlo L3012Hwhi

/-- **The packed terminal accepts `L3012`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3012Term : pCheckTerm L3012W L3012Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3012TermPos : ∀ x ∈ L3012Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3012Ctx) L3012W_le L3012W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3012Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3012Shape pshapes_len)
    L3012Shape hpos hfoldPS L3012Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3012Bank {x : Fin 6 → ℝ} (hx : x ∈ L3012Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3012TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3013 -/

def L3013Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3013Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3013Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3013Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3013Cert : NLICert6 := mkRad2Cert L3013Lo L3013Hi L3013Cq L3013Wq

def L3013W : Fin 6 → PInt := rad2W L3013Cert

theorem L3013W_le : ∀ i, (L3013Cert.wq i).toQ ≤ (L3013W i).toQ := rad2W_le _

theorem L3013W_nonneg : ∀ i, 0 ≤ (L3013Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3013Wq i).toQ := by fin_cases i <;> norm_num [L3013Wq, QR.toQ]
  exact h

theorem L3013Shape : L3013Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3013Hlo : ∀ i, ((L3013Lo i).toQ : ℝ) ≤ ((L3013Cq i).toQ : ℝ) := by
  intro i
  have h : (L3013Lo i).toQ ≤ (L3013Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3013Hhi : ∀ i, ((L3013Cq i).toQ : ℝ) ≤ ((L3013Hi i).toQ : ℝ) := by
  intro i
  have h : (L3013Cq i).toQ ≤ (L3013Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3013Hwlo : ∀ i, ((L3013Cq i).toQ : ℝ) - ((L3013Lo i).toQ : ℝ) ≤ ((L3013Wq i).toQ : ℝ) := by
  intro i
  have h : (L3013Cq i).toQ - (L3013Lo i).toQ ≤ (L3013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3013Hwhi : ∀ i, ((L3013Hi i).toQ : ℝ) - ((L3013Cq i).toQ : ℝ) ≤ ((L3013Wq i).toQ : ℝ) := by
  intro i
  have h : (L3013Hi i).toQ - (L3013Cq i).toQ ≤ (L3013Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3013Ctx : NLCtx L3013Cert :=
  mkCtx L3013Cert L3013Hlo L3013Hhi L3013Hwlo L3013Hwhi

/-- **The packed terminal accepts `L3013`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3013Term : pCheckTerm L3013W L3013Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3013TermPos : ∀ x ∈ L3013Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3013Ctx) L3013W_le L3013W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3013Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3013Shape pshapes_len)
    L3013Shape hpos hfoldPS L3013Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3013Bank {x : Fin 6 → ℝ} (hx : x ∈ L3013Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3013TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3014 -/

def L3014Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3014Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3014Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3014Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3014Cert : NLICert6 := mkRad2Cert L3014Lo L3014Hi L3014Cq L3014Wq

def L3014W : Fin 6 → PInt := rad2W L3014Cert

theorem L3014W_le : ∀ i, (L3014Cert.wq i).toQ ≤ (L3014W i).toQ := rad2W_le _

theorem L3014W_nonneg : ∀ i, 0 ≤ (L3014Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3014Wq i).toQ := by fin_cases i <;> norm_num [L3014Wq, QR.toQ]
  exact h

theorem L3014Shape : L3014Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3014Hlo : ∀ i, ((L3014Lo i).toQ : ℝ) ≤ ((L3014Cq i).toQ : ℝ) := by
  intro i
  have h : (L3014Lo i).toQ ≤ (L3014Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3014Hhi : ∀ i, ((L3014Cq i).toQ : ℝ) ≤ ((L3014Hi i).toQ : ℝ) := by
  intro i
  have h : (L3014Cq i).toQ ≤ (L3014Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3014Hwlo : ∀ i, ((L3014Cq i).toQ : ℝ) - ((L3014Lo i).toQ : ℝ) ≤ ((L3014Wq i).toQ : ℝ) := by
  intro i
  have h : (L3014Cq i).toQ - (L3014Lo i).toQ ≤ (L3014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3014Hwhi : ∀ i, ((L3014Hi i).toQ : ℝ) - ((L3014Cq i).toQ : ℝ) ≤ ((L3014Wq i).toQ : ℝ) := by
  intro i
  have h : (L3014Hi i).toQ - (L3014Cq i).toQ ≤ (L3014Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3014Ctx : NLCtx L3014Cert :=
  mkCtx L3014Cert L3014Hlo L3014Hhi L3014Hwlo L3014Hwhi

/-- **The packed terminal accepts `L3014`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3014Term : pCheckTerm L3014W L3014Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3014TermPos : ∀ x ∈ L3014Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3014Ctx) L3014W_le L3014W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3014Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3014Shape pshapes_len)
    L3014Shape hpos hfoldPS L3014Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3014Bank {x : Fin 6 → ℝ} (hx : x ∈ L3014Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3014TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3015 -/

def L3015Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3015Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3015Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3015Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3015Cert : NLICert6 := mkRad2Cert L3015Lo L3015Hi L3015Cq L3015Wq

def L3015W : Fin 6 → PInt := rad2W L3015Cert

theorem L3015W_le : ∀ i, (L3015Cert.wq i).toQ ≤ (L3015W i).toQ := rad2W_le _

theorem L3015W_nonneg : ∀ i, 0 ≤ (L3015Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3015Wq i).toQ := by fin_cases i <;> norm_num [L3015Wq, QR.toQ]
  exact h

theorem L3015Shape : L3015Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3015Hlo : ∀ i, ((L3015Lo i).toQ : ℝ) ≤ ((L3015Cq i).toQ : ℝ) := by
  intro i
  have h : (L3015Lo i).toQ ≤ (L3015Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3015Hhi : ∀ i, ((L3015Cq i).toQ : ℝ) ≤ ((L3015Hi i).toQ : ℝ) := by
  intro i
  have h : (L3015Cq i).toQ ≤ (L3015Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3015Hwlo : ∀ i, ((L3015Cq i).toQ : ℝ) - ((L3015Lo i).toQ : ℝ) ≤ ((L3015Wq i).toQ : ℝ) := by
  intro i
  have h : (L3015Cq i).toQ - (L3015Lo i).toQ ≤ (L3015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3015Hwhi : ∀ i, ((L3015Hi i).toQ : ℝ) - ((L3015Cq i).toQ : ℝ) ≤ ((L3015Wq i).toQ : ℝ) := by
  intro i
  have h : (L3015Hi i).toQ - (L3015Cq i).toQ ≤ (L3015Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3015Ctx : NLCtx L3015Cert :=
  mkCtx L3015Cert L3015Hlo L3015Hhi L3015Hwlo L3015Hwhi

/-- **The packed terminal accepts `L3015`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3015Term : pCheckTerm L3015W L3015Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3015TermPos : ∀ x ∈ L3015Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3015Ctx) L3015W_le L3015W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3015Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3015Shape pshapes_len)
    L3015Shape hpos hfoldPS L3015Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3015Bank {x : Fin 6 → ℝ} (hx : x ∈ L3015Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3015TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3016 -/

def L3016Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3016Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3016Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3016Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3016Cert : NLICert6 := mkRad2Cert L3016Lo L3016Hi L3016Cq L3016Wq

def L3016W : Fin 6 → PInt := rad2W L3016Cert

theorem L3016W_le : ∀ i, (L3016Cert.wq i).toQ ≤ (L3016W i).toQ := rad2W_le _

theorem L3016W_nonneg : ∀ i, 0 ≤ (L3016Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3016Wq i).toQ := by fin_cases i <;> norm_num [L3016Wq, QR.toQ]
  exact h

theorem L3016Shape : L3016Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3016Hlo : ∀ i, ((L3016Lo i).toQ : ℝ) ≤ ((L3016Cq i).toQ : ℝ) := by
  intro i
  have h : (L3016Lo i).toQ ≤ (L3016Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3016Hhi : ∀ i, ((L3016Cq i).toQ : ℝ) ≤ ((L3016Hi i).toQ : ℝ) := by
  intro i
  have h : (L3016Cq i).toQ ≤ (L3016Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3016Hwlo : ∀ i, ((L3016Cq i).toQ : ℝ) - ((L3016Lo i).toQ : ℝ) ≤ ((L3016Wq i).toQ : ℝ) := by
  intro i
  have h : (L3016Cq i).toQ - (L3016Lo i).toQ ≤ (L3016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3016Hwhi : ∀ i, ((L3016Hi i).toQ : ℝ) - ((L3016Cq i).toQ : ℝ) ≤ ((L3016Wq i).toQ : ℝ) := by
  intro i
  have h : (L3016Hi i).toQ - (L3016Cq i).toQ ≤ (L3016Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3016Ctx : NLCtx L3016Cert :=
  mkCtx L3016Cert L3016Hlo L3016Hhi L3016Hwlo L3016Hwhi

/-- **The packed terminal accepts `L3016`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3016Term : pCheckTerm L3016W L3016Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3016TermPos : ∀ x ∈ L3016Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3016Ctx) L3016W_le L3016W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3016Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3016Shape pshapes_len)
    L3016Shape hpos hfoldPS L3016Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3016Bank {x : Fin 6 → ℝ} (hx : x ∈ L3016Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3016TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3017 -/

def L3017Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3017Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3017Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3017Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3017Cert : NLICert6 := mkRad2Cert L3017Lo L3017Hi L3017Cq L3017Wq

def L3017W : Fin 6 → PInt := rad2W L3017Cert

theorem L3017W_le : ∀ i, (L3017Cert.wq i).toQ ≤ (L3017W i).toQ := rad2W_le _

theorem L3017W_nonneg : ∀ i, 0 ≤ (L3017Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3017Wq i).toQ := by fin_cases i <;> norm_num [L3017Wq, QR.toQ]
  exact h

theorem L3017Shape : L3017Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3017Hlo : ∀ i, ((L3017Lo i).toQ : ℝ) ≤ ((L3017Cq i).toQ : ℝ) := by
  intro i
  have h : (L3017Lo i).toQ ≤ (L3017Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3017Hhi : ∀ i, ((L3017Cq i).toQ : ℝ) ≤ ((L3017Hi i).toQ : ℝ) := by
  intro i
  have h : (L3017Cq i).toQ ≤ (L3017Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3017Hwlo : ∀ i, ((L3017Cq i).toQ : ℝ) - ((L3017Lo i).toQ : ℝ) ≤ ((L3017Wq i).toQ : ℝ) := by
  intro i
  have h : (L3017Cq i).toQ - (L3017Lo i).toQ ≤ (L3017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3017Hwhi : ∀ i, ((L3017Hi i).toQ : ℝ) - ((L3017Cq i).toQ : ℝ) ≤ ((L3017Wq i).toQ : ℝ) := by
  intro i
  have h : (L3017Hi i).toQ - (L3017Cq i).toQ ≤ (L3017Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3017Ctx : NLCtx L3017Cert :=
  mkCtx L3017Cert L3017Hlo L3017Hhi L3017Hwlo L3017Hwhi

/-- **The packed terminal accepts `L3017`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3017Term : pCheckTerm L3017W L3017Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3017TermPos : ∀ x ∈ L3017Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3017Ctx) L3017W_le L3017W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3017Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3017Shape pshapes_len)
    L3017Shape hpos hfoldPS L3017Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3017Bank {x : Fin 6 → ℝ} (hx : x ∈ L3017Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3017TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3018 -/

def L3018Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3018Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3018Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3018Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3018Cert : NLICert6 := mkRad2Cert L3018Lo L3018Hi L3018Cq L3018Wq

def L3018W : Fin 6 → PInt := rad2W L3018Cert

theorem L3018W_le : ∀ i, (L3018Cert.wq i).toQ ≤ (L3018W i).toQ := rad2W_le _

theorem L3018W_nonneg : ∀ i, 0 ≤ (L3018Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3018Wq i).toQ := by fin_cases i <;> norm_num [L3018Wq, QR.toQ]
  exact h

theorem L3018Shape : L3018Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3018Hlo : ∀ i, ((L3018Lo i).toQ : ℝ) ≤ ((L3018Cq i).toQ : ℝ) := by
  intro i
  have h : (L3018Lo i).toQ ≤ (L3018Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3018Hhi : ∀ i, ((L3018Cq i).toQ : ℝ) ≤ ((L3018Hi i).toQ : ℝ) := by
  intro i
  have h : (L3018Cq i).toQ ≤ (L3018Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3018Hwlo : ∀ i, ((L3018Cq i).toQ : ℝ) - ((L3018Lo i).toQ : ℝ) ≤ ((L3018Wq i).toQ : ℝ) := by
  intro i
  have h : (L3018Cq i).toQ - (L3018Lo i).toQ ≤ (L3018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3018Hwhi : ∀ i, ((L3018Hi i).toQ : ℝ) - ((L3018Cq i).toQ : ℝ) ≤ ((L3018Wq i).toQ : ℝ) := by
  intro i
  have h : (L3018Hi i).toQ - (L3018Cq i).toQ ≤ (L3018Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3018Ctx : NLCtx L3018Cert :=
  mkCtx L3018Cert L3018Hlo L3018Hhi L3018Hwlo L3018Hwhi

/-- **The packed terminal accepts `L3018`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3018Term : pCheckTerm L3018W L3018Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3018TermPos : ∀ x ∈ L3018Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3018Ctx) L3018W_le L3018W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3018Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3018Shape pshapes_len)
    L3018Shape hpos hfoldPS L3018Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3018Bank {x : Fin 6 → ℝ} (hx : x ∈ L3018Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3018TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3019 -/

def L3019Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L3019Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3019Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L3019Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3019Cert : NLICert6 := mkRad2Cert L3019Lo L3019Hi L3019Cq L3019Wq

def L3019W : Fin 6 → PInt := rad2W L3019Cert

theorem L3019W_le : ∀ i, (L3019Cert.wq i).toQ ≤ (L3019W i).toQ := rad2W_le _

theorem L3019W_nonneg : ∀ i, 0 ≤ (L3019Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3019Wq i).toQ := by fin_cases i <;> norm_num [L3019Wq, QR.toQ]
  exact h

theorem L3019Shape : L3019Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3019Hlo : ∀ i, ((L3019Lo i).toQ : ℝ) ≤ ((L3019Cq i).toQ : ℝ) := by
  intro i
  have h : (L3019Lo i).toQ ≤ (L3019Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3019Hhi : ∀ i, ((L3019Cq i).toQ : ℝ) ≤ ((L3019Hi i).toQ : ℝ) := by
  intro i
  have h : (L3019Cq i).toQ ≤ (L3019Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3019Hwlo : ∀ i, ((L3019Cq i).toQ : ℝ) - ((L3019Lo i).toQ : ℝ) ≤ ((L3019Wq i).toQ : ℝ) := by
  intro i
  have h : (L3019Cq i).toQ - (L3019Lo i).toQ ≤ (L3019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3019Hwhi : ∀ i, ((L3019Hi i).toQ : ℝ) - ((L3019Cq i).toQ : ℝ) ≤ ((L3019Wq i).toQ : ℝ) := by
  intro i
  have h : (L3019Hi i).toQ - (L3019Cq i).toQ ≤ (L3019Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3019Ctx : NLCtx L3019Cert :=
  mkCtx L3019Cert L3019Hlo L3019Hhi L3019Hwlo L3019Hwhi

/-- **The packed terminal accepts `L3019`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3019Term : pCheckTerm L3019W L3019Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3019TermPos : ∀ x ∈ L3019Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3019Ctx) L3019W_le L3019W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3019Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3019Shape pshapes_len)
    L3019Shape hpos hfoldPS L3019Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3019Bank {x : Fin 6 → ℝ} (hx : x ∈ L3019Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3019TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3020 -/

def L3020Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3020Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(52897 : Int), 24999⟩]
def L3020Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L3020Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3020Cert : NLICert6 := mkRad2Cert L3020Lo L3020Hi L3020Cq L3020Wq

def L3020W : Fin 6 → PInt := rad2W L3020Cert

theorem L3020W_le : ∀ i, (L3020Cert.wq i).toQ ≤ (L3020W i).toQ := rad2W_le _

theorem L3020W_nonneg : ∀ i, 0 ≤ (L3020Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3020Wq i).toQ := by fin_cases i <;> norm_num [L3020Wq, QR.toQ]
  exact h

theorem L3020Shape : L3020Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3020Hlo : ∀ i, ((L3020Lo i).toQ : ℝ) ≤ ((L3020Cq i).toQ : ℝ) := by
  intro i
  have h : (L3020Lo i).toQ ≤ (L3020Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3020Hhi : ∀ i, ((L3020Cq i).toQ : ℝ) ≤ ((L3020Hi i).toQ : ℝ) := by
  intro i
  have h : (L3020Cq i).toQ ≤ (L3020Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3020Hwlo : ∀ i, ((L3020Cq i).toQ : ℝ) - ((L3020Lo i).toQ : ℝ) ≤ ((L3020Wq i).toQ : ℝ) := by
  intro i
  have h : (L3020Cq i).toQ - (L3020Lo i).toQ ≤ (L3020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3020Hwhi : ∀ i, ((L3020Hi i).toQ : ℝ) - ((L3020Cq i).toQ : ℝ) ≤ ((L3020Wq i).toQ : ℝ) := by
  intro i
  have h : (L3020Hi i).toQ - (L3020Cq i).toQ ≤ (L3020Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3020Ctx : NLCtx L3020Cert :=
  mkCtx L3020Cert L3020Hlo L3020Hhi L3020Hwlo L3020Hwhi

/-- **The packed terminal accepts `L3020`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3020Term : pCheckTerm L3020W L3020Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3020TermPos : ∀ x ∈ L3020Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3020Ctx) L3020W_le L3020W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3020Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3020Shape pshapes_len)
    L3020Shape hpos hfoldPS L3020Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3020Bank {x : Fin 6 → ℝ} (hx : x ∈ L3020Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3020TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3021 -/

def L3021Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3021Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3021Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3021Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3021Cert : NLICert6 := mkRad2Cert L3021Lo L3021Hi L3021Cq L3021Wq

def L3021W : Fin 6 → PInt := rad2W L3021Cert

theorem L3021W_le : ∀ i, (L3021Cert.wq i).toQ ≤ (L3021W i).toQ := rad2W_le _

theorem L3021W_nonneg : ∀ i, 0 ≤ (L3021Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3021Wq i).toQ := by fin_cases i <;> norm_num [L3021Wq, QR.toQ]
  exact h

theorem L3021Shape : L3021Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3021Hlo : ∀ i, ((L3021Lo i).toQ : ℝ) ≤ ((L3021Cq i).toQ : ℝ) := by
  intro i
  have h : (L3021Lo i).toQ ≤ (L3021Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3021Hhi : ∀ i, ((L3021Cq i).toQ : ℝ) ≤ ((L3021Hi i).toQ : ℝ) := by
  intro i
  have h : (L3021Cq i).toQ ≤ (L3021Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3021Hwlo : ∀ i, ((L3021Cq i).toQ : ℝ) - ((L3021Lo i).toQ : ℝ) ≤ ((L3021Wq i).toQ : ℝ) := by
  intro i
  have h : (L3021Cq i).toQ - (L3021Lo i).toQ ≤ (L3021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3021Hwhi : ∀ i, ((L3021Hi i).toQ : ℝ) - ((L3021Cq i).toQ : ℝ) ≤ ((L3021Wq i).toQ : ℝ) := by
  intro i
  have h : (L3021Hi i).toQ - (L3021Cq i).toQ ≤ (L3021Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3021Ctx : NLCtx L3021Cert :=
  mkCtx L3021Cert L3021Hlo L3021Hhi L3021Hwlo L3021Hwhi

/-- **The packed terminal accepts `L3021`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3021Term : pCheckTerm L3021W L3021Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3021TermPos : ∀ x ∈ L3021Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3021Ctx) L3021W_le L3021W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3021Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3021Shape pshapes_len)
    L3021Shape hpos hfoldPS L3021Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3021Bank {x : Fin 6 → ℝ} (hx : x ∈ L3021Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3021TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3022 -/

def L3022Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L3022Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L3022Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L3022Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3022Cert : NLICert6 := mkRad2Cert L3022Lo L3022Hi L3022Cq L3022Wq

def L3022W : Fin 6 → PInt := rad2W L3022Cert

theorem L3022W_le : ∀ i, (L3022Cert.wq i).toQ ≤ (L3022W i).toQ := rad2W_le _

theorem L3022W_nonneg : ∀ i, 0 ≤ (L3022Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3022Wq i).toQ := by fin_cases i <;> norm_num [L3022Wq, QR.toQ]
  exact h

theorem L3022Shape : L3022Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3022Hlo : ∀ i, ((L3022Lo i).toQ : ℝ) ≤ ((L3022Cq i).toQ : ℝ) := by
  intro i
  have h : (L3022Lo i).toQ ≤ (L3022Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3022Hhi : ∀ i, ((L3022Cq i).toQ : ℝ) ≤ ((L3022Hi i).toQ : ℝ) := by
  intro i
  have h : (L3022Cq i).toQ ≤ (L3022Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3022Hwlo : ∀ i, ((L3022Cq i).toQ : ℝ) - ((L3022Lo i).toQ : ℝ) ≤ ((L3022Wq i).toQ : ℝ) := by
  intro i
  have h : (L3022Cq i).toQ - (L3022Lo i).toQ ≤ (L3022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3022Hwhi : ∀ i, ((L3022Hi i).toQ : ℝ) - ((L3022Cq i).toQ : ℝ) ≤ ((L3022Wq i).toQ : ℝ) := by
  intro i
  have h : (L3022Hi i).toQ - (L3022Cq i).toQ ≤ (L3022Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3022Ctx : NLCtx L3022Cert :=
  mkCtx L3022Cert L3022Hlo L3022Hhi L3022Hwlo L3022Hwhi

/-- **The packed terminal accepts `L3022`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3022Term : pCheckTerm L3022W L3022Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3022TermPos : ∀ x ∈ L3022Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3022Ctx) L3022W_le L3022W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3022Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3022Shape pshapes_len)
    L3022Shape hpos hfoldPS L3022Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3022Bank {x : Fin 6 → ℝ} (hx : x ∈ L3022Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3022TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3023 -/

def L3023Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L3023Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(102897 : Int), 49999⟩]
def L3023Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L3023Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3023Cert : NLICert6 := mkRad2Cert L3023Lo L3023Hi L3023Cq L3023Wq

def L3023W : Fin 6 → PInt := rad2W L3023Cert

theorem L3023W_le : ∀ i, (L3023Cert.wq i).toQ ≤ (L3023W i).toQ := rad2W_le _

theorem L3023W_nonneg : ∀ i, 0 ≤ (L3023Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3023Wq i).toQ := by fin_cases i <;> norm_num [L3023Wq, QR.toQ]
  exact h

theorem L3023Shape : L3023Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3023Hlo : ∀ i, ((L3023Lo i).toQ : ℝ) ≤ ((L3023Cq i).toQ : ℝ) := by
  intro i
  have h : (L3023Lo i).toQ ≤ (L3023Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3023Hhi : ∀ i, ((L3023Cq i).toQ : ℝ) ≤ ((L3023Hi i).toQ : ℝ) := by
  intro i
  have h : (L3023Cq i).toQ ≤ (L3023Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3023Hwlo : ∀ i, ((L3023Cq i).toQ : ℝ) - ((L3023Lo i).toQ : ℝ) ≤ ((L3023Wq i).toQ : ℝ) := by
  intro i
  have h : (L3023Cq i).toQ - (L3023Lo i).toQ ≤ (L3023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3023Hwhi : ∀ i, ((L3023Hi i).toQ : ℝ) - ((L3023Cq i).toQ : ℝ) ≤ ((L3023Wq i).toQ : ℝ) := by
  intro i
  have h : (L3023Hi i).toQ - (L3023Cq i).toQ ≤ (L3023Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3023Ctx : NLCtx L3023Cert :=
  mkCtx L3023Cert L3023Hlo L3023Hhi L3023Hwlo L3023Hwhi

/-- **The packed terminal accepts `L3023`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3023Term : pCheckTerm L3023W L3023Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3023TermPos : ∀ x ∈ L3023Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3023Ctx) L3023W_le L3023W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3023Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3023Shape pshapes_len)
    L3023Shape hpos hfoldPS L3023Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3023Bank {x : Fin 6 → ℝ} (hx : x ∈ L3023Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3023TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
