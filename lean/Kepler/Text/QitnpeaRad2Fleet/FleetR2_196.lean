/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_196 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3136 -/

def L3136Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L3136Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3136Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3136Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3136Cert : NLICert6 := mkRad2Cert L3136Lo L3136Hi L3136Cq L3136Wq

def L3136W : Fin 6 → PInt := rad2W L3136Cert

theorem L3136W_le : ∀ i, (L3136Cert.wq i).toQ ≤ (L3136W i).toQ := rad2W_le _

theorem L3136W_nonneg : ∀ i, 0 ≤ (L3136Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3136Wq i).toQ := by fin_cases i <;> norm_num [L3136Wq, QR.toQ]
  exact h

theorem L3136Shape : L3136Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3136Hlo : ∀ i, ((L3136Lo i).toQ : ℝ) ≤ ((L3136Cq i).toQ : ℝ) := by
  intro i
  have h : (L3136Lo i).toQ ≤ (L3136Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3136Hhi : ∀ i, ((L3136Cq i).toQ : ℝ) ≤ ((L3136Hi i).toQ : ℝ) := by
  intro i
  have h : (L3136Cq i).toQ ≤ (L3136Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3136Hwlo : ∀ i, ((L3136Cq i).toQ : ℝ) - ((L3136Lo i).toQ : ℝ) ≤ ((L3136Wq i).toQ : ℝ) := by
  intro i
  have h : (L3136Cq i).toQ - (L3136Lo i).toQ ≤ (L3136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3136Hwhi : ∀ i, ((L3136Hi i).toQ : ℝ) - ((L3136Cq i).toQ : ℝ) ≤ ((L3136Wq i).toQ : ℝ) := by
  intro i
  have h : (L3136Hi i).toQ - (L3136Cq i).toQ ≤ (L3136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3136Ctx : NLCtx L3136Cert :=
  mkCtx L3136Cert L3136Hlo L3136Hhi L3136Hwlo L3136Hwhi

/-- **The packed terminal accepts `L3136`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3136Term : pCheckTerm L3136W L3136Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3136TermPos : ∀ x ∈ L3136Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3136Ctx) L3136W_le L3136W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3136Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3136Shape pshapes_len)
    L3136Shape hpos hfoldPS L3136Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3136Bank {x : Fin 6 → ℝ} (hx : x ∈ L3136Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3136TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3137 -/

def L3137Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L3137Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3137Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3137Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3137Cert : NLICert6 := mkRad2Cert L3137Lo L3137Hi L3137Cq L3137Wq

def L3137W : Fin 6 → PInt := rad2W L3137Cert

theorem L3137W_le : ∀ i, (L3137Cert.wq i).toQ ≤ (L3137W i).toQ := rad2W_le _

theorem L3137W_nonneg : ∀ i, 0 ≤ (L3137Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3137Wq i).toQ := by fin_cases i <;> norm_num [L3137Wq, QR.toQ]
  exact h

theorem L3137Shape : L3137Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3137Hlo : ∀ i, ((L3137Lo i).toQ : ℝ) ≤ ((L3137Cq i).toQ : ℝ) := by
  intro i
  have h : (L3137Lo i).toQ ≤ (L3137Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3137Hhi : ∀ i, ((L3137Cq i).toQ : ℝ) ≤ ((L3137Hi i).toQ : ℝ) := by
  intro i
  have h : (L3137Cq i).toQ ≤ (L3137Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3137Hwlo : ∀ i, ((L3137Cq i).toQ : ℝ) - ((L3137Lo i).toQ : ℝ) ≤ ((L3137Wq i).toQ : ℝ) := by
  intro i
  have h : (L3137Cq i).toQ - (L3137Lo i).toQ ≤ (L3137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3137Hwhi : ∀ i, ((L3137Hi i).toQ : ℝ) - ((L3137Cq i).toQ : ℝ) ≤ ((L3137Wq i).toQ : ℝ) := by
  intro i
  have h : (L3137Hi i).toQ - (L3137Cq i).toQ ≤ (L3137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3137Ctx : NLCtx L3137Cert :=
  mkCtx L3137Cert L3137Hlo L3137Hhi L3137Hwlo L3137Hwhi

/-- **The packed terminal accepts `L3137`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3137Term : pCheckTerm L3137W L3137Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3137TermPos : ∀ x ∈ L3137Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3137Ctx) L3137W_le L3137W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3137Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3137Shape pshapes_len)
    L3137Shape hpos hfoldPS L3137Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3137Bank {x : Fin 6 → ℝ} (hx : x ∈ L3137Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3137TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3138 -/

def L3138Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3138Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3138Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3138Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3138Cert : NLICert6 := mkRad2Cert L3138Lo L3138Hi L3138Cq L3138Wq

def L3138W : Fin 6 → PInt := rad2W L3138Cert

theorem L3138W_le : ∀ i, (L3138Cert.wq i).toQ ≤ (L3138W i).toQ := rad2W_le _

theorem L3138W_nonneg : ∀ i, 0 ≤ (L3138Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3138Wq i).toQ := by fin_cases i <;> norm_num [L3138Wq, QR.toQ]
  exact h

theorem L3138Shape : L3138Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3138Hlo : ∀ i, ((L3138Lo i).toQ : ℝ) ≤ ((L3138Cq i).toQ : ℝ) := by
  intro i
  have h : (L3138Lo i).toQ ≤ (L3138Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3138Hhi : ∀ i, ((L3138Cq i).toQ : ℝ) ≤ ((L3138Hi i).toQ : ℝ) := by
  intro i
  have h : (L3138Cq i).toQ ≤ (L3138Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3138Hwlo : ∀ i, ((L3138Cq i).toQ : ℝ) - ((L3138Lo i).toQ : ℝ) ≤ ((L3138Wq i).toQ : ℝ) := by
  intro i
  have h : (L3138Cq i).toQ - (L3138Lo i).toQ ≤ (L3138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3138Hwhi : ∀ i, ((L3138Hi i).toQ : ℝ) - ((L3138Cq i).toQ : ℝ) ≤ ((L3138Wq i).toQ : ℝ) := by
  intro i
  have h : (L3138Hi i).toQ - (L3138Cq i).toQ ≤ (L3138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3138Ctx : NLCtx L3138Cert :=
  mkCtx L3138Cert L3138Hlo L3138Hhi L3138Hwlo L3138Hwhi

/-- **The packed terminal accepts `L3138`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3138Term : pCheckTerm L3138W L3138Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3138TermPos : ∀ x ∈ L3138Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3138Ctx) L3138W_le L3138W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3138Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3138Shape pshapes_len)
    L3138Shape hpos hfoldPS L3138Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3138Bank {x : Fin 6 → ℝ} (hx : x ∈ L3138Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3138TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3139 -/

def L3139Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(108691 : Int), 49999⟩]
def L3139Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3139Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L3139Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3139Cert : NLICert6 := mkRad2Cert L3139Lo L3139Hi L3139Cq L3139Wq

def L3139W : Fin 6 → PInt := rad2W L3139Cert

theorem L3139W_le : ∀ i, (L3139Cert.wq i).toQ ≤ (L3139W i).toQ := rad2W_le _

theorem L3139W_nonneg : ∀ i, 0 ≤ (L3139Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3139Wq i).toQ := by fin_cases i <;> norm_num [L3139Wq, QR.toQ]
  exact h

theorem L3139Shape : L3139Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3139Hlo : ∀ i, ((L3139Lo i).toQ : ℝ) ≤ ((L3139Cq i).toQ : ℝ) := by
  intro i
  have h : (L3139Lo i).toQ ≤ (L3139Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3139Hhi : ∀ i, ((L3139Cq i).toQ : ℝ) ≤ ((L3139Hi i).toQ : ℝ) := by
  intro i
  have h : (L3139Cq i).toQ ≤ (L3139Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3139Hwlo : ∀ i, ((L3139Cq i).toQ : ℝ) - ((L3139Lo i).toQ : ℝ) ≤ ((L3139Wq i).toQ : ℝ) := by
  intro i
  have h : (L3139Cq i).toQ - (L3139Lo i).toQ ≤ (L3139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3139Hwhi : ∀ i, ((L3139Hi i).toQ : ℝ) - ((L3139Cq i).toQ : ℝ) ≤ ((L3139Wq i).toQ : ℝ) := by
  intro i
  have h : (L3139Hi i).toQ - (L3139Cq i).toQ ≤ (L3139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3139Ctx : NLCtx L3139Cert :=
  mkCtx L3139Cert L3139Hlo L3139Hhi L3139Hwlo L3139Hwhi

/-- **The packed terminal accepts `L3139`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3139Term : pCheckTerm L3139W L3139Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3139TermPos : ∀ x ∈ L3139Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3139Ctx) L3139W_le L3139W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3139Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3139Shape pshapes_len)
    L3139Shape hpos hfoldPS L3139Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3139Bank {x : Fin 6 → ℝ} (hx : x ∈ L3139Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3139TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3140 -/

def L3140Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L3140Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L3140Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(220279 : Int), 99999⟩]
def L3140Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3140Cert : NLICert6 := mkRad2Cert L3140Lo L3140Hi L3140Cq L3140Wq

def L3140W : Fin 6 → PInt := rad2W L3140Cert

theorem L3140W_le : ∀ i, (L3140Cert.wq i).toQ ≤ (L3140W i).toQ := rad2W_le _

theorem L3140W_nonneg : ∀ i, 0 ≤ (L3140Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3140Wq i).toQ := by fin_cases i <;> norm_num [L3140Wq, QR.toQ]
  exact h

theorem L3140Shape : L3140Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3140Hlo : ∀ i, ((L3140Lo i).toQ : ℝ) ≤ ((L3140Cq i).toQ : ℝ) := by
  intro i
  have h : (L3140Lo i).toQ ≤ (L3140Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3140Hhi : ∀ i, ((L3140Cq i).toQ : ℝ) ≤ ((L3140Hi i).toQ : ℝ) := by
  intro i
  have h : (L3140Cq i).toQ ≤ (L3140Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3140Hwlo : ∀ i, ((L3140Cq i).toQ : ℝ) - ((L3140Lo i).toQ : ℝ) ≤ ((L3140Wq i).toQ : ℝ) := by
  intro i
  have h : (L3140Cq i).toQ - (L3140Lo i).toQ ≤ (L3140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3140Hwhi : ∀ i, ((L3140Hi i).toQ : ℝ) - ((L3140Cq i).toQ : ℝ) ≤ ((L3140Wq i).toQ : ℝ) := by
  intro i
  have h : (L3140Hi i).toQ - (L3140Cq i).toQ ≤ (L3140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3140Ctx : NLCtx L3140Cert :=
  mkCtx L3140Cert L3140Hlo L3140Hhi L3140Hwlo L3140Hwhi

/-- **The packed terminal accepts `L3140`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3140Term : pCheckTerm L3140W L3140Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3140TermPos : ∀ x ∈ L3140Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3140Ctx) L3140W_le L3140W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3140Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3140Shape pshapes_len)
    L3140Shape hpos hfoldPS L3140Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3140Bank {x : Fin 6 → ℝ} (hx : x ∈ L3140Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3140TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3141 -/

def L3141Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3141Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3141Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3141Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3141Cert : NLICert6 := mkRad2Cert L3141Lo L3141Hi L3141Cq L3141Wq

def L3141W : Fin 6 → PInt := rad2W L3141Cert

theorem L3141W_le : ∀ i, (L3141Cert.wq i).toQ ≤ (L3141W i).toQ := rad2W_le _

theorem L3141W_nonneg : ∀ i, 0 ≤ (L3141Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3141Wq i).toQ := by fin_cases i <;> norm_num [L3141Wq, QR.toQ]
  exact h

theorem L3141Shape : L3141Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3141Hlo : ∀ i, ((L3141Lo i).toQ : ℝ) ≤ ((L3141Cq i).toQ : ℝ) := by
  intro i
  have h : (L3141Lo i).toQ ≤ (L3141Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3141Hhi : ∀ i, ((L3141Cq i).toQ : ℝ) ≤ ((L3141Hi i).toQ : ℝ) := by
  intro i
  have h : (L3141Cq i).toQ ≤ (L3141Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3141Hwlo : ∀ i, ((L3141Cq i).toQ : ℝ) - ((L3141Lo i).toQ : ℝ) ≤ ((L3141Wq i).toQ : ℝ) := by
  intro i
  have h : (L3141Cq i).toQ - (L3141Lo i).toQ ≤ (L3141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3141Hwhi : ∀ i, ((L3141Hi i).toQ : ℝ) - ((L3141Cq i).toQ : ℝ) ≤ ((L3141Wq i).toQ : ℝ) := by
  intro i
  have h : (L3141Hi i).toQ - (L3141Cq i).toQ ≤ (L3141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3141Ctx : NLCtx L3141Cert :=
  mkCtx L3141Cert L3141Hlo L3141Hhi L3141Hwlo L3141Hwhi

/-- **The packed terminal accepts `L3141`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3141Term : pCheckTerm L3141W L3141Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3141TermPos : ∀ x ∈ L3141Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3141Ctx) L3141W_le L3141W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3141Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3141Shape pshapes_len)
    L3141Shape hpos hfoldPS L3141Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3141Bank {x : Fin 6 → ℝ} (hx : x ∈ L3141Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3141TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3142 -/

def L3142Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3142Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3142Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L3142Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3142Cert : NLICert6 := mkRad2Cert L3142Lo L3142Hi L3142Cq L3142Wq

def L3142W : Fin 6 → PInt := rad2W L3142Cert

theorem L3142W_le : ∀ i, (L3142Cert.wq i).toQ ≤ (L3142W i).toQ := rad2W_le _

theorem L3142W_nonneg : ∀ i, 0 ≤ (L3142Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3142Wq i).toQ := by fin_cases i <;> norm_num [L3142Wq, QR.toQ]
  exact h

theorem L3142Shape : L3142Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3142Hlo : ∀ i, ((L3142Lo i).toQ : ℝ) ≤ ((L3142Cq i).toQ : ℝ) := by
  intro i
  have h : (L3142Lo i).toQ ≤ (L3142Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3142Hhi : ∀ i, ((L3142Cq i).toQ : ℝ) ≤ ((L3142Hi i).toQ : ℝ) := by
  intro i
  have h : (L3142Cq i).toQ ≤ (L3142Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3142Hwlo : ∀ i, ((L3142Cq i).toQ : ℝ) - ((L3142Lo i).toQ : ℝ) ≤ ((L3142Wq i).toQ : ℝ) := by
  intro i
  have h : (L3142Cq i).toQ - (L3142Lo i).toQ ≤ (L3142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3142Hwhi : ∀ i, ((L3142Hi i).toQ : ℝ) - ((L3142Cq i).toQ : ℝ) ≤ ((L3142Wq i).toQ : ℝ) := by
  intro i
  have h : (L3142Hi i).toQ - (L3142Cq i).toQ ≤ (L3142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3142Ctx : NLCtx L3142Cert :=
  mkCtx L3142Cert L3142Hlo L3142Hhi L3142Hwlo L3142Hwhi

/-- **The packed terminal accepts `L3142`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3142Term : pCheckTerm L3142W L3142Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3142TermPos : ∀ x ∈ L3142Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3142Ctx) L3142W_le L3142W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3142Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3142Shape pshapes_len)
    L3142Shape hpos hfoldPS L3142Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3142Bank {x : Fin 6 → ℝ} (hx : x ∈ L3142Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3142TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3143 -/

def L3143Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3143Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3143Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3143Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3143Cert : NLICert6 := mkRad2Cert L3143Lo L3143Hi L3143Cq L3143Wq

def L3143W : Fin 6 → PInt := rad2W L3143Cert

theorem L3143W_le : ∀ i, (L3143Cert.wq i).toQ ≤ (L3143W i).toQ := rad2W_le _

theorem L3143W_nonneg : ∀ i, 0 ≤ (L3143Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3143Wq i).toQ := by fin_cases i <;> norm_num [L3143Wq, QR.toQ]
  exact h

theorem L3143Shape : L3143Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3143Hlo : ∀ i, ((L3143Lo i).toQ : ℝ) ≤ ((L3143Cq i).toQ : ℝ) := by
  intro i
  have h : (L3143Lo i).toQ ≤ (L3143Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3143Hhi : ∀ i, ((L3143Cq i).toQ : ℝ) ≤ ((L3143Hi i).toQ : ℝ) := by
  intro i
  have h : (L3143Cq i).toQ ≤ (L3143Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3143Hwlo : ∀ i, ((L3143Cq i).toQ : ℝ) - ((L3143Lo i).toQ : ℝ) ≤ ((L3143Wq i).toQ : ℝ) := by
  intro i
  have h : (L3143Cq i).toQ - (L3143Lo i).toQ ≤ (L3143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3143Hwhi : ∀ i, ((L3143Hi i).toQ : ℝ) - ((L3143Cq i).toQ : ℝ) ≤ ((L3143Wq i).toQ : ℝ) := by
  intro i
  have h : (L3143Hi i).toQ - (L3143Cq i).toQ ≤ (L3143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3143Ctx : NLCtx L3143Cert :=
  mkCtx L3143Cert L3143Hlo L3143Hhi L3143Hwlo L3143Hwhi

/-- **The packed terminal accepts `L3143`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3143Term : pCheckTerm L3143W L3143Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3143TermPos : ∀ x ∈ L3143Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3143Ctx) L3143W_le L3143W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3143Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3143Shape pshapes_len)
    L3143Shape hpos hfoldPS L3143Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3143Bank {x : Fin 6 → ℝ} (hx : x ∈ L3143Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3143TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3144 -/

def L3144Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3144Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(120279 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L3144Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(237661 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L3144Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3144Cert : NLICert6 := mkRad2Cert L3144Lo L3144Hi L3144Cq L3144Wq

def L3144W : Fin 6 → PInt := rad2W L3144Cert

theorem L3144W_le : ∀ i, (L3144Cert.wq i).toQ ≤ (L3144W i).toQ := rad2W_le _

theorem L3144W_nonneg : ∀ i, 0 ≤ (L3144Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3144Wq i).toQ := by fin_cases i <;> norm_num [L3144Wq, QR.toQ]
  exact h

theorem L3144Shape : L3144Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3144Hlo : ∀ i, ((L3144Lo i).toQ : ℝ) ≤ ((L3144Cq i).toQ : ℝ) := by
  intro i
  have h : (L3144Lo i).toQ ≤ (L3144Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3144Hhi : ∀ i, ((L3144Cq i).toQ : ℝ) ≤ ((L3144Hi i).toQ : ℝ) := by
  intro i
  have h : (L3144Cq i).toQ ≤ (L3144Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3144Hwlo : ∀ i, ((L3144Cq i).toQ : ℝ) - ((L3144Lo i).toQ : ℝ) ≤ ((L3144Wq i).toQ : ℝ) := by
  intro i
  have h : (L3144Cq i).toQ - (L3144Lo i).toQ ≤ (L3144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3144Hwhi : ∀ i, ((L3144Hi i).toQ : ℝ) - ((L3144Cq i).toQ : ℝ) ≤ ((L3144Wq i).toQ : ℝ) := by
  intro i
  have h : (L3144Hi i).toQ - (L3144Cq i).toQ ≤ (L3144Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3144Ctx : NLCtx L3144Cert :=
  mkCtx L3144Cert L3144Hlo L3144Hhi L3144Hwlo L3144Hwhi

/-- **The packed terminal accepts `L3144`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3144Term : pCheckTerm L3144W L3144Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3144TermPos : ∀ x ∈ L3144Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3144Ctx) L3144W_le L3144W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3144Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3144Shape pshapes_len)
    L3144Shape hpos hfoldPS L3144Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3144Bank {x : Fin 6 → ℝ} (hx : x ∈ L3144Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3144TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3145 -/

def L3145Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(120279 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L3145Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3145Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(48691 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L3145Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3145Cert : NLICert6 := mkRad2Cert L3145Lo L3145Hi L3145Cq L3145Wq

def L3145W : Fin 6 → PInt := rad2W L3145Cert

theorem L3145W_le : ∀ i, (L3145Cert.wq i).toQ ≤ (L3145W i).toQ := rad2W_le _

theorem L3145W_nonneg : ∀ i, 0 ≤ (L3145Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3145Wq i).toQ := by fin_cases i <;> norm_num [L3145Wq, QR.toQ]
  exact h

theorem L3145Shape : L3145Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3145Hlo : ∀ i, ((L3145Lo i).toQ : ℝ) ≤ ((L3145Cq i).toQ : ℝ) := by
  intro i
  have h : (L3145Lo i).toQ ≤ (L3145Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3145Hhi : ∀ i, ((L3145Cq i).toQ : ℝ) ≤ ((L3145Hi i).toQ : ℝ) := by
  intro i
  have h : (L3145Cq i).toQ ≤ (L3145Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3145Hwlo : ∀ i, ((L3145Cq i).toQ : ℝ) - ((L3145Lo i).toQ : ℝ) ≤ ((L3145Wq i).toQ : ℝ) := by
  intro i
  have h : (L3145Cq i).toQ - (L3145Lo i).toQ ≤ (L3145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3145Hwhi : ∀ i, ((L3145Hi i).toQ : ℝ) - ((L3145Cq i).toQ : ℝ) ≤ ((L3145Wq i).toQ : ℝ) := by
  intro i
  have h : (L3145Hi i).toQ - (L3145Cq i).toQ ≤ (L3145Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3145Ctx : NLCtx L3145Cert :=
  mkCtx L3145Cert L3145Hlo L3145Hhi L3145Hwlo L3145Hwhi

/-- **The packed terminal accepts `L3145`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3145Term : pCheckTerm L3145W L3145Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3145TermPos : ∀ x ∈ L3145Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3145Ctx) L3145W_le L3145W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3145Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3145Shape pshapes_len)
    L3145Shape hpos hfoldPS L3145Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3145Bank {x : Fin 6 → ℝ} (hx : x ∈ L3145Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3145TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3146 -/

def L3146Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3146Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3146Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3146Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3146Cert : NLICert6 := mkRad2Cert L3146Lo L3146Hi L3146Cq L3146Wq

def L3146W : Fin 6 → PInt := rad2W L3146Cert

theorem L3146W_le : ∀ i, (L3146Cert.wq i).toQ ≤ (L3146W i).toQ := rad2W_le _

theorem L3146W_nonneg : ∀ i, 0 ≤ (L3146Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3146Wq i).toQ := by fin_cases i <;> norm_num [L3146Wq, QR.toQ]
  exact h

theorem L3146Shape : L3146Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3146Hlo : ∀ i, ((L3146Lo i).toQ : ℝ) ≤ ((L3146Cq i).toQ : ℝ) := by
  intro i
  have h : (L3146Lo i).toQ ≤ (L3146Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3146Hhi : ∀ i, ((L3146Cq i).toQ : ℝ) ≤ ((L3146Hi i).toQ : ℝ) := by
  intro i
  have h : (L3146Cq i).toQ ≤ (L3146Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3146Hwlo : ∀ i, ((L3146Cq i).toQ : ℝ) - ((L3146Lo i).toQ : ℝ) ≤ ((L3146Wq i).toQ : ℝ) := by
  intro i
  have h : (L3146Cq i).toQ - (L3146Lo i).toQ ≤ (L3146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3146Hwhi : ∀ i, ((L3146Hi i).toQ : ℝ) - ((L3146Cq i).toQ : ℝ) ≤ ((L3146Wq i).toQ : ℝ) := by
  intro i
  have h : (L3146Hi i).toQ - (L3146Cq i).toQ ≤ (L3146Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3146Ctx : NLCtx L3146Cert :=
  mkCtx L3146Cert L3146Hlo L3146Hhi L3146Hwlo L3146Hwhi

/-- **The packed terminal accepts `L3146`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3146Term : pCheckTerm L3146W L3146Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3146TermPos : ∀ x ∈ L3146Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3146Ctx) L3146W_le L3146W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3146Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3146Shape pshapes_len)
    L3146Shape hpos hfoldPS L3146Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3146Bank {x : Fin 6 → ℝ} (hx : x ∈ L3146Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3146TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3147 -/

def L3147Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3147Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3147Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3147Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3147Cert : NLICert6 := mkRad2Cert L3147Lo L3147Hi L3147Cq L3147Wq

def L3147W : Fin 6 → PInt := rad2W L3147Cert

theorem L3147W_le : ∀ i, (L3147Cert.wq i).toQ ≤ (L3147W i).toQ := rad2W_le _

theorem L3147W_nonneg : ∀ i, 0 ≤ (L3147Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3147Wq i).toQ := by fin_cases i <;> norm_num [L3147Wq, QR.toQ]
  exact h

theorem L3147Shape : L3147Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3147Hlo : ∀ i, ((L3147Lo i).toQ : ℝ) ≤ ((L3147Cq i).toQ : ℝ) := by
  intro i
  have h : (L3147Lo i).toQ ≤ (L3147Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3147Hhi : ∀ i, ((L3147Cq i).toQ : ℝ) ≤ ((L3147Hi i).toQ : ℝ) := by
  intro i
  have h : (L3147Cq i).toQ ≤ (L3147Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3147Hwlo : ∀ i, ((L3147Cq i).toQ : ℝ) - ((L3147Lo i).toQ : ℝ) ≤ ((L3147Wq i).toQ : ℝ) := by
  intro i
  have h : (L3147Cq i).toQ - (L3147Lo i).toQ ≤ (L3147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3147Hwhi : ∀ i, ((L3147Hi i).toQ : ℝ) - ((L3147Cq i).toQ : ℝ) ≤ ((L3147Wq i).toQ : ℝ) := by
  intro i
  have h : (L3147Hi i).toQ - (L3147Cq i).toQ ≤ (L3147Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3147Ctx : NLCtx L3147Cert :=
  mkCtx L3147Cert L3147Hlo L3147Hhi L3147Hwlo L3147Hwhi

/-- **The packed terminal accepts `L3147`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3147Term : pCheckTerm L3147W L3147Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3147TermPos : ∀ x ∈ L3147Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3147Ctx) L3147W_le L3147W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3147Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3147Shape pshapes_len)
    L3147Shape hpos hfoldPS L3147Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3147Bank {x : Fin 6 → ℝ} (hx : x ∈ L3147Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3147TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3148 -/

def L3148Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3148Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3148Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3148Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3148Cert : NLICert6 := mkRad2Cert L3148Lo L3148Hi L3148Cq L3148Wq

def L3148W : Fin 6 → PInt := rad2W L3148Cert

theorem L3148W_le : ∀ i, (L3148Cert.wq i).toQ ≤ (L3148W i).toQ := rad2W_le _

theorem L3148W_nonneg : ∀ i, 0 ≤ (L3148Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3148Wq i).toQ := by fin_cases i <;> norm_num [L3148Wq, QR.toQ]
  exact h

theorem L3148Shape : L3148Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3148Hlo : ∀ i, ((L3148Lo i).toQ : ℝ) ≤ ((L3148Cq i).toQ : ℝ) := by
  intro i
  have h : (L3148Lo i).toQ ≤ (L3148Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3148Hhi : ∀ i, ((L3148Cq i).toQ : ℝ) ≤ ((L3148Hi i).toQ : ℝ) := by
  intro i
  have h : (L3148Cq i).toQ ≤ (L3148Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3148Hwlo : ∀ i, ((L3148Cq i).toQ : ℝ) - ((L3148Lo i).toQ : ℝ) ≤ ((L3148Wq i).toQ : ℝ) := by
  intro i
  have h : (L3148Cq i).toQ - (L3148Lo i).toQ ≤ (L3148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3148Hwhi : ∀ i, ((L3148Hi i).toQ : ℝ) - ((L3148Cq i).toQ : ℝ) ≤ ((L3148Wq i).toQ : ℝ) := by
  intro i
  have h : (L3148Hi i).toQ - (L3148Cq i).toQ ≤ (L3148Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3148Ctx : NLCtx L3148Cert :=
  mkCtx L3148Cert L3148Hlo L3148Hhi L3148Hwlo L3148Hwhi

/-- **The packed terminal accepts `L3148`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3148Term : pCheckTerm L3148W L3148Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3148TermPos : ∀ x ∈ L3148Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3148Ctx) L3148W_le L3148W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3148Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3148Shape pshapes_len)
    L3148Shape hpos hfoldPS L3148Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3148Bank {x : Fin 6 → ℝ} (hx : x ∈ L3148Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3148TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3149 -/

def L3149Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3149Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3149Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3149Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3149Cert : NLICert6 := mkRad2Cert L3149Lo L3149Hi L3149Cq L3149Wq

def L3149W : Fin 6 → PInt := rad2W L3149Cert

theorem L3149W_le : ∀ i, (L3149Cert.wq i).toQ ≤ (L3149W i).toQ := rad2W_le _

theorem L3149W_nonneg : ∀ i, 0 ≤ (L3149Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3149Wq i).toQ := by fin_cases i <;> norm_num [L3149Wq, QR.toQ]
  exact h

theorem L3149Shape : L3149Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3149Hlo : ∀ i, ((L3149Lo i).toQ : ℝ) ≤ ((L3149Cq i).toQ : ℝ) := by
  intro i
  have h : (L3149Lo i).toQ ≤ (L3149Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3149Hhi : ∀ i, ((L3149Cq i).toQ : ℝ) ≤ ((L3149Hi i).toQ : ℝ) := by
  intro i
  have h : (L3149Cq i).toQ ≤ (L3149Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3149Hwlo : ∀ i, ((L3149Cq i).toQ : ℝ) - ((L3149Lo i).toQ : ℝ) ≤ ((L3149Wq i).toQ : ℝ) := by
  intro i
  have h : (L3149Cq i).toQ - (L3149Lo i).toQ ≤ (L3149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3149Hwhi : ∀ i, ((L3149Hi i).toQ : ℝ) - ((L3149Cq i).toQ : ℝ) ≤ ((L3149Wq i).toQ : ℝ) := by
  intro i
  have h : (L3149Hi i).toQ - (L3149Cq i).toQ ≤ (L3149Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3149Ctx : NLCtx L3149Cert :=
  mkCtx L3149Cert L3149Hlo L3149Hhi L3149Hwlo L3149Hwhi

/-- **The packed terminal accepts `L3149`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3149Term : pCheckTerm L3149W L3149Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3149TermPos : ∀ x ∈ L3149Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3149Ctx) L3149W_le L3149W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3149Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3149Shape pshapes_len)
    L3149Shape hpos hfoldPS L3149Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3149Bank {x : Fin 6 → ℝ} (hx : x ∈ L3149Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3149TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3150 -/

def L3150Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L3150Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(27897 : Int), 12499⟩]
def L3150Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L3150Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3150Cert : NLICert6 := mkRad2Cert L3150Lo L3150Hi L3150Cq L3150Wq

def L3150W : Fin 6 → PInt := rad2W L3150Cert

theorem L3150W_le : ∀ i, (L3150Cert.wq i).toQ ≤ (L3150W i).toQ := rad2W_le _

theorem L3150W_nonneg : ∀ i, 0 ≤ (L3150Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3150Wq i).toQ := by fin_cases i <;> norm_num [L3150Wq, QR.toQ]
  exact h

theorem L3150Shape : L3150Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3150Hlo : ∀ i, ((L3150Lo i).toQ : ℝ) ≤ ((L3150Cq i).toQ : ℝ) := by
  intro i
  have h : (L3150Lo i).toQ ≤ (L3150Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3150Hhi : ∀ i, ((L3150Cq i).toQ : ℝ) ≤ ((L3150Hi i).toQ : ℝ) := by
  intro i
  have h : (L3150Cq i).toQ ≤ (L3150Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3150Hwlo : ∀ i, ((L3150Cq i).toQ : ℝ) - ((L3150Lo i).toQ : ℝ) ≤ ((L3150Wq i).toQ : ℝ) := by
  intro i
  have h : (L3150Cq i).toQ - (L3150Lo i).toQ ≤ (L3150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3150Hwhi : ∀ i, ((L3150Hi i).toQ : ℝ) - ((L3150Cq i).toQ : ℝ) ≤ ((L3150Wq i).toQ : ℝ) := by
  intro i
  have h : (L3150Hi i).toQ - (L3150Cq i).toQ ≤ (L3150Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3150Ctx : NLCtx L3150Cert :=
  mkCtx L3150Cert L3150Hlo L3150Hhi L3150Hwlo L3150Hwhi

/-- **The packed terminal accepts `L3150`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3150Term : pCheckTerm L3150W L3150Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3150TermPos : ∀ x ∈ L3150Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3150Ctx) L3150W_le L3150W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3150Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3150Shape pshapes_len)
    L3150Shape hpos hfoldPS L3150Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3150Bank {x : Fin 6 → ℝ} (hx : x ∈ L3150Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3150TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3151 -/

def L3151Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L3151Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(15397 : Int), 6249⟩, ⟨(108691 : Int), 49999⟩]
def L3151Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(120279 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L3151Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3151Cert : NLICert6 := mkRad2Cert L3151Lo L3151Hi L3151Cq L3151Wq

def L3151W : Fin 6 → PInt := rad2W L3151Cert

theorem L3151W_le : ∀ i, (L3151Cert.wq i).toQ ≤ (L3151W i).toQ := rad2W_le _

theorem L3151W_nonneg : ∀ i, 0 ≤ (L3151Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3151Wq i).toQ := by fin_cases i <;> norm_num [L3151Wq, QR.toQ]
  exact h

theorem L3151Shape : L3151Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3151Hlo : ∀ i, ((L3151Lo i).toQ : ℝ) ≤ ((L3151Cq i).toQ : ℝ) := by
  intro i
  have h : (L3151Lo i).toQ ≤ (L3151Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3151Hhi : ∀ i, ((L3151Cq i).toQ : ℝ) ≤ ((L3151Hi i).toQ : ℝ) := by
  intro i
  have h : (L3151Cq i).toQ ≤ (L3151Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3151Hwlo : ∀ i, ((L3151Cq i).toQ : ℝ) - ((L3151Lo i).toQ : ℝ) ≤ ((L3151Wq i).toQ : ℝ) := by
  intro i
  have h : (L3151Cq i).toQ - (L3151Lo i).toQ ≤ (L3151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3151Hwhi : ∀ i, ((L3151Hi i).toQ : ℝ) - ((L3151Cq i).toQ : ℝ) ≤ ((L3151Wq i).toQ : ℝ) := by
  intro i
  have h : (L3151Hi i).toQ - (L3151Cq i).toQ ≤ (L3151Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3151Ctx : NLCtx L3151Cert :=
  mkCtx L3151Cert L3151Hlo L3151Hhi L3151Hwlo L3151Hwhi

/-- **The packed terminal accepts `L3151`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3151Term : pCheckTerm L3151W L3151Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3151TermPos : ∀ x ∈ L3151Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3151Ctx) L3151W_le L3151W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3151Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3151Shape pshapes_len)
    L3151Shape hpos hfoldPS L3151Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3151Bank {x : Fin 6 → ℝ} (hx : x ∈ L3151Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3151TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
