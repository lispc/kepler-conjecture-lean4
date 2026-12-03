/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_011 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0176 -/

def L0176Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0176Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0176Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0176Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0176Cert : NLICert6 := mkRad2Cert L0176Lo L0176Hi L0176Cq L0176Wq

def L0176W : Fin 6 → PInt := rad2W L0176Cert

theorem L0176W_le : ∀ i, (L0176Cert.wq i).toQ ≤ (L0176W i).toQ := rad2W_le _

theorem L0176W_nonneg : ∀ i, 0 ≤ (L0176Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0176Wq i).toQ := by fin_cases i <;> norm_num [L0176Wq, QR.toQ]
  exact h

theorem L0176Shape : L0176Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0176Hlo : ∀ i, ((L0176Lo i).toQ : ℝ) ≤ ((L0176Cq i).toQ : ℝ) := by
  intro i
  have h : (L0176Lo i).toQ ≤ (L0176Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0176Hhi : ∀ i, ((L0176Cq i).toQ : ℝ) ≤ ((L0176Hi i).toQ : ℝ) := by
  intro i
  have h : (L0176Cq i).toQ ≤ (L0176Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0176Hwlo : ∀ i, ((L0176Cq i).toQ : ℝ) - ((L0176Lo i).toQ : ℝ) ≤ ((L0176Wq i).toQ : ℝ) := by
  intro i
  have h : (L0176Cq i).toQ - (L0176Lo i).toQ ≤ (L0176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0176Hwhi : ∀ i, ((L0176Hi i).toQ : ℝ) - ((L0176Cq i).toQ : ℝ) ≤ ((L0176Wq i).toQ : ℝ) := by
  intro i
  have h : (L0176Hi i).toQ - (L0176Cq i).toQ ≤ (L0176Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0176Ctx : NLCtx L0176Cert :=
  mkCtx L0176Cert L0176Hlo L0176Hhi L0176Hwlo L0176Hwhi

/-- **The packed terminal accepts `L0176`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0176Term : pCheckTerm L0176W L0176Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0176TermPos : ∀ x ∈ L0176Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0176Ctx) L0176W_le L0176W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0176Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0176Shape pshapes_len)
    L0176Shape hpos hfoldPS L0176Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0176Bank {x : Fin 6 → ℝ} (hx : x ∈ L0176Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0176TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0177 -/

def L0177Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0177Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0177Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0177Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0177Cert : NLICert6 := mkRad2Cert L0177Lo L0177Hi L0177Cq L0177Wq

def L0177W : Fin 6 → PInt := rad2W L0177Cert

theorem L0177W_le : ∀ i, (L0177Cert.wq i).toQ ≤ (L0177W i).toQ := rad2W_le _

theorem L0177W_nonneg : ∀ i, 0 ≤ (L0177Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0177Wq i).toQ := by fin_cases i <;> norm_num [L0177Wq, QR.toQ]
  exact h

theorem L0177Shape : L0177Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0177Hlo : ∀ i, ((L0177Lo i).toQ : ℝ) ≤ ((L0177Cq i).toQ : ℝ) := by
  intro i
  have h : (L0177Lo i).toQ ≤ (L0177Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0177Hhi : ∀ i, ((L0177Cq i).toQ : ℝ) ≤ ((L0177Hi i).toQ : ℝ) := by
  intro i
  have h : (L0177Cq i).toQ ≤ (L0177Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0177Hwlo : ∀ i, ((L0177Cq i).toQ : ℝ) - ((L0177Lo i).toQ : ℝ) ≤ ((L0177Wq i).toQ : ℝ) := by
  intro i
  have h : (L0177Cq i).toQ - (L0177Lo i).toQ ≤ (L0177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0177Hwhi : ∀ i, ((L0177Hi i).toQ : ℝ) - ((L0177Cq i).toQ : ℝ) ≤ ((L0177Wq i).toQ : ℝ) := by
  intro i
  have h : (L0177Hi i).toQ - (L0177Cq i).toQ ≤ (L0177Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0177Ctx : NLCtx L0177Cert :=
  mkCtx L0177Cert L0177Hlo L0177Hhi L0177Hwlo L0177Hwhi

/-- **The packed terminal accepts `L0177`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0177Term : pCheckTerm L0177W L0177Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0177TermPos : ∀ x ∈ L0177Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0177Ctx) L0177W_le L0177W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0177Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0177Shape pshapes_len)
    L0177Shape hpos hfoldPS L0177Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0177Bank {x : Fin 6 → ℝ} (hx : x ∈ L0177Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0177TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0178 -/

def L0178Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0178Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0178Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0178Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0178Cert : NLICert6 := mkRad2Cert L0178Lo L0178Hi L0178Cq L0178Wq

def L0178W : Fin 6 → PInt := rad2W L0178Cert

theorem L0178W_le : ∀ i, (L0178Cert.wq i).toQ ≤ (L0178W i).toQ := rad2W_le _

theorem L0178W_nonneg : ∀ i, 0 ≤ (L0178Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0178Wq i).toQ := by fin_cases i <;> norm_num [L0178Wq, QR.toQ]
  exact h

theorem L0178Shape : L0178Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0178Hlo : ∀ i, ((L0178Lo i).toQ : ℝ) ≤ ((L0178Cq i).toQ : ℝ) := by
  intro i
  have h : (L0178Lo i).toQ ≤ (L0178Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0178Hhi : ∀ i, ((L0178Cq i).toQ : ℝ) ≤ ((L0178Hi i).toQ : ℝ) := by
  intro i
  have h : (L0178Cq i).toQ ≤ (L0178Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0178Hwlo : ∀ i, ((L0178Cq i).toQ : ℝ) - ((L0178Lo i).toQ : ℝ) ≤ ((L0178Wq i).toQ : ℝ) := by
  intro i
  have h : (L0178Cq i).toQ - (L0178Lo i).toQ ≤ (L0178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0178Hwhi : ∀ i, ((L0178Hi i).toQ : ℝ) - ((L0178Cq i).toQ : ℝ) ≤ ((L0178Wq i).toQ : ℝ) := by
  intro i
  have h : (L0178Hi i).toQ - (L0178Cq i).toQ ≤ (L0178Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0178Ctx : NLCtx L0178Cert :=
  mkCtx L0178Cert L0178Hlo L0178Hhi L0178Hwlo L0178Hwhi

/-- **The packed terminal accepts `L0178`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0178Term : pCheckTerm L0178W L0178Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0178TermPos : ∀ x ∈ L0178Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0178Ctx) L0178W_le L0178W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0178Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0178Shape pshapes_len)
    L0178Shape hpos hfoldPS L0178Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0178Bank {x : Fin 6 → ℝ} (hx : x ∈ L0178Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0178TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0179 -/

def L0179Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0179Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0179Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0179Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0179Cert : NLICert6 := mkRad2Cert L0179Lo L0179Hi L0179Cq L0179Wq

def L0179W : Fin 6 → PInt := rad2W L0179Cert

theorem L0179W_le : ∀ i, (L0179Cert.wq i).toQ ≤ (L0179W i).toQ := rad2W_le _

theorem L0179W_nonneg : ∀ i, 0 ≤ (L0179Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0179Wq i).toQ := by fin_cases i <;> norm_num [L0179Wq, QR.toQ]
  exact h

theorem L0179Shape : L0179Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0179Hlo : ∀ i, ((L0179Lo i).toQ : ℝ) ≤ ((L0179Cq i).toQ : ℝ) := by
  intro i
  have h : (L0179Lo i).toQ ≤ (L0179Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0179Hhi : ∀ i, ((L0179Cq i).toQ : ℝ) ≤ ((L0179Hi i).toQ : ℝ) := by
  intro i
  have h : (L0179Cq i).toQ ≤ (L0179Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0179Hwlo : ∀ i, ((L0179Cq i).toQ : ℝ) - ((L0179Lo i).toQ : ℝ) ≤ ((L0179Wq i).toQ : ℝ) := by
  intro i
  have h : (L0179Cq i).toQ - (L0179Lo i).toQ ≤ (L0179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0179Hwhi : ∀ i, ((L0179Hi i).toQ : ℝ) - ((L0179Cq i).toQ : ℝ) ≤ ((L0179Wq i).toQ : ℝ) := by
  intro i
  have h : (L0179Hi i).toQ - (L0179Cq i).toQ ≤ (L0179Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0179Ctx : NLCtx L0179Cert :=
  mkCtx L0179Cert L0179Hlo L0179Hhi L0179Hwlo L0179Hwhi

/-- **The packed terminal accepts `L0179`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0179Term : pCheckTerm L0179W L0179Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0179TermPos : ∀ x ∈ L0179Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0179Ctx) L0179W_le L0179W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0179Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0179Shape pshapes_len)
    L0179Shape hpos hfoldPS L0179Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0179Bank {x : Fin 6 → ℝ} (hx : x ∈ L0179Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0179TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0180 -/

def L0180Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0180Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0180Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0180Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0180Cert : NLICert6 := mkRad2Cert L0180Lo L0180Hi L0180Cq L0180Wq

def L0180W : Fin 6 → PInt := rad2W L0180Cert

theorem L0180W_le : ∀ i, (L0180Cert.wq i).toQ ≤ (L0180W i).toQ := rad2W_le _

theorem L0180W_nonneg : ∀ i, 0 ≤ (L0180Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0180Wq i).toQ := by fin_cases i <;> norm_num [L0180Wq, QR.toQ]
  exact h

theorem L0180Shape : L0180Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0180Hlo : ∀ i, ((L0180Lo i).toQ : ℝ) ≤ ((L0180Cq i).toQ : ℝ) := by
  intro i
  have h : (L0180Lo i).toQ ≤ (L0180Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0180Hhi : ∀ i, ((L0180Cq i).toQ : ℝ) ≤ ((L0180Hi i).toQ : ℝ) := by
  intro i
  have h : (L0180Cq i).toQ ≤ (L0180Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0180Hwlo : ∀ i, ((L0180Cq i).toQ : ℝ) - ((L0180Lo i).toQ : ℝ) ≤ ((L0180Wq i).toQ : ℝ) := by
  intro i
  have h : (L0180Cq i).toQ - (L0180Lo i).toQ ≤ (L0180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0180Hwhi : ∀ i, ((L0180Hi i).toQ : ℝ) - ((L0180Cq i).toQ : ℝ) ≤ ((L0180Wq i).toQ : ℝ) := by
  intro i
  have h : (L0180Hi i).toQ - (L0180Cq i).toQ ≤ (L0180Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0180Ctx : NLCtx L0180Cert :=
  mkCtx L0180Cert L0180Hlo L0180Hhi L0180Hwlo L0180Hwhi

/-- **The packed terminal accepts `L0180`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0180Term : pCheckTerm L0180W L0180Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0180TermPos : ∀ x ∈ L0180Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0180Ctx) L0180W_le L0180W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0180Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0180Shape pshapes_len)
    L0180Shape hpos hfoldPS L0180Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0180Bank {x : Fin 6 → ℝ} (hx : x ∈ L0180Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0180TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0181 -/

def L0181Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0181Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0181Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0181Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0181Cert : NLICert6 := mkRad2Cert L0181Lo L0181Hi L0181Cq L0181Wq

def L0181W : Fin 6 → PInt := rad2W L0181Cert

theorem L0181W_le : ∀ i, (L0181Cert.wq i).toQ ≤ (L0181W i).toQ := rad2W_le _

theorem L0181W_nonneg : ∀ i, 0 ≤ (L0181Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0181Wq i).toQ := by fin_cases i <;> norm_num [L0181Wq, QR.toQ]
  exact h

theorem L0181Shape : L0181Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0181Hlo : ∀ i, ((L0181Lo i).toQ : ℝ) ≤ ((L0181Cq i).toQ : ℝ) := by
  intro i
  have h : (L0181Lo i).toQ ≤ (L0181Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0181Hhi : ∀ i, ((L0181Cq i).toQ : ℝ) ≤ ((L0181Hi i).toQ : ℝ) := by
  intro i
  have h : (L0181Cq i).toQ ≤ (L0181Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0181Hwlo : ∀ i, ((L0181Cq i).toQ : ℝ) - ((L0181Lo i).toQ : ℝ) ≤ ((L0181Wq i).toQ : ℝ) := by
  intro i
  have h : (L0181Cq i).toQ - (L0181Lo i).toQ ≤ (L0181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0181Hwhi : ∀ i, ((L0181Hi i).toQ : ℝ) - ((L0181Cq i).toQ : ℝ) ≤ ((L0181Wq i).toQ : ℝ) := by
  intro i
  have h : (L0181Hi i).toQ - (L0181Cq i).toQ ≤ (L0181Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0181Ctx : NLCtx L0181Cert :=
  mkCtx L0181Cert L0181Hlo L0181Hhi L0181Hwlo L0181Hwhi

/-- **The packed terminal accepts `L0181`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0181Term : pCheckTerm L0181W L0181Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0181TermPos : ∀ x ∈ L0181Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0181Ctx) L0181W_le L0181W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0181Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0181Shape pshapes_len)
    L0181Shape hpos hfoldPS L0181Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0181Bank {x : Fin 6 → ℝ} (hx : x ∈ L0181Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0181TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0182 -/

def L0182Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0182Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0182Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(402897 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0182Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0182Cert : NLICert6 := mkRad2Cert L0182Lo L0182Hi L0182Cq L0182Wq

def L0182W : Fin 6 → PInt := rad2W L0182Cert

theorem L0182W_le : ∀ i, (L0182Cert.wq i).toQ ≤ (L0182W i).toQ := rad2W_le _

theorem L0182W_nonneg : ∀ i, 0 ≤ (L0182Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0182Wq i).toQ := by fin_cases i <;> norm_num [L0182Wq, QR.toQ]
  exact h

theorem L0182Shape : L0182Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0182Hlo : ∀ i, ((L0182Lo i).toQ : ℝ) ≤ ((L0182Cq i).toQ : ℝ) := by
  intro i
  have h : (L0182Lo i).toQ ≤ (L0182Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0182Hhi : ∀ i, ((L0182Cq i).toQ : ℝ) ≤ ((L0182Hi i).toQ : ℝ) := by
  intro i
  have h : (L0182Cq i).toQ ≤ (L0182Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0182Hwlo : ∀ i, ((L0182Cq i).toQ : ℝ) - ((L0182Lo i).toQ : ℝ) ≤ ((L0182Wq i).toQ : ℝ) := by
  intro i
  have h : (L0182Cq i).toQ - (L0182Lo i).toQ ≤ (L0182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0182Hwhi : ∀ i, ((L0182Hi i).toQ : ℝ) - ((L0182Cq i).toQ : ℝ) ≤ ((L0182Wq i).toQ : ℝ) := by
  intro i
  have h : (L0182Hi i).toQ - (L0182Cq i).toQ ≤ (L0182Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0182Ctx : NLCtx L0182Cert :=
  mkCtx L0182Cert L0182Hlo L0182Hhi L0182Hwlo L0182Hwhi

/-- **The packed terminal accepts `L0182`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0182Term : pCheckTerm L0182W L0182Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0182TermPos : ∀ x ∈ L0182Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0182Ctx) L0182W_le L0182W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0182Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0182Shape pshapes_len)
    L0182Shape hpos hfoldPS L0182Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0182Bank {x : Fin 6 → ℝ} (hx : x ∈ L0182Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0182TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0183 -/

def L0183Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(202897 : Int), 99999⟩, ⟨(102897 : Int), 49999⟩]
def L0183Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0183Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(408691 : Int), 199999⟩, ⟨(82897 : Int), 39999⟩]
def L0183Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 199999⟩, ⟨(2897 : Int), 199999⟩]

def L0183Cert : NLICert6 := mkRad2Cert L0183Lo L0183Hi L0183Cq L0183Wq

def L0183W : Fin 6 → PInt := rad2W L0183Cert

theorem L0183W_le : ∀ i, (L0183Cert.wq i).toQ ≤ (L0183W i).toQ := rad2W_le _

theorem L0183W_nonneg : ∀ i, 0 ≤ (L0183Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0183Wq i).toQ := by fin_cases i <;> norm_num [L0183Wq, QR.toQ]
  exact h

theorem L0183Shape : L0183Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0183Hlo : ∀ i, ((L0183Lo i).toQ : ℝ) ≤ ((L0183Cq i).toQ : ℝ) := by
  intro i
  have h : (L0183Lo i).toQ ≤ (L0183Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0183Hhi : ∀ i, ((L0183Cq i).toQ : ℝ) ≤ ((L0183Hi i).toQ : ℝ) := by
  intro i
  have h : (L0183Cq i).toQ ≤ (L0183Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0183Hwlo : ∀ i, ((L0183Cq i).toQ : ℝ) - ((L0183Lo i).toQ : ℝ) ≤ ((L0183Wq i).toQ : ℝ) := by
  intro i
  have h : (L0183Cq i).toQ - (L0183Lo i).toQ ≤ (L0183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0183Hwhi : ∀ i, ((L0183Hi i).toQ : ℝ) - ((L0183Cq i).toQ : ℝ) ≤ ((L0183Wq i).toQ : ℝ) := by
  intro i
  have h : (L0183Hi i).toQ - (L0183Cq i).toQ ≤ (L0183Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0183Ctx : NLCtx L0183Cert :=
  mkCtx L0183Cert L0183Hlo L0183Hhi L0183Hwlo L0183Hwhi

/-- **The packed terminal accepts `L0183`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0183Term : pCheckTerm L0183W L0183Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0183TermPos : ∀ x ∈ L0183Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0183Ctx) L0183W_le L0183W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0183Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0183Shape pshapes_len)
    L0183Shape hpos hfoldPS L0183Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0183Bank {x : Fin 6 → ℝ} (hx : x ∈ L0183Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0183TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0184 -/

def L0184Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0184Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0184Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0184Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0184Cert : NLICert6 := mkRad2Cert L0184Lo L0184Hi L0184Cq L0184Wq

def L0184W : Fin 6 → PInt := rad2W L0184Cert

theorem L0184W_le : ∀ i, (L0184Cert.wq i).toQ ≤ (L0184W i).toQ := rad2W_le _

theorem L0184W_nonneg : ∀ i, 0 ≤ (L0184Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0184Wq i).toQ := by fin_cases i <;> norm_num [L0184Wq, QR.toQ]
  exact h

theorem L0184Shape : L0184Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0184Hlo : ∀ i, ((L0184Lo i).toQ : ℝ) ≤ ((L0184Cq i).toQ : ℝ) := by
  intro i
  have h : (L0184Lo i).toQ ≤ (L0184Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0184Hhi : ∀ i, ((L0184Cq i).toQ : ℝ) ≤ ((L0184Hi i).toQ : ℝ) := by
  intro i
  have h : (L0184Cq i).toQ ≤ (L0184Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0184Hwlo : ∀ i, ((L0184Cq i).toQ : ℝ) - ((L0184Lo i).toQ : ℝ) ≤ ((L0184Wq i).toQ : ℝ) := by
  intro i
  have h : (L0184Cq i).toQ - (L0184Lo i).toQ ≤ (L0184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0184Hwhi : ∀ i, ((L0184Hi i).toQ : ℝ) - ((L0184Cq i).toQ : ℝ) ≤ ((L0184Wq i).toQ : ℝ) := by
  intro i
  have h : (L0184Hi i).toQ - (L0184Cq i).toQ ≤ (L0184Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0184Ctx : NLCtx L0184Cert :=
  mkCtx L0184Cert L0184Hlo L0184Hhi L0184Hwlo L0184Hwhi

/-- **The packed terminal accepts `L0184`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0184Term : pCheckTerm L0184W L0184Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0184TermPos : ∀ x ∈ L0184Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0184Ctx) L0184W_le L0184W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0184Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0184Shape pshapes_len)
    L0184Shape hpos hfoldPS L0184Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0184Bank {x : Fin 6 → ℝ} (hx : x ∈ L0184Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0184TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0185 -/

def L0185Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0185Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0185Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0185Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0185Cert : NLICert6 := mkRad2Cert L0185Lo L0185Hi L0185Cq L0185Wq

def L0185W : Fin 6 → PInt := rad2W L0185Cert

theorem L0185W_le : ∀ i, (L0185Cert.wq i).toQ ≤ (L0185W i).toQ := rad2W_le _

theorem L0185W_nonneg : ∀ i, 0 ≤ (L0185Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0185Wq i).toQ := by fin_cases i <;> norm_num [L0185Wq, QR.toQ]
  exact h

theorem L0185Shape : L0185Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0185Hlo : ∀ i, ((L0185Lo i).toQ : ℝ) ≤ ((L0185Cq i).toQ : ℝ) := by
  intro i
  have h : (L0185Lo i).toQ ≤ (L0185Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0185Hhi : ∀ i, ((L0185Cq i).toQ : ℝ) ≤ ((L0185Hi i).toQ : ℝ) := by
  intro i
  have h : (L0185Cq i).toQ ≤ (L0185Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0185Hwlo : ∀ i, ((L0185Cq i).toQ : ℝ) - ((L0185Lo i).toQ : ℝ) ≤ ((L0185Wq i).toQ : ℝ) := by
  intro i
  have h : (L0185Cq i).toQ - (L0185Lo i).toQ ≤ (L0185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0185Hwhi : ∀ i, ((L0185Hi i).toQ : ℝ) - ((L0185Cq i).toQ : ℝ) ≤ ((L0185Wq i).toQ : ℝ) := by
  intro i
  have h : (L0185Hi i).toQ - (L0185Cq i).toQ ≤ (L0185Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0185Ctx : NLCtx L0185Cert :=
  mkCtx L0185Cert L0185Hlo L0185Hhi L0185Hwlo L0185Hwhi

/-- **The packed terminal accepts `L0185`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0185Term : pCheckTerm L0185W L0185Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0185TermPos : ∀ x ∈ L0185Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0185Ctx) L0185W_le L0185W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0185Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0185Shape pshapes_len)
    L0185Shape hpos hfoldPS L0185Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0185Bank {x : Fin 6 → ℝ} (hx : x ∈ L0185Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0185TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0186 -/

def L0186Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0186Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0186Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0186Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0186Cert : NLICert6 := mkRad2Cert L0186Lo L0186Hi L0186Cq L0186Wq

def L0186W : Fin 6 → PInt := rad2W L0186Cert

theorem L0186W_le : ∀ i, (L0186Cert.wq i).toQ ≤ (L0186W i).toQ := rad2W_le _

theorem L0186W_nonneg : ∀ i, 0 ≤ (L0186Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0186Wq i).toQ := by fin_cases i <;> norm_num [L0186Wq, QR.toQ]
  exact h

theorem L0186Shape : L0186Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0186Hlo : ∀ i, ((L0186Lo i).toQ : ℝ) ≤ ((L0186Cq i).toQ : ℝ) := by
  intro i
  have h : (L0186Lo i).toQ ≤ (L0186Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0186Hhi : ∀ i, ((L0186Cq i).toQ : ℝ) ≤ ((L0186Hi i).toQ : ℝ) := by
  intro i
  have h : (L0186Cq i).toQ ≤ (L0186Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0186Hwlo : ∀ i, ((L0186Cq i).toQ : ℝ) - ((L0186Lo i).toQ : ℝ) ≤ ((L0186Wq i).toQ : ℝ) := by
  intro i
  have h : (L0186Cq i).toQ - (L0186Lo i).toQ ≤ (L0186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0186Hwhi : ∀ i, ((L0186Hi i).toQ : ℝ) - ((L0186Cq i).toQ : ℝ) ≤ ((L0186Wq i).toQ : ℝ) := by
  intro i
  have h : (L0186Hi i).toQ - (L0186Cq i).toQ ≤ (L0186Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0186Ctx : NLCtx L0186Cert :=
  mkCtx L0186Cert L0186Hlo L0186Hhi L0186Hwlo L0186Hwhi

/-- **The packed terminal accepts `L0186`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0186Term : pCheckTerm L0186W L0186Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0186TermPos : ∀ x ∈ L0186Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0186Ctx) L0186W_le L0186W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0186Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0186Shape pshapes_len)
    L0186Shape hpos hfoldPS L0186Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0186Bank {x : Fin 6 → ℝ} (hx : x ∈ L0186Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0186TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0187 -/

def L0187Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0187Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0187Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0187Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0187Cert : NLICert6 := mkRad2Cert L0187Lo L0187Hi L0187Cq L0187Wq

def L0187W : Fin 6 → PInt := rad2W L0187Cert

theorem L0187W_le : ∀ i, (L0187Cert.wq i).toQ ≤ (L0187W i).toQ := rad2W_le _

theorem L0187W_nonneg : ∀ i, 0 ≤ (L0187Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0187Wq i).toQ := by fin_cases i <;> norm_num [L0187Wq, QR.toQ]
  exact h

theorem L0187Shape : L0187Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0187Hlo : ∀ i, ((L0187Lo i).toQ : ℝ) ≤ ((L0187Cq i).toQ : ℝ) := by
  intro i
  have h : (L0187Lo i).toQ ≤ (L0187Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0187Hhi : ∀ i, ((L0187Cq i).toQ : ℝ) ≤ ((L0187Hi i).toQ : ℝ) := by
  intro i
  have h : (L0187Cq i).toQ ≤ (L0187Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0187Hwlo : ∀ i, ((L0187Cq i).toQ : ℝ) - ((L0187Lo i).toQ : ℝ) ≤ ((L0187Wq i).toQ : ℝ) := by
  intro i
  have h : (L0187Cq i).toQ - (L0187Lo i).toQ ≤ (L0187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0187Hwhi : ∀ i, ((L0187Hi i).toQ : ℝ) - ((L0187Cq i).toQ : ℝ) ≤ ((L0187Wq i).toQ : ℝ) := by
  intro i
  have h : (L0187Hi i).toQ - (L0187Cq i).toQ ≤ (L0187Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0187Ctx : NLCtx L0187Cert :=
  mkCtx L0187Cert L0187Hlo L0187Hhi L0187Hwlo L0187Hwhi

/-- **The packed terminal accepts `L0187`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0187Term : pCheckTerm L0187W L0187Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0187TermPos : ∀ x ∈ L0187Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0187Ctx) L0187W_le L0187W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0187Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0187Shape pshapes_len)
    L0187Shape hpos hfoldPS L0187Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0187Bank {x : Fin 6 → ℝ} (hx : x ∈ L0187Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0187TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0188 -/

def L0188Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0188Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0188Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0188Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0188Cert : NLICert6 := mkRad2Cert L0188Lo L0188Hi L0188Cq L0188Wq

def L0188W : Fin 6 → PInt := rad2W L0188Cert

theorem L0188W_le : ∀ i, (L0188Cert.wq i).toQ ≤ (L0188W i).toQ := rad2W_le _

theorem L0188W_nonneg : ∀ i, 0 ≤ (L0188Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0188Wq i).toQ := by fin_cases i <;> norm_num [L0188Wq, QR.toQ]
  exact h

theorem L0188Shape : L0188Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0188Hlo : ∀ i, ((L0188Lo i).toQ : ℝ) ≤ ((L0188Cq i).toQ : ℝ) := by
  intro i
  have h : (L0188Lo i).toQ ≤ (L0188Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0188Hhi : ∀ i, ((L0188Cq i).toQ : ℝ) ≤ ((L0188Hi i).toQ : ℝ) := by
  intro i
  have h : (L0188Cq i).toQ ≤ (L0188Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0188Hwlo : ∀ i, ((L0188Cq i).toQ : ℝ) - ((L0188Lo i).toQ : ℝ) ≤ ((L0188Wq i).toQ : ℝ) := by
  intro i
  have h : (L0188Cq i).toQ - (L0188Lo i).toQ ≤ (L0188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0188Hwhi : ∀ i, ((L0188Hi i).toQ : ℝ) - ((L0188Cq i).toQ : ℝ) ≤ ((L0188Wq i).toQ : ℝ) := by
  intro i
  have h : (L0188Hi i).toQ - (L0188Cq i).toQ ≤ (L0188Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0188Ctx : NLCtx L0188Cert :=
  mkCtx L0188Cert L0188Hlo L0188Hhi L0188Hwlo L0188Hwhi

/-- **The packed terminal accepts `L0188`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0188Term : pCheckTerm L0188W L0188Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0188TermPos : ∀ x ∈ L0188Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0188Ctx) L0188W_le L0188W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0188Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0188Shape pshapes_len)
    L0188Shape hpos hfoldPS L0188Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0188Bank {x : Fin 6 → ℝ} (hx : x ∈ L0188Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0188TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0189 -/

def L0189Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0189Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0189Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0189Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0189Cert : NLICert6 := mkRad2Cert L0189Lo L0189Hi L0189Cq L0189Wq

def L0189W : Fin 6 → PInt := rad2W L0189Cert

theorem L0189W_le : ∀ i, (L0189Cert.wq i).toQ ≤ (L0189W i).toQ := rad2W_le _

theorem L0189W_nonneg : ∀ i, 0 ≤ (L0189Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0189Wq i).toQ := by fin_cases i <;> norm_num [L0189Wq, QR.toQ]
  exact h

theorem L0189Shape : L0189Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0189Hlo : ∀ i, ((L0189Lo i).toQ : ℝ) ≤ ((L0189Cq i).toQ : ℝ) := by
  intro i
  have h : (L0189Lo i).toQ ≤ (L0189Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0189Hhi : ∀ i, ((L0189Cq i).toQ : ℝ) ≤ ((L0189Hi i).toQ : ℝ) := by
  intro i
  have h : (L0189Cq i).toQ ≤ (L0189Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0189Hwlo : ∀ i, ((L0189Cq i).toQ : ℝ) - ((L0189Lo i).toQ : ℝ) ≤ ((L0189Wq i).toQ : ℝ) := by
  intro i
  have h : (L0189Cq i).toQ - (L0189Lo i).toQ ≤ (L0189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0189Hwhi : ∀ i, ((L0189Hi i).toQ : ℝ) - ((L0189Cq i).toQ : ℝ) ≤ ((L0189Wq i).toQ : ℝ) := by
  intro i
  have h : (L0189Hi i).toQ - (L0189Cq i).toQ ≤ (L0189Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0189Ctx : NLCtx L0189Cert :=
  mkCtx L0189Cert L0189Hlo L0189Hhi L0189Hwlo L0189Hwhi

/-- **The packed terminal accepts `L0189`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0189Term : pCheckTerm L0189W L0189Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0189TermPos : ∀ x ∈ L0189Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0189Ctx) L0189W_le L0189W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0189Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0189Shape pshapes_len)
    L0189Shape hpos hfoldPS L0189Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0189Bank {x : Fin 6 → ℝ} (hx : x ∈ L0189Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0189TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0190 -/

def L0190Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0190Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0190Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0190Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0190Cert : NLICert6 := mkRad2Cert L0190Lo L0190Hi L0190Cq L0190Wq

def L0190W : Fin 6 → PInt := rad2W L0190Cert

theorem L0190W_le : ∀ i, (L0190Cert.wq i).toQ ≤ (L0190W i).toQ := rad2W_le _

theorem L0190W_nonneg : ∀ i, 0 ≤ (L0190Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0190Wq i).toQ := by fin_cases i <;> norm_num [L0190Wq, QR.toQ]
  exact h

theorem L0190Shape : L0190Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0190Hlo : ∀ i, ((L0190Lo i).toQ : ℝ) ≤ ((L0190Cq i).toQ : ℝ) := by
  intro i
  have h : (L0190Lo i).toQ ≤ (L0190Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0190Hhi : ∀ i, ((L0190Cq i).toQ : ℝ) ≤ ((L0190Hi i).toQ : ℝ) := by
  intro i
  have h : (L0190Cq i).toQ ≤ (L0190Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0190Hwlo : ∀ i, ((L0190Cq i).toQ : ℝ) - ((L0190Lo i).toQ : ℝ) ≤ ((L0190Wq i).toQ : ℝ) := by
  intro i
  have h : (L0190Cq i).toQ - (L0190Lo i).toQ ≤ (L0190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0190Hwhi : ∀ i, ((L0190Hi i).toQ : ℝ) - ((L0190Cq i).toQ : ℝ) ≤ ((L0190Wq i).toQ : ℝ) := by
  intro i
  have h : (L0190Hi i).toQ - (L0190Cq i).toQ ≤ (L0190Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0190Ctx : NLCtx L0190Cert :=
  mkCtx L0190Cert L0190Hlo L0190Hhi L0190Hwlo L0190Hwhi

/-- **The packed terminal accepts `L0190`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0190Term : pCheckTerm L0190W L0190Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0190TermPos : ∀ x ∈ L0190Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0190Ctx) L0190W_le L0190W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0190Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0190Shape pshapes_len)
    L0190Shape hpos hfoldPS L0190Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0190Bank {x : Fin 6 → ℝ} (hx : x ∈ L0190Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0190TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0191 -/

def L0191Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0191Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0191Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0191Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0191Cert : NLICert6 := mkRad2Cert L0191Lo L0191Hi L0191Cq L0191Wq

def L0191W : Fin 6 → PInt := rad2W L0191Cert

theorem L0191W_le : ∀ i, (L0191Cert.wq i).toQ ≤ (L0191W i).toQ := rad2W_le _

theorem L0191W_nonneg : ∀ i, 0 ≤ (L0191Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0191Wq i).toQ := by fin_cases i <;> norm_num [L0191Wq, QR.toQ]
  exact h

theorem L0191Shape : L0191Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0191Hlo : ∀ i, ((L0191Lo i).toQ : ℝ) ≤ ((L0191Cq i).toQ : ℝ) := by
  intro i
  have h : (L0191Lo i).toQ ≤ (L0191Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0191Hhi : ∀ i, ((L0191Cq i).toQ : ℝ) ≤ ((L0191Hi i).toQ : ℝ) := by
  intro i
  have h : (L0191Cq i).toQ ≤ (L0191Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0191Hwlo : ∀ i, ((L0191Cq i).toQ : ℝ) - ((L0191Lo i).toQ : ℝ) ≤ ((L0191Wq i).toQ : ℝ) := by
  intro i
  have h : (L0191Cq i).toQ - (L0191Lo i).toQ ≤ (L0191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0191Hwhi : ∀ i, ((L0191Hi i).toQ : ℝ) - ((L0191Cq i).toQ : ℝ) ≤ ((L0191Wq i).toQ : ℝ) := by
  intro i
  have h : (L0191Hi i).toQ - (L0191Cq i).toQ ≤ (L0191Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0191Ctx : NLCtx L0191Cert :=
  mkCtx L0191Cert L0191Hlo L0191Hhi L0191Hwlo L0191Hwhi

/-- **The packed terminal accepts `L0191`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0191Term : pCheckTerm L0191W L0191Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0191TermPos : ∀ x ∈ L0191Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0191Ctx) L0191W_le L0191W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0191Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0191Shape pshapes_len)
    L0191Shape hpos hfoldPS L0191Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0191Bank {x : Fin 6 → ℝ} (hx : x ∈ L0191Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0191TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
