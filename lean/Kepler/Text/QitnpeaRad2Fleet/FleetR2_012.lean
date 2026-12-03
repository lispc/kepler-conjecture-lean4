/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_012 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0192 -/

def L0192Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0192Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0192Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0192Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0192Cert : NLICert6 := mkRad2Cert L0192Lo L0192Hi L0192Cq L0192Wq

def L0192W : Fin 6 → PInt := rad2W L0192Cert

theorem L0192W_le : ∀ i, (L0192Cert.wq i).toQ ≤ (L0192W i).toQ := rad2W_le _

theorem L0192W_nonneg : ∀ i, 0 ≤ (L0192Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0192Wq i).toQ := by fin_cases i <;> norm_num [L0192Wq, QR.toQ]
  exact h

theorem L0192Shape : L0192Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0192Hlo : ∀ i, ((L0192Lo i).toQ : ℝ) ≤ ((L0192Cq i).toQ : ℝ) := by
  intro i
  have h : (L0192Lo i).toQ ≤ (L0192Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0192Hhi : ∀ i, ((L0192Cq i).toQ : ℝ) ≤ ((L0192Hi i).toQ : ℝ) := by
  intro i
  have h : (L0192Cq i).toQ ≤ (L0192Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0192Hwlo : ∀ i, ((L0192Cq i).toQ : ℝ) - ((L0192Lo i).toQ : ℝ) ≤ ((L0192Wq i).toQ : ℝ) := by
  intro i
  have h : (L0192Cq i).toQ - (L0192Lo i).toQ ≤ (L0192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0192Hwhi : ∀ i, ((L0192Hi i).toQ : ℝ) - ((L0192Cq i).toQ : ℝ) ≤ ((L0192Wq i).toQ : ℝ) := by
  intro i
  have h : (L0192Hi i).toQ - (L0192Cq i).toQ ≤ (L0192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0192Ctx : NLCtx L0192Cert :=
  mkCtx L0192Cert L0192Hlo L0192Hhi L0192Hwlo L0192Hwhi

/-- **The packed terminal accepts `L0192`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0192Term : pCheckTerm L0192W L0192Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0192TermPos : ∀ x ∈ L0192Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0192Ctx) L0192W_le L0192W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0192Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0192Shape pshapes_len)
    L0192Shape hpos hfoldPS L0192Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0192Bank {x : Fin 6 → ℝ} (hx : x ∈ L0192Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0192TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0193 -/

def L0193Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0193Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0193Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0193Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0193Cert : NLICert6 := mkRad2Cert L0193Lo L0193Hi L0193Cq L0193Wq

def L0193W : Fin 6 → PInt := rad2W L0193Cert

theorem L0193W_le : ∀ i, (L0193Cert.wq i).toQ ≤ (L0193W i).toQ := rad2W_le _

theorem L0193W_nonneg : ∀ i, 0 ≤ (L0193Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0193Wq i).toQ := by fin_cases i <;> norm_num [L0193Wq, QR.toQ]
  exact h

theorem L0193Shape : L0193Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0193Hlo : ∀ i, ((L0193Lo i).toQ : ℝ) ≤ ((L0193Cq i).toQ : ℝ) := by
  intro i
  have h : (L0193Lo i).toQ ≤ (L0193Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0193Hhi : ∀ i, ((L0193Cq i).toQ : ℝ) ≤ ((L0193Hi i).toQ : ℝ) := by
  intro i
  have h : (L0193Cq i).toQ ≤ (L0193Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0193Hwlo : ∀ i, ((L0193Cq i).toQ : ℝ) - ((L0193Lo i).toQ : ℝ) ≤ ((L0193Wq i).toQ : ℝ) := by
  intro i
  have h : (L0193Cq i).toQ - (L0193Lo i).toQ ≤ (L0193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0193Hwhi : ∀ i, ((L0193Hi i).toQ : ℝ) - ((L0193Cq i).toQ : ℝ) ≤ ((L0193Wq i).toQ : ℝ) := by
  intro i
  have h : (L0193Hi i).toQ - (L0193Cq i).toQ ≤ (L0193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0193Ctx : NLCtx L0193Cert :=
  mkCtx L0193Cert L0193Hlo L0193Hhi L0193Hwlo L0193Hwhi

/-- **The packed terminal accepts `L0193`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0193Term : pCheckTerm L0193W L0193Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0193TermPos : ∀ x ∈ L0193Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0193Ctx) L0193W_le L0193W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0193Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0193Shape pshapes_len)
    L0193Shape hpos hfoldPS L0193Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0193Bank {x : Fin 6 → ℝ} (hx : x ∈ L0193Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0193TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0194 -/

def L0194Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0194Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0194Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0194Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0194Cert : NLICert6 := mkRad2Cert L0194Lo L0194Hi L0194Cq L0194Wq

def L0194W : Fin 6 → PInt := rad2W L0194Cert

theorem L0194W_le : ∀ i, (L0194Cert.wq i).toQ ≤ (L0194W i).toQ := rad2W_le _

theorem L0194W_nonneg : ∀ i, 0 ≤ (L0194Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0194Wq i).toQ := by fin_cases i <;> norm_num [L0194Wq, QR.toQ]
  exact h

theorem L0194Shape : L0194Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0194Hlo : ∀ i, ((L0194Lo i).toQ : ℝ) ≤ ((L0194Cq i).toQ : ℝ) := by
  intro i
  have h : (L0194Lo i).toQ ≤ (L0194Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0194Hhi : ∀ i, ((L0194Cq i).toQ : ℝ) ≤ ((L0194Hi i).toQ : ℝ) := by
  intro i
  have h : (L0194Cq i).toQ ≤ (L0194Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0194Hwlo : ∀ i, ((L0194Cq i).toQ : ℝ) - ((L0194Lo i).toQ : ℝ) ≤ ((L0194Wq i).toQ : ℝ) := by
  intro i
  have h : (L0194Cq i).toQ - (L0194Lo i).toQ ≤ (L0194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0194Hwhi : ∀ i, ((L0194Hi i).toQ : ℝ) - ((L0194Cq i).toQ : ℝ) ≤ ((L0194Wq i).toQ : ℝ) := by
  intro i
  have h : (L0194Hi i).toQ - (L0194Cq i).toQ ≤ (L0194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0194Ctx : NLCtx L0194Cert :=
  mkCtx L0194Cert L0194Hlo L0194Hhi L0194Hwlo L0194Hwhi

/-- **The packed terminal accepts `L0194`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0194Term : pCheckTerm L0194W L0194Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0194TermPos : ∀ x ∈ L0194Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0194Ctx) L0194W_le L0194W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0194Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0194Shape pshapes_len)
    L0194Shape hpos hfoldPS L0194Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0194Bank {x : Fin 6 → ℝ} (hx : x ∈ L0194Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0194TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0195 -/

def L0195Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0195Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0195Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0195Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0195Cert : NLICert6 := mkRad2Cert L0195Lo L0195Hi L0195Cq L0195Wq

def L0195W : Fin 6 → PInt := rad2W L0195Cert

theorem L0195W_le : ∀ i, (L0195Cert.wq i).toQ ≤ (L0195W i).toQ := rad2W_le _

theorem L0195W_nonneg : ∀ i, 0 ≤ (L0195Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0195Wq i).toQ := by fin_cases i <;> norm_num [L0195Wq, QR.toQ]
  exact h

theorem L0195Shape : L0195Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0195Hlo : ∀ i, ((L0195Lo i).toQ : ℝ) ≤ ((L0195Cq i).toQ : ℝ) := by
  intro i
  have h : (L0195Lo i).toQ ≤ (L0195Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0195Hhi : ∀ i, ((L0195Cq i).toQ : ℝ) ≤ ((L0195Hi i).toQ : ℝ) := by
  intro i
  have h : (L0195Cq i).toQ ≤ (L0195Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0195Hwlo : ∀ i, ((L0195Cq i).toQ : ℝ) - ((L0195Lo i).toQ : ℝ) ≤ ((L0195Wq i).toQ : ℝ) := by
  intro i
  have h : (L0195Cq i).toQ - (L0195Lo i).toQ ≤ (L0195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0195Hwhi : ∀ i, ((L0195Hi i).toQ : ℝ) - ((L0195Cq i).toQ : ℝ) ≤ ((L0195Wq i).toQ : ℝ) := by
  intro i
  have h : (L0195Hi i).toQ - (L0195Cq i).toQ ≤ (L0195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0195Ctx : NLCtx L0195Cert :=
  mkCtx L0195Cert L0195Hlo L0195Hhi L0195Hwlo L0195Hwhi

/-- **The packed terminal accepts `L0195`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0195Term : pCheckTerm L0195W L0195Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0195TermPos : ∀ x ∈ L0195Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0195Ctx) L0195W_le L0195W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0195Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0195Shape pshapes_len)
    L0195Shape hpos hfoldPS L0195Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0195Bank {x : Fin 6 → ℝ} (hx : x ∈ L0195Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0195TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0196 -/

def L0196Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(208691 : Int), 99999⟩]
def L0196Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0196Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0196Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0196Cert : NLICert6 := mkRad2Cert L0196Lo L0196Hi L0196Cq L0196Wq

def L0196W : Fin 6 → PInt := rad2W L0196Cert

theorem L0196W_le : ∀ i, (L0196Cert.wq i).toQ ≤ (L0196W i).toQ := rad2W_le _

theorem L0196W_nonneg : ∀ i, 0 ≤ (L0196Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0196Wq i).toQ := by fin_cases i <;> norm_num [L0196Wq, QR.toQ]
  exact h

theorem L0196Shape : L0196Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0196Hlo : ∀ i, ((L0196Lo i).toQ : ℝ) ≤ ((L0196Cq i).toQ : ℝ) := by
  intro i
  have h : (L0196Lo i).toQ ≤ (L0196Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0196Hhi : ∀ i, ((L0196Cq i).toQ : ℝ) ≤ ((L0196Hi i).toQ : ℝ) := by
  intro i
  have h : (L0196Cq i).toQ ≤ (L0196Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0196Hwlo : ∀ i, ((L0196Cq i).toQ : ℝ) - ((L0196Lo i).toQ : ℝ) ≤ ((L0196Wq i).toQ : ℝ) := by
  intro i
  have h : (L0196Cq i).toQ - (L0196Lo i).toQ ≤ (L0196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0196Hwhi : ∀ i, ((L0196Hi i).toQ : ℝ) - ((L0196Cq i).toQ : ℝ) ≤ ((L0196Wq i).toQ : ℝ) := by
  intro i
  have h : (L0196Hi i).toQ - (L0196Cq i).toQ ≤ (L0196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0196Ctx : NLCtx L0196Cert :=
  mkCtx L0196Cert L0196Hlo L0196Hhi L0196Hwlo L0196Hwhi

/-- **The packed terminal accepts `L0196`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0196Term : pCheckTerm L0196W L0196Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0196TermPos : ∀ x ∈ L0196Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0196Ctx) L0196W_le L0196W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0196Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0196Shape pshapes_len)
    L0196Shape hpos hfoldPS L0196Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0196Bank {x : Fin 6 → ℝ} (hx : x ∈ L0196Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0196TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0197 -/

def L0197Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0197Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0197Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0197Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0197Cert : NLICert6 := mkRad2Cert L0197Lo L0197Hi L0197Cq L0197Wq

def L0197W : Fin 6 → PInt := rad2W L0197Cert

theorem L0197W_le : ∀ i, (L0197Cert.wq i).toQ ≤ (L0197W i).toQ := rad2W_le _

theorem L0197W_nonneg : ∀ i, 0 ≤ (L0197Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0197Wq i).toQ := by fin_cases i <;> norm_num [L0197Wq, QR.toQ]
  exact h

theorem L0197Shape : L0197Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0197Hlo : ∀ i, ((L0197Lo i).toQ : ℝ) ≤ ((L0197Cq i).toQ : ℝ) := by
  intro i
  have h : (L0197Lo i).toQ ≤ (L0197Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0197Hhi : ∀ i, ((L0197Cq i).toQ : ℝ) ≤ ((L0197Hi i).toQ : ℝ) := by
  intro i
  have h : (L0197Cq i).toQ ≤ (L0197Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0197Hwlo : ∀ i, ((L0197Cq i).toQ : ℝ) - ((L0197Lo i).toQ : ℝ) ≤ ((L0197Wq i).toQ : ℝ) := by
  intro i
  have h : (L0197Cq i).toQ - (L0197Lo i).toQ ≤ (L0197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0197Hwhi : ∀ i, ((L0197Hi i).toQ : ℝ) - ((L0197Cq i).toQ : ℝ) ≤ ((L0197Wq i).toQ : ℝ) := by
  intro i
  have h : (L0197Hi i).toQ - (L0197Cq i).toQ ≤ (L0197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0197Ctx : NLCtx L0197Cert :=
  mkCtx L0197Cert L0197Hlo L0197Hhi L0197Hwlo L0197Hwhi

/-- **The packed terminal accepts `L0197`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0197Term : pCheckTerm L0197W L0197Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0197TermPos : ∀ x ∈ L0197Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0197Ctx) L0197W_le L0197W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0197Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0197Shape pshapes_len)
    L0197Shape hpos hfoldPS L0197Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0197Bank {x : Fin 6 → ℝ} (hx : x ∈ L0197Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0197TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0198 -/

def L0198Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0198Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0198Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0198Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0198Cert : NLICert6 := mkRad2Cert L0198Lo L0198Hi L0198Cq L0198Wq

def L0198W : Fin 6 → PInt := rad2W L0198Cert

theorem L0198W_le : ∀ i, (L0198Cert.wq i).toQ ≤ (L0198W i).toQ := rad2W_le _

theorem L0198W_nonneg : ∀ i, 0 ≤ (L0198Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0198Wq i).toQ := by fin_cases i <;> norm_num [L0198Wq, QR.toQ]
  exact h

theorem L0198Shape : L0198Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0198Hlo : ∀ i, ((L0198Lo i).toQ : ℝ) ≤ ((L0198Cq i).toQ : ℝ) := by
  intro i
  have h : (L0198Lo i).toQ ≤ (L0198Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0198Hhi : ∀ i, ((L0198Cq i).toQ : ℝ) ≤ ((L0198Hi i).toQ : ℝ) := by
  intro i
  have h : (L0198Cq i).toQ ≤ (L0198Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0198Hwlo : ∀ i, ((L0198Cq i).toQ : ℝ) - ((L0198Lo i).toQ : ℝ) ≤ ((L0198Wq i).toQ : ℝ) := by
  intro i
  have h : (L0198Cq i).toQ - (L0198Lo i).toQ ≤ (L0198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0198Hwhi : ∀ i, ((L0198Hi i).toQ : ℝ) - ((L0198Cq i).toQ : ℝ) ≤ ((L0198Wq i).toQ : ℝ) := by
  intro i
  have h : (L0198Hi i).toQ - (L0198Cq i).toQ ≤ (L0198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0198Ctx : NLCtx L0198Cert :=
  mkCtx L0198Cert L0198Hlo L0198Hhi L0198Hwlo L0198Hwhi

/-- **The packed terminal accepts `L0198`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0198Term : pCheckTerm L0198W L0198Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0198TermPos : ∀ x ∈ L0198Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0198Ctx) L0198W_le L0198W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0198Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0198Shape pshapes_len)
    L0198Shape hpos hfoldPS L0198Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0198Bank {x : Fin 6 → ℝ} (hx : x ∈ L0198Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0198TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0199 -/

def L0199Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0199Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0199Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0199Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0199Cert : NLICert6 := mkRad2Cert L0199Lo L0199Hi L0199Cq L0199Wq

def L0199W : Fin 6 → PInt := rad2W L0199Cert

theorem L0199W_le : ∀ i, (L0199Cert.wq i).toQ ≤ (L0199W i).toQ := rad2W_le _

theorem L0199W_nonneg : ∀ i, 0 ≤ (L0199Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0199Wq i).toQ := by fin_cases i <;> norm_num [L0199Wq, QR.toQ]
  exact h

theorem L0199Shape : L0199Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0199Hlo : ∀ i, ((L0199Lo i).toQ : ℝ) ≤ ((L0199Cq i).toQ : ℝ) := by
  intro i
  have h : (L0199Lo i).toQ ≤ (L0199Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0199Hhi : ∀ i, ((L0199Cq i).toQ : ℝ) ≤ ((L0199Hi i).toQ : ℝ) := by
  intro i
  have h : (L0199Cq i).toQ ≤ (L0199Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0199Hwlo : ∀ i, ((L0199Cq i).toQ : ℝ) - ((L0199Lo i).toQ : ℝ) ≤ ((L0199Wq i).toQ : ℝ) := by
  intro i
  have h : (L0199Cq i).toQ - (L0199Lo i).toQ ≤ (L0199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0199Hwhi : ∀ i, ((L0199Hi i).toQ : ℝ) - ((L0199Cq i).toQ : ℝ) ≤ ((L0199Wq i).toQ : ℝ) := by
  intro i
  have h : (L0199Hi i).toQ - (L0199Cq i).toQ ≤ (L0199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0199Ctx : NLCtx L0199Cert :=
  mkCtx L0199Cert L0199Hlo L0199Hhi L0199Hwlo L0199Hwhi

/-- **The packed terminal accepts `L0199`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0199Term : pCheckTerm L0199W L0199Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0199TermPos : ∀ x ∈ L0199Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0199Ctx) L0199W_le L0199W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0199Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0199Shape pshapes_len)
    L0199Shape hpos hfoldPS L0199Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0199Bank {x : Fin 6 → ℝ} (hx : x ∈ L0199Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0199TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0200 -/

def L0200Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0200Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0200Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0200Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0200Cert : NLICert6 := mkRad2Cert L0200Lo L0200Hi L0200Cq L0200Wq

def L0200W : Fin 6 → PInt := rad2W L0200Cert

theorem L0200W_le : ∀ i, (L0200Cert.wq i).toQ ≤ (L0200W i).toQ := rad2W_le _

theorem L0200W_nonneg : ∀ i, 0 ≤ (L0200Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0200Wq i).toQ := by fin_cases i <;> norm_num [L0200Wq, QR.toQ]
  exact h

theorem L0200Shape : L0200Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0200Hlo : ∀ i, ((L0200Lo i).toQ : ℝ) ≤ ((L0200Cq i).toQ : ℝ) := by
  intro i
  have h : (L0200Lo i).toQ ≤ (L0200Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0200Hhi : ∀ i, ((L0200Cq i).toQ : ℝ) ≤ ((L0200Hi i).toQ : ℝ) := by
  intro i
  have h : (L0200Cq i).toQ ≤ (L0200Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0200Hwlo : ∀ i, ((L0200Cq i).toQ : ℝ) - ((L0200Lo i).toQ : ℝ) ≤ ((L0200Wq i).toQ : ℝ) := by
  intro i
  have h : (L0200Cq i).toQ - (L0200Lo i).toQ ≤ (L0200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0200Hwhi : ∀ i, ((L0200Hi i).toQ : ℝ) - ((L0200Cq i).toQ : ℝ) ≤ ((L0200Wq i).toQ : ℝ) := by
  intro i
  have h : (L0200Hi i).toQ - (L0200Cq i).toQ ≤ (L0200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0200Ctx : NLCtx L0200Cert :=
  mkCtx L0200Cert L0200Hlo L0200Hhi L0200Hwlo L0200Hwhi

/-- **The packed terminal accepts `L0200`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0200Term : pCheckTerm L0200W L0200Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0200TermPos : ∀ x ∈ L0200Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0200Ctx) L0200W_le L0200W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0200Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0200Shape pshapes_len)
    L0200Shape hpos hfoldPS L0200Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0200Bank {x : Fin 6 → ℝ} (hx : x ∈ L0200Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0200TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0201 -/

def L0201Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0201Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0201Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0201Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0201Cert : NLICert6 := mkRad2Cert L0201Lo L0201Hi L0201Cq L0201Wq

def L0201W : Fin 6 → PInt := rad2W L0201Cert

theorem L0201W_le : ∀ i, (L0201Cert.wq i).toQ ≤ (L0201W i).toQ := rad2W_le _

theorem L0201W_nonneg : ∀ i, 0 ≤ (L0201Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0201Wq i).toQ := by fin_cases i <;> norm_num [L0201Wq, QR.toQ]
  exact h

theorem L0201Shape : L0201Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0201Hlo : ∀ i, ((L0201Lo i).toQ : ℝ) ≤ ((L0201Cq i).toQ : ℝ) := by
  intro i
  have h : (L0201Lo i).toQ ≤ (L0201Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0201Hhi : ∀ i, ((L0201Cq i).toQ : ℝ) ≤ ((L0201Hi i).toQ : ℝ) := by
  intro i
  have h : (L0201Cq i).toQ ≤ (L0201Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0201Hwlo : ∀ i, ((L0201Cq i).toQ : ℝ) - ((L0201Lo i).toQ : ℝ) ≤ ((L0201Wq i).toQ : ℝ) := by
  intro i
  have h : (L0201Cq i).toQ - (L0201Lo i).toQ ≤ (L0201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0201Hwhi : ∀ i, ((L0201Hi i).toQ : ℝ) - ((L0201Cq i).toQ : ℝ) ≤ ((L0201Wq i).toQ : ℝ) := by
  intro i
  have h : (L0201Hi i).toQ - (L0201Cq i).toQ ≤ (L0201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0201Ctx : NLCtx L0201Cert :=
  mkCtx L0201Cert L0201Hlo L0201Hhi L0201Hwlo L0201Hwhi

/-- **The packed terminal accepts `L0201`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0201Term : pCheckTerm L0201W L0201Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0201TermPos : ∀ x ∈ L0201Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0201Ctx) L0201W_le L0201W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0201Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0201Shape pshapes_len)
    L0201Shape hpos hfoldPS L0201Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0201Bank {x : Fin 6 → ℝ} (hx : x ∈ L0201Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0201TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0202 -/

def L0202Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0202Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0202Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0202Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0202Cert : NLICert6 := mkRad2Cert L0202Lo L0202Hi L0202Cq L0202Wq

def L0202W : Fin 6 → PInt := rad2W L0202Cert

theorem L0202W_le : ∀ i, (L0202Cert.wq i).toQ ≤ (L0202W i).toQ := rad2W_le _

theorem L0202W_nonneg : ∀ i, 0 ≤ (L0202Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0202Wq i).toQ := by fin_cases i <;> norm_num [L0202Wq, QR.toQ]
  exact h

theorem L0202Shape : L0202Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0202Hlo : ∀ i, ((L0202Lo i).toQ : ℝ) ≤ ((L0202Cq i).toQ : ℝ) := by
  intro i
  have h : (L0202Lo i).toQ ≤ (L0202Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0202Hhi : ∀ i, ((L0202Cq i).toQ : ℝ) ≤ ((L0202Hi i).toQ : ℝ) := by
  intro i
  have h : (L0202Cq i).toQ ≤ (L0202Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0202Hwlo : ∀ i, ((L0202Cq i).toQ : ℝ) - ((L0202Lo i).toQ : ℝ) ≤ ((L0202Wq i).toQ : ℝ) := by
  intro i
  have h : (L0202Cq i).toQ - (L0202Lo i).toQ ≤ (L0202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0202Hwhi : ∀ i, ((L0202Hi i).toQ : ℝ) - ((L0202Cq i).toQ : ℝ) ≤ ((L0202Wq i).toQ : ℝ) := by
  intro i
  have h : (L0202Hi i).toQ - (L0202Cq i).toQ ≤ (L0202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0202Ctx : NLCtx L0202Cert :=
  mkCtx L0202Cert L0202Hlo L0202Hhi L0202Hwlo L0202Hwhi

/-- **The packed terminal accepts `L0202`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0202Term : pCheckTerm L0202W L0202Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0202TermPos : ∀ x ∈ L0202Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0202Ctx) L0202W_le L0202W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0202Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0202Shape pshapes_len)
    L0202Shape hpos hfoldPS L0202Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0202Bank {x : Fin 6 → ℝ} (hx : x ∈ L0202Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0202TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0203 -/

def L0203Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0203Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0203Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0203Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0203Cert : NLICert6 := mkRad2Cert L0203Lo L0203Hi L0203Cq L0203Wq

def L0203W : Fin 6 → PInt := rad2W L0203Cert

theorem L0203W_le : ∀ i, (L0203Cert.wq i).toQ ≤ (L0203W i).toQ := rad2W_le _

theorem L0203W_nonneg : ∀ i, 0 ≤ (L0203Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0203Wq i).toQ := by fin_cases i <;> norm_num [L0203Wq, QR.toQ]
  exact h

theorem L0203Shape : L0203Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0203Hlo : ∀ i, ((L0203Lo i).toQ : ℝ) ≤ ((L0203Cq i).toQ : ℝ) := by
  intro i
  have h : (L0203Lo i).toQ ≤ (L0203Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0203Hhi : ∀ i, ((L0203Cq i).toQ : ℝ) ≤ ((L0203Hi i).toQ : ℝ) := by
  intro i
  have h : (L0203Cq i).toQ ≤ (L0203Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0203Hwlo : ∀ i, ((L0203Cq i).toQ : ℝ) - ((L0203Lo i).toQ : ℝ) ≤ ((L0203Wq i).toQ : ℝ) := by
  intro i
  have h : (L0203Cq i).toQ - (L0203Lo i).toQ ≤ (L0203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0203Hwhi : ∀ i, ((L0203Hi i).toQ : ℝ) - ((L0203Cq i).toQ : ℝ) ≤ ((L0203Wq i).toQ : ℝ) := by
  intro i
  have h : (L0203Hi i).toQ - (L0203Cq i).toQ ≤ (L0203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0203Ctx : NLCtx L0203Cert :=
  mkCtx L0203Cert L0203Hlo L0203Hhi L0203Hwlo L0203Hwhi

/-- **The packed terminal accepts `L0203`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0203Term : pCheckTerm L0203W L0203Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0203TermPos : ∀ x ∈ L0203Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0203Ctx) L0203W_le L0203W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0203Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0203Shape pshapes_len)
    L0203Shape hpos hfoldPS L0203Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0203Bank {x : Fin 6 → ℝ} (hx : x ∈ L0203Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0203TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0204 -/

def L0204Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0204Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0204Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0204Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0204Cert : NLICert6 := mkRad2Cert L0204Lo L0204Hi L0204Cq L0204Wq

def L0204W : Fin 6 → PInt := rad2W L0204Cert

theorem L0204W_le : ∀ i, (L0204Cert.wq i).toQ ≤ (L0204W i).toQ := rad2W_le _

theorem L0204W_nonneg : ∀ i, 0 ≤ (L0204Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0204Wq i).toQ := by fin_cases i <;> norm_num [L0204Wq, QR.toQ]
  exact h

theorem L0204Shape : L0204Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0204Hlo : ∀ i, ((L0204Lo i).toQ : ℝ) ≤ ((L0204Cq i).toQ : ℝ) := by
  intro i
  have h : (L0204Lo i).toQ ≤ (L0204Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0204Hhi : ∀ i, ((L0204Cq i).toQ : ℝ) ≤ ((L0204Hi i).toQ : ℝ) := by
  intro i
  have h : (L0204Cq i).toQ ≤ (L0204Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0204Hwlo : ∀ i, ((L0204Cq i).toQ : ℝ) - ((L0204Lo i).toQ : ℝ) ≤ ((L0204Wq i).toQ : ℝ) := by
  intro i
  have h : (L0204Cq i).toQ - (L0204Lo i).toQ ≤ (L0204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0204Hwhi : ∀ i, ((L0204Hi i).toQ : ℝ) - ((L0204Cq i).toQ : ℝ) ≤ ((L0204Wq i).toQ : ℝ) := by
  intro i
  have h : (L0204Hi i).toQ - (L0204Cq i).toQ ≤ (L0204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0204Ctx : NLCtx L0204Cert :=
  mkCtx L0204Cert L0204Hlo L0204Hhi L0204Hwlo L0204Hwhi

/-- **The packed terminal accepts `L0204`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0204Term : pCheckTerm L0204W L0204Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0204TermPos : ∀ x ∈ L0204Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0204Ctx) L0204W_le L0204W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0204Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0204Shape pshapes_len)
    L0204Shape hpos hfoldPS L0204Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0204Bank {x : Fin 6 → ℝ} (hx : x ∈ L0204Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0204TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0205 -/

def L0205Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0205Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(208691 : Int), 99999⟩]
def L0205Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(82897 : Int), 39999⟩]
def L0205Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0205Cert : NLICert6 := mkRad2Cert L0205Lo L0205Hi L0205Cq L0205Wq

def L0205W : Fin 6 → PInt := rad2W L0205Cert

theorem L0205W_le : ∀ i, (L0205Cert.wq i).toQ ≤ (L0205W i).toQ := rad2W_le _

theorem L0205W_nonneg : ∀ i, 0 ≤ (L0205Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0205Wq i).toQ := by fin_cases i <;> norm_num [L0205Wq, QR.toQ]
  exact h

theorem L0205Shape : L0205Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0205Hlo : ∀ i, ((L0205Lo i).toQ : ℝ) ≤ ((L0205Cq i).toQ : ℝ) := by
  intro i
  have h : (L0205Lo i).toQ ≤ (L0205Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0205Hhi : ∀ i, ((L0205Cq i).toQ : ℝ) ≤ ((L0205Hi i).toQ : ℝ) := by
  intro i
  have h : (L0205Cq i).toQ ≤ (L0205Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0205Hwlo : ∀ i, ((L0205Cq i).toQ : ℝ) - ((L0205Lo i).toQ : ℝ) ≤ ((L0205Wq i).toQ : ℝ) := by
  intro i
  have h : (L0205Cq i).toQ - (L0205Lo i).toQ ≤ (L0205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0205Hwhi : ∀ i, ((L0205Hi i).toQ : ℝ) - ((L0205Cq i).toQ : ℝ) ≤ ((L0205Wq i).toQ : ℝ) := by
  intro i
  have h : (L0205Hi i).toQ - (L0205Cq i).toQ ≤ (L0205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0205Ctx : NLCtx L0205Cert :=
  mkCtx L0205Cert L0205Hlo L0205Hhi L0205Hwlo L0205Hwhi

/-- **The packed terminal accepts `L0205`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0205Term : pCheckTerm L0205W L0205Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0205TermPos : ∀ x ∈ L0205Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0205Ctx) L0205W_le L0205W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0205Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0205Shape pshapes_len)
    L0205Shape hpos hfoldPS L0205Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0205Bank {x : Fin 6 → ℝ} (hx : x ∈ L0205Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0205TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0206 -/

def L0206Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(208691 : Int), 99999⟩]
def L0206Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0206Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(420279 : Int), 199999⟩]
def L0206Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 199999⟩]

def L0206Cert : NLICert6 := mkRad2Cert L0206Lo L0206Hi L0206Cq L0206Wq

def L0206W : Fin 6 → PInt := rad2W L0206Cert

theorem L0206W_le : ∀ i, (L0206Cert.wq i).toQ ≤ (L0206W i).toQ := rad2W_le _

theorem L0206W_nonneg : ∀ i, 0 ≤ (L0206Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0206Wq i).toQ := by fin_cases i <;> norm_num [L0206Wq, QR.toQ]
  exact h

theorem L0206Shape : L0206Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0206Hlo : ∀ i, ((L0206Lo i).toQ : ℝ) ≤ ((L0206Cq i).toQ : ℝ) := by
  intro i
  have h : (L0206Lo i).toQ ≤ (L0206Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0206Hhi : ∀ i, ((L0206Cq i).toQ : ℝ) ≤ ((L0206Hi i).toQ : ℝ) := by
  intro i
  have h : (L0206Cq i).toQ ≤ (L0206Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0206Hwlo : ∀ i, ((L0206Cq i).toQ : ℝ) - ((L0206Lo i).toQ : ℝ) ≤ ((L0206Wq i).toQ : ℝ) := by
  intro i
  have h : (L0206Cq i).toQ - (L0206Lo i).toQ ≤ (L0206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0206Hwhi : ∀ i, ((L0206Hi i).toQ : ℝ) - ((L0206Cq i).toQ : ℝ) ≤ ((L0206Wq i).toQ : ℝ) := by
  intro i
  have h : (L0206Hi i).toQ - (L0206Cq i).toQ ≤ (L0206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0206Ctx : NLCtx L0206Cert :=
  mkCtx L0206Cert L0206Hlo L0206Hhi L0206Hwlo L0206Hwhi

/-- **The packed terminal accepts `L0206`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0206Term : pCheckTerm L0206W L0206Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0206TermPos : ∀ x ∈ L0206Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0206Ctx) L0206W_le L0206W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0206Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0206Shape pshapes_len)
    L0206Shape hpos hfoldPS L0206Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0206Bank {x : Fin 6 → ℝ} (hx : x ∈ L0206Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0206TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0207 -/

def L0207Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0207Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0207Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0207Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0207Cert : NLICert6 := mkRad2Cert L0207Lo L0207Hi L0207Cq L0207Wq

def L0207W : Fin 6 → PInt := rad2W L0207Cert

theorem L0207W_le : ∀ i, (L0207Cert.wq i).toQ ≤ (L0207W i).toQ := rad2W_le _

theorem L0207W_nonneg : ∀ i, 0 ≤ (L0207Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0207Wq i).toQ := by fin_cases i <;> norm_num [L0207Wq, QR.toQ]
  exact h

theorem L0207Shape : L0207Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0207Hlo : ∀ i, ((L0207Lo i).toQ : ℝ) ≤ ((L0207Cq i).toQ : ℝ) := by
  intro i
  have h : (L0207Lo i).toQ ≤ (L0207Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0207Hhi : ∀ i, ((L0207Cq i).toQ : ℝ) ≤ ((L0207Hi i).toQ : ℝ) := by
  intro i
  have h : (L0207Cq i).toQ ≤ (L0207Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0207Hwlo : ∀ i, ((L0207Cq i).toQ : ℝ) - ((L0207Lo i).toQ : ℝ) ≤ ((L0207Wq i).toQ : ℝ) := by
  intro i
  have h : (L0207Cq i).toQ - (L0207Lo i).toQ ≤ (L0207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0207Hwhi : ∀ i, ((L0207Hi i).toQ : ℝ) - ((L0207Cq i).toQ : ℝ) ≤ ((L0207Wq i).toQ : ℝ) := by
  intro i
  have h : (L0207Hi i).toQ - (L0207Cq i).toQ ≤ (L0207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0207Ctx : NLCtx L0207Cert :=
  mkCtx L0207Cert L0207Hlo L0207Hhi L0207Hwlo L0207Hwhi

/-- **The packed terminal accepts `L0207`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0207Term : pCheckTerm L0207W L0207Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0207TermPos : ∀ x ∈ L0207Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0207Ctx) L0207W_le L0207W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0207Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0207Shape pshapes_len)
    L0207Shape hpos hfoldPS L0207Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0207Bank {x : Fin 6 → ℝ} (hx : x ∈ L0207Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0207TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
