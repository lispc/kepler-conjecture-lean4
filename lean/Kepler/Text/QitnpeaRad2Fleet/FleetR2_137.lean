/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_137 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2192 -/

def L2192Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2192Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2192Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2192Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2192Cert : NLICert6 := mkRad2Cert L2192Lo L2192Hi L2192Cq L2192Wq

def L2192W : Fin 6 → PInt := rad2W L2192Cert

theorem L2192W_le : ∀ i, (L2192Cert.wq i).toQ ≤ (L2192W i).toQ := rad2W_le _

theorem L2192W_nonneg : ∀ i, 0 ≤ (L2192Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2192Wq i).toQ := by fin_cases i <;> norm_num [L2192Wq, QR.toQ]
  exact h

theorem L2192Shape : L2192Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2192Hlo : ∀ i, ((L2192Lo i).toQ : ℝ) ≤ ((L2192Cq i).toQ : ℝ) := by
  intro i
  have h : (L2192Lo i).toQ ≤ (L2192Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2192Hhi : ∀ i, ((L2192Cq i).toQ : ℝ) ≤ ((L2192Hi i).toQ : ℝ) := by
  intro i
  have h : (L2192Cq i).toQ ≤ (L2192Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2192Hwlo : ∀ i, ((L2192Cq i).toQ : ℝ) - ((L2192Lo i).toQ : ℝ) ≤ ((L2192Wq i).toQ : ℝ) := by
  intro i
  have h : (L2192Cq i).toQ - (L2192Lo i).toQ ≤ (L2192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2192Hwhi : ∀ i, ((L2192Hi i).toQ : ℝ) - ((L2192Cq i).toQ : ℝ) ≤ ((L2192Wq i).toQ : ℝ) := by
  intro i
  have h : (L2192Hi i).toQ - (L2192Cq i).toQ ≤ (L2192Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2192Ctx : NLCtx L2192Cert :=
  mkCtx L2192Cert L2192Hlo L2192Hhi L2192Hwlo L2192Hwhi

/-- **The packed terminal accepts `L2192`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2192Term : pCheckTerm L2192W L2192Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2192TermPos : ∀ x ∈ L2192Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2192Ctx) L2192W_le L2192W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2192Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2192Shape pshapes_len)
    L2192Shape hpos hfoldPS L2192Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2192Bank {x : Fin 6 → ℝ} (hx : x ∈ L2192Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2192TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2193 -/

def L2193Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2193Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2193Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2193Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2193Cert : NLICert6 := mkRad2Cert L2193Lo L2193Hi L2193Cq L2193Wq

def L2193W : Fin 6 → PInt := rad2W L2193Cert

theorem L2193W_le : ∀ i, (L2193Cert.wq i).toQ ≤ (L2193W i).toQ := rad2W_le _

theorem L2193W_nonneg : ∀ i, 0 ≤ (L2193Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2193Wq i).toQ := by fin_cases i <;> norm_num [L2193Wq, QR.toQ]
  exact h

theorem L2193Shape : L2193Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2193Hlo : ∀ i, ((L2193Lo i).toQ : ℝ) ≤ ((L2193Cq i).toQ : ℝ) := by
  intro i
  have h : (L2193Lo i).toQ ≤ (L2193Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2193Hhi : ∀ i, ((L2193Cq i).toQ : ℝ) ≤ ((L2193Hi i).toQ : ℝ) := by
  intro i
  have h : (L2193Cq i).toQ ≤ (L2193Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2193Hwlo : ∀ i, ((L2193Cq i).toQ : ℝ) - ((L2193Lo i).toQ : ℝ) ≤ ((L2193Wq i).toQ : ℝ) := by
  intro i
  have h : (L2193Cq i).toQ - (L2193Lo i).toQ ≤ (L2193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2193Hwhi : ∀ i, ((L2193Hi i).toQ : ℝ) - ((L2193Cq i).toQ : ℝ) ≤ ((L2193Wq i).toQ : ℝ) := by
  intro i
  have h : (L2193Hi i).toQ - (L2193Cq i).toQ ≤ (L2193Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2193Ctx : NLCtx L2193Cert :=
  mkCtx L2193Cert L2193Hlo L2193Hhi L2193Hwlo L2193Hwhi

/-- **The packed terminal accepts `L2193`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2193Term : pCheckTerm L2193W L2193Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2193TermPos : ∀ x ∈ L2193Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2193Ctx) L2193W_le L2193W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2193Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2193Shape pshapes_len)
    L2193Shape hpos hfoldPS L2193Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2193Bank {x : Fin 6 → ℝ} (hx : x ∈ L2193Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2193TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2194 -/

def L2194Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2194Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2194Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2194Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2194Cert : NLICert6 := mkRad2Cert L2194Lo L2194Hi L2194Cq L2194Wq

def L2194W : Fin 6 → PInt := rad2W L2194Cert

theorem L2194W_le : ∀ i, (L2194Cert.wq i).toQ ≤ (L2194W i).toQ := rad2W_le _

theorem L2194W_nonneg : ∀ i, 0 ≤ (L2194Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2194Wq i).toQ := by fin_cases i <;> norm_num [L2194Wq, QR.toQ]
  exact h

theorem L2194Shape : L2194Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2194Hlo : ∀ i, ((L2194Lo i).toQ : ℝ) ≤ ((L2194Cq i).toQ : ℝ) := by
  intro i
  have h : (L2194Lo i).toQ ≤ (L2194Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2194Hhi : ∀ i, ((L2194Cq i).toQ : ℝ) ≤ ((L2194Hi i).toQ : ℝ) := by
  intro i
  have h : (L2194Cq i).toQ ≤ (L2194Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2194Hwlo : ∀ i, ((L2194Cq i).toQ : ℝ) - ((L2194Lo i).toQ : ℝ) ≤ ((L2194Wq i).toQ : ℝ) := by
  intro i
  have h : (L2194Cq i).toQ - (L2194Lo i).toQ ≤ (L2194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2194Hwhi : ∀ i, ((L2194Hi i).toQ : ℝ) - ((L2194Cq i).toQ : ℝ) ≤ ((L2194Wq i).toQ : ℝ) := by
  intro i
  have h : (L2194Hi i).toQ - (L2194Cq i).toQ ≤ (L2194Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2194Ctx : NLCtx L2194Cert :=
  mkCtx L2194Cert L2194Hlo L2194Hhi L2194Hwlo L2194Hwhi

/-- **The packed terminal accepts `L2194`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2194Term : pCheckTerm L2194W L2194Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2194TermPos : ∀ x ∈ L2194Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2194Ctx) L2194W_le L2194W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2194Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2194Shape pshapes_len)
    L2194Shape hpos hfoldPS L2194Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2194Bank {x : Fin 6 → ℝ} (hx : x ∈ L2194Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2194TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2195 -/

def L2195Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2195Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2195Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2195Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2195Cert : NLICert6 := mkRad2Cert L2195Lo L2195Hi L2195Cq L2195Wq

def L2195W : Fin 6 → PInt := rad2W L2195Cert

theorem L2195W_le : ∀ i, (L2195Cert.wq i).toQ ≤ (L2195W i).toQ := rad2W_le _

theorem L2195W_nonneg : ∀ i, 0 ≤ (L2195Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2195Wq i).toQ := by fin_cases i <;> norm_num [L2195Wq, QR.toQ]
  exact h

theorem L2195Shape : L2195Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2195Hlo : ∀ i, ((L2195Lo i).toQ : ℝ) ≤ ((L2195Cq i).toQ : ℝ) := by
  intro i
  have h : (L2195Lo i).toQ ≤ (L2195Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2195Hhi : ∀ i, ((L2195Cq i).toQ : ℝ) ≤ ((L2195Hi i).toQ : ℝ) := by
  intro i
  have h : (L2195Cq i).toQ ≤ (L2195Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2195Hwlo : ∀ i, ((L2195Cq i).toQ : ℝ) - ((L2195Lo i).toQ : ℝ) ≤ ((L2195Wq i).toQ : ℝ) := by
  intro i
  have h : (L2195Cq i).toQ - (L2195Lo i).toQ ≤ (L2195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2195Hwhi : ∀ i, ((L2195Hi i).toQ : ℝ) - ((L2195Cq i).toQ : ℝ) ≤ ((L2195Wq i).toQ : ℝ) := by
  intro i
  have h : (L2195Hi i).toQ - (L2195Cq i).toQ ≤ (L2195Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2195Ctx : NLCtx L2195Cert :=
  mkCtx L2195Cert L2195Hlo L2195Hhi L2195Hwlo L2195Hwhi

/-- **The packed terminal accepts `L2195`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2195Term : pCheckTerm L2195W L2195Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2195TermPos : ∀ x ∈ L2195Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2195Ctx) L2195W_le L2195W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2195Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2195Shape pshapes_len)
    L2195Shape hpos hfoldPS L2195Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2195Bank {x : Fin 6 → ℝ} (hx : x ∈ L2195Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2195TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2196 -/

def L2196Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2196Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2196Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2196Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2196Cert : NLICert6 := mkRad2Cert L2196Lo L2196Hi L2196Cq L2196Wq

def L2196W : Fin 6 → PInt := rad2W L2196Cert

theorem L2196W_le : ∀ i, (L2196Cert.wq i).toQ ≤ (L2196W i).toQ := rad2W_le _

theorem L2196W_nonneg : ∀ i, 0 ≤ (L2196Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2196Wq i).toQ := by fin_cases i <;> norm_num [L2196Wq, QR.toQ]
  exact h

theorem L2196Shape : L2196Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2196Hlo : ∀ i, ((L2196Lo i).toQ : ℝ) ≤ ((L2196Cq i).toQ : ℝ) := by
  intro i
  have h : (L2196Lo i).toQ ≤ (L2196Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2196Hhi : ∀ i, ((L2196Cq i).toQ : ℝ) ≤ ((L2196Hi i).toQ : ℝ) := by
  intro i
  have h : (L2196Cq i).toQ ≤ (L2196Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2196Hwlo : ∀ i, ((L2196Cq i).toQ : ℝ) - ((L2196Lo i).toQ : ℝ) ≤ ((L2196Wq i).toQ : ℝ) := by
  intro i
  have h : (L2196Cq i).toQ - (L2196Lo i).toQ ≤ (L2196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2196Hwhi : ∀ i, ((L2196Hi i).toQ : ℝ) - ((L2196Cq i).toQ : ℝ) ≤ ((L2196Wq i).toQ : ℝ) := by
  intro i
  have h : (L2196Hi i).toQ - (L2196Cq i).toQ ≤ (L2196Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2196Ctx : NLCtx L2196Cert :=
  mkCtx L2196Cert L2196Hlo L2196Hhi L2196Hwlo L2196Hwhi

/-- **The packed terminal accepts `L2196`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2196Term : pCheckTerm L2196W L2196Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2196TermPos : ∀ x ∈ L2196Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2196Ctx) L2196W_le L2196W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2196Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2196Shape pshapes_len)
    L2196Shape hpos hfoldPS L2196Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2196Bank {x : Fin 6 → ℝ} (hx : x ∈ L2196Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2196TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2197 -/

def L2197Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2197Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2197Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2197Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2197Cert : NLICert6 := mkRad2Cert L2197Lo L2197Hi L2197Cq L2197Wq

def L2197W : Fin 6 → PInt := rad2W L2197Cert

theorem L2197W_le : ∀ i, (L2197Cert.wq i).toQ ≤ (L2197W i).toQ := rad2W_le _

theorem L2197W_nonneg : ∀ i, 0 ≤ (L2197Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2197Wq i).toQ := by fin_cases i <;> norm_num [L2197Wq, QR.toQ]
  exact h

theorem L2197Shape : L2197Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2197Hlo : ∀ i, ((L2197Lo i).toQ : ℝ) ≤ ((L2197Cq i).toQ : ℝ) := by
  intro i
  have h : (L2197Lo i).toQ ≤ (L2197Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2197Hhi : ∀ i, ((L2197Cq i).toQ : ℝ) ≤ ((L2197Hi i).toQ : ℝ) := by
  intro i
  have h : (L2197Cq i).toQ ≤ (L2197Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2197Hwlo : ∀ i, ((L2197Cq i).toQ : ℝ) - ((L2197Lo i).toQ : ℝ) ≤ ((L2197Wq i).toQ : ℝ) := by
  intro i
  have h : (L2197Cq i).toQ - (L2197Lo i).toQ ≤ (L2197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2197Hwhi : ∀ i, ((L2197Hi i).toQ : ℝ) - ((L2197Cq i).toQ : ℝ) ≤ ((L2197Wq i).toQ : ℝ) := by
  intro i
  have h : (L2197Hi i).toQ - (L2197Cq i).toQ ≤ (L2197Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2197Ctx : NLCtx L2197Cert :=
  mkCtx L2197Cert L2197Hlo L2197Hhi L2197Hwlo L2197Hwhi

/-- **The packed terminal accepts `L2197`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2197Term : pCheckTerm L2197W L2197Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2197TermPos : ∀ x ∈ L2197Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2197Ctx) L2197W_le L2197W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2197Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2197Shape pshapes_len)
    L2197Shape hpos hfoldPS L2197Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2197Bank {x : Fin 6 → ℝ} (hx : x ∈ L2197Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2197TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2198 -/

def L2198Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2198Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2198Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2198Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2198Cert : NLICert6 := mkRad2Cert L2198Lo L2198Hi L2198Cq L2198Wq

def L2198W : Fin 6 → PInt := rad2W L2198Cert

theorem L2198W_le : ∀ i, (L2198Cert.wq i).toQ ≤ (L2198W i).toQ := rad2W_le _

theorem L2198W_nonneg : ∀ i, 0 ≤ (L2198Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2198Wq i).toQ := by fin_cases i <;> norm_num [L2198Wq, QR.toQ]
  exact h

theorem L2198Shape : L2198Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2198Hlo : ∀ i, ((L2198Lo i).toQ : ℝ) ≤ ((L2198Cq i).toQ : ℝ) := by
  intro i
  have h : (L2198Lo i).toQ ≤ (L2198Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2198Hhi : ∀ i, ((L2198Cq i).toQ : ℝ) ≤ ((L2198Hi i).toQ : ℝ) := by
  intro i
  have h : (L2198Cq i).toQ ≤ (L2198Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2198Hwlo : ∀ i, ((L2198Cq i).toQ : ℝ) - ((L2198Lo i).toQ : ℝ) ≤ ((L2198Wq i).toQ : ℝ) := by
  intro i
  have h : (L2198Cq i).toQ - (L2198Lo i).toQ ≤ (L2198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2198Hwhi : ∀ i, ((L2198Hi i).toQ : ℝ) - ((L2198Cq i).toQ : ℝ) ≤ ((L2198Wq i).toQ : ℝ) := by
  intro i
  have h : (L2198Hi i).toQ - (L2198Cq i).toQ ≤ (L2198Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2198Ctx : NLCtx L2198Cert :=
  mkCtx L2198Cert L2198Hlo L2198Hhi L2198Hwlo L2198Hwhi

/-- **The packed terminal accepts `L2198`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2198Term : pCheckTerm L2198W L2198Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2198TermPos : ∀ x ∈ L2198Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2198Ctx) L2198W_le L2198W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2198Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2198Shape pshapes_len)
    L2198Shape hpos hfoldPS L2198Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2198Bank {x : Fin 6 → ℝ} (hx : x ∈ L2198Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2198TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2199 -/

def L2199Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2199Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2199Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2199Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2199Cert : NLICert6 := mkRad2Cert L2199Lo L2199Hi L2199Cq L2199Wq

def L2199W : Fin 6 → PInt := rad2W L2199Cert

theorem L2199W_le : ∀ i, (L2199Cert.wq i).toQ ≤ (L2199W i).toQ := rad2W_le _

theorem L2199W_nonneg : ∀ i, 0 ≤ (L2199Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2199Wq i).toQ := by fin_cases i <;> norm_num [L2199Wq, QR.toQ]
  exact h

theorem L2199Shape : L2199Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2199Hlo : ∀ i, ((L2199Lo i).toQ : ℝ) ≤ ((L2199Cq i).toQ : ℝ) := by
  intro i
  have h : (L2199Lo i).toQ ≤ (L2199Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2199Hhi : ∀ i, ((L2199Cq i).toQ : ℝ) ≤ ((L2199Hi i).toQ : ℝ) := by
  intro i
  have h : (L2199Cq i).toQ ≤ (L2199Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2199Hwlo : ∀ i, ((L2199Cq i).toQ : ℝ) - ((L2199Lo i).toQ : ℝ) ≤ ((L2199Wq i).toQ : ℝ) := by
  intro i
  have h : (L2199Cq i).toQ - (L2199Lo i).toQ ≤ (L2199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2199Hwhi : ∀ i, ((L2199Hi i).toQ : ℝ) - ((L2199Cq i).toQ : ℝ) ≤ ((L2199Wq i).toQ : ℝ) := by
  intro i
  have h : (L2199Hi i).toQ - (L2199Cq i).toQ ≤ (L2199Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2199Ctx : NLCtx L2199Cert :=
  mkCtx L2199Cert L2199Hlo L2199Hhi L2199Hwlo L2199Hwhi

/-- **The packed terminal accepts `L2199`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2199Term : pCheckTerm L2199W L2199Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2199TermPos : ∀ x ∈ L2199Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2199Ctx) L2199W_le L2199W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2199Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2199Shape pshapes_len)
    L2199Shape hpos hfoldPS L2199Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2199Bank {x : Fin 6 → ℝ} (hx : x ∈ L2199Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2199TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2200 -/

def L2200Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2200Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2200Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2200Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2200Cert : NLICert6 := mkRad2Cert L2200Lo L2200Hi L2200Cq L2200Wq

def L2200W : Fin 6 → PInt := rad2W L2200Cert

theorem L2200W_le : ∀ i, (L2200Cert.wq i).toQ ≤ (L2200W i).toQ := rad2W_le _

theorem L2200W_nonneg : ∀ i, 0 ≤ (L2200Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2200Wq i).toQ := by fin_cases i <;> norm_num [L2200Wq, QR.toQ]
  exact h

theorem L2200Shape : L2200Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2200Hlo : ∀ i, ((L2200Lo i).toQ : ℝ) ≤ ((L2200Cq i).toQ : ℝ) := by
  intro i
  have h : (L2200Lo i).toQ ≤ (L2200Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2200Hhi : ∀ i, ((L2200Cq i).toQ : ℝ) ≤ ((L2200Hi i).toQ : ℝ) := by
  intro i
  have h : (L2200Cq i).toQ ≤ (L2200Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2200Hwlo : ∀ i, ((L2200Cq i).toQ : ℝ) - ((L2200Lo i).toQ : ℝ) ≤ ((L2200Wq i).toQ : ℝ) := by
  intro i
  have h : (L2200Cq i).toQ - (L2200Lo i).toQ ≤ (L2200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2200Hwhi : ∀ i, ((L2200Hi i).toQ : ℝ) - ((L2200Cq i).toQ : ℝ) ≤ ((L2200Wq i).toQ : ℝ) := by
  intro i
  have h : (L2200Hi i).toQ - (L2200Cq i).toQ ≤ (L2200Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2200Ctx : NLCtx L2200Cert :=
  mkCtx L2200Cert L2200Hlo L2200Hhi L2200Hwlo L2200Hwhi

/-- **The packed terminal accepts `L2200`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2200Term : pCheckTerm L2200W L2200Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2200TermPos : ∀ x ∈ L2200Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2200Ctx) L2200W_le L2200W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2200Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2200Shape pshapes_len)
    L2200Shape hpos hfoldPS L2200Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2200Bank {x : Fin 6 → ℝ} (hx : x ∈ L2200Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2200TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2201 -/

def L2201Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2201Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2201Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2201Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2201Cert : NLICert6 := mkRad2Cert L2201Lo L2201Hi L2201Cq L2201Wq

def L2201W : Fin 6 → PInt := rad2W L2201Cert

theorem L2201W_le : ∀ i, (L2201Cert.wq i).toQ ≤ (L2201W i).toQ := rad2W_le _

theorem L2201W_nonneg : ∀ i, 0 ≤ (L2201Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2201Wq i).toQ := by fin_cases i <;> norm_num [L2201Wq, QR.toQ]
  exact h

theorem L2201Shape : L2201Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2201Hlo : ∀ i, ((L2201Lo i).toQ : ℝ) ≤ ((L2201Cq i).toQ : ℝ) := by
  intro i
  have h : (L2201Lo i).toQ ≤ (L2201Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2201Hhi : ∀ i, ((L2201Cq i).toQ : ℝ) ≤ ((L2201Hi i).toQ : ℝ) := by
  intro i
  have h : (L2201Cq i).toQ ≤ (L2201Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2201Hwlo : ∀ i, ((L2201Cq i).toQ : ℝ) - ((L2201Lo i).toQ : ℝ) ≤ ((L2201Wq i).toQ : ℝ) := by
  intro i
  have h : (L2201Cq i).toQ - (L2201Lo i).toQ ≤ (L2201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2201Hwhi : ∀ i, ((L2201Hi i).toQ : ℝ) - ((L2201Cq i).toQ : ℝ) ≤ ((L2201Wq i).toQ : ℝ) := by
  intro i
  have h : (L2201Hi i).toQ - (L2201Cq i).toQ ≤ (L2201Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2201Ctx : NLCtx L2201Cert :=
  mkCtx L2201Cert L2201Hlo L2201Hhi L2201Hwlo L2201Hwhi

/-- **The packed terminal accepts `L2201`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2201Term : pCheckTerm L2201W L2201Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2201TermPos : ∀ x ∈ L2201Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2201Ctx) L2201W_le L2201W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2201Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2201Shape pshapes_len)
    L2201Shape hpos hfoldPS L2201Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2201Bank {x : Fin 6 → ℝ} (hx : x ∈ L2201Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2201TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2202 -/

def L2202Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2202Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2202Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2202Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2202Cert : NLICert6 := mkRad2Cert L2202Lo L2202Hi L2202Cq L2202Wq

def L2202W : Fin 6 → PInt := rad2W L2202Cert

theorem L2202W_le : ∀ i, (L2202Cert.wq i).toQ ≤ (L2202W i).toQ := rad2W_le _

theorem L2202W_nonneg : ∀ i, 0 ≤ (L2202Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2202Wq i).toQ := by fin_cases i <;> norm_num [L2202Wq, QR.toQ]
  exact h

theorem L2202Shape : L2202Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2202Hlo : ∀ i, ((L2202Lo i).toQ : ℝ) ≤ ((L2202Cq i).toQ : ℝ) := by
  intro i
  have h : (L2202Lo i).toQ ≤ (L2202Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2202Hhi : ∀ i, ((L2202Cq i).toQ : ℝ) ≤ ((L2202Hi i).toQ : ℝ) := by
  intro i
  have h : (L2202Cq i).toQ ≤ (L2202Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2202Hwlo : ∀ i, ((L2202Cq i).toQ : ℝ) - ((L2202Lo i).toQ : ℝ) ≤ ((L2202Wq i).toQ : ℝ) := by
  intro i
  have h : (L2202Cq i).toQ - (L2202Lo i).toQ ≤ (L2202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2202Hwhi : ∀ i, ((L2202Hi i).toQ : ℝ) - ((L2202Cq i).toQ : ℝ) ≤ ((L2202Wq i).toQ : ℝ) := by
  intro i
  have h : (L2202Hi i).toQ - (L2202Cq i).toQ ≤ (L2202Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2202Ctx : NLCtx L2202Cert :=
  mkCtx L2202Cert L2202Hlo L2202Hhi L2202Hwlo L2202Hwhi

/-- **The packed terminal accepts `L2202`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2202Term : pCheckTerm L2202W L2202Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2202TermPos : ∀ x ∈ L2202Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2202Ctx) L2202W_le L2202W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2202Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2202Shape pshapes_len)
    L2202Shape hpos hfoldPS L2202Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2202Bank {x : Fin 6 → ℝ} (hx : x ∈ L2202Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2202TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2203 -/

def L2203Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L2203Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2203Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2203Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2203Cert : NLICert6 := mkRad2Cert L2203Lo L2203Hi L2203Cq L2203Wq

def L2203W : Fin 6 → PInt := rad2W L2203Cert

theorem L2203W_le : ∀ i, (L2203Cert.wq i).toQ ≤ (L2203W i).toQ := rad2W_le _

theorem L2203W_nonneg : ∀ i, 0 ≤ (L2203Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2203Wq i).toQ := by fin_cases i <;> norm_num [L2203Wq, QR.toQ]
  exact h

theorem L2203Shape : L2203Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2203Hlo : ∀ i, ((L2203Lo i).toQ : ℝ) ≤ ((L2203Cq i).toQ : ℝ) := by
  intro i
  have h : (L2203Lo i).toQ ≤ (L2203Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2203Hhi : ∀ i, ((L2203Cq i).toQ : ℝ) ≤ ((L2203Hi i).toQ : ℝ) := by
  intro i
  have h : (L2203Cq i).toQ ≤ (L2203Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2203Hwlo : ∀ i, ((L2203Cq i).toQ : ℝ) - ((L2203Lo i).toQ : ℝ) ≤ ((L2203Wq i).toQ : ℝ) := by
  intro i
  have h : (L2203Cq i).toQ - (L2203Lo i).toQ ≤ (L2203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2203Hwhi : ∀ i, ((L2203Hi i).toQ : ℝ) - ((L2203Cq i).toQ : ℝ) ≤ ((L2203Wq i).toQ : ℝ) := by
  intro i
  have h : (L2203Hi i).toQ - (L2203Cq i).toQ ≤ (L2203Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2203Ctx : NLCtx L2203Cert :=
  mkCtx L2203Cert L2203Hlo L2203Hhi L2203Hwlo L2203Hwhi

/-- **The packed terminal accepts `L2203`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2203Term : pCheckTerm L2203W L2203Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2203TermPos : ∀ x ∈ L2203Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2203Ctx) L2203W_le L2203W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2203Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2203Shape pshapes_len)
    L2203Shape hpos hfoldPS L2203Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2203Bank {x : Fin 6 → ℝ} (hx : x ∈ L2203Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2203TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2204 -/

def L2204Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2204Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2204Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2204Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2204Cert : NLICert6 := mkRad2Cert L2204Lo L2204Hi L2204Cq L2204Wq

def L2204W : Fin 6 → PInt := rad2W L2204Cert

theorem L2204W_le : ∀ i, (L2204Cert.wq i).toQ ≤ (L2204W i).toQ := rad2W_le _

theorem L2204W_nonneg : ∀ i, 0 ≤ (L2204Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2204Wq i).toQ := by fin_cases i <;> norm_num [L2204Wq, QR.toQ]
  exact h

theorem L2204Shape : L2204Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2204Hlo : ∀ i, ((L2204Lo i).toQ : ℝ) ≤ ((L2204Cq i).toQ : ℝ) := by
  intro i
  have h : (L2204Lo i).toQ ≤ (L2204Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2204Hhi : ∀ i, ((L2204Cq i).toQ : ℝ) ≤ ((L2204Hi i).toQ : ℝ) := by
  intro i
  have h : (L2204Cq i).toQ ≤ (L2204Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2204Hwlo : ∀ i, ((L2204Cq i).toQ : ℝ) - ((L2204Lo i).toQ : ℝ) ≤ ((L2204Wq i).toQ : ℝ) := by
  intro i
  have h : (L2204Cq i).toQ - (L2204Lo i).toQ ≤ (L2204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2204Hwhi : ∀ i, ((L2204Hi i).toQ : ℝ) - ((L2204Cq i).toQ : ℝ) ≤ ((L2204Wq i).toQ : ℝ) := by
  intro i
  have h : (L2204Hi i).toQ - (L2204Cq i).toQ ≤ (L2204Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2204Ctx : NLCtx L2204Cert :=
  mkCtx L2204Cert L2204Hlo L2204Hhi L2204Hwlo L2204Hwhi

/-- **The packed terminal accepts `L2204`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2204Term : pCheckTerm L2204W L2204Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2204TermPos : ∀ x ∈ L2204Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2204Ctx) L2204W_le L2204W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2204Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2204Shape pshapes_len)
    L2204Shape hpos hfoldPS L2204Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2204Bank {x : Fin 6 → ℝ} (hx : x ∈ L2204Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2204TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2205 -/

def L2205Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2205Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2205Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L2205Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2205Cert : NLICert6 := mkRad2Cert L2205Lo L2205Hi L2205Cq L2205Wq

def L2205W : Fin 6 → PInt := rad2W L2205Cert

theorem L2205W_le : ∀ i, (L2205Cert.wq i).toQ ≤ (L2205W i).toQ := rad2W_le _

theorem L2205W_nonneg : ∀ i, 0 ≤ (L2205Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2205Wq i).toQ := by fin_cases i <;> norm_num [L2205Wq, QR.toQ]
  exact h

theorem L2205Shape : L2205Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2205Hlo : ∀ i, ((L2205Lo i).toQ : ℝ) ≤ ((L2205Cq i).toQ : ℝ) := by
  intro i
  have h : (L2205Lo i).toQ ≤ (L2205Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2205Hhi : ∀ i, ((L2205Cq i).toQ : ℝ) ≤ ((L2205Hi i).toQ : ℝ) := by
  intro i
  have h : (L2205Cq i).toQ ≤ (L2205Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2205Hwlo : ∀ i, ((L2205Cq i).toQ : ℝ) - ((L2205Lo i).toQ : ℝ) ≤ ((L2205Wq i).toQ : ℝ) := by
  intro i
  have h : (L2205Cq i).toQ - (L2205Lo i).toQ ≤ (L2205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2205Hwhi : ∀ i, ((L2205Hi i).toQ : ℝ) - ((L2205Cq i).toQ : ℝ) ≤ ((L2205Wq i).toQ : ℝ) := by
  intro i
  have h : (L2205Hi i).toQ - (L2205Cq i).toQ ≤ (L2205Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2205Ctx : NLCtx L2205Cert :=
  mkCtx L2205Cert L2205Hlo L2205Hhi L2205Hwlo L2205Hwhi

/-- **The packed terminal accepts `L2205`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2205Term : pCheckTerm L2205W L2205Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2205TermPos : ∀ x ∈ L2205Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2205Ctx) L2205W_le L2205W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2205Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2205Shape pshapes_len)
    L2205Shape hpos hfoldPS L2205Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2205Bank {x : Fin 6 → ℝ} (hx : x ∈ L2205Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2205TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2206 -/

def L2206Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2206Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L2206Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2206Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2206Cert : NLICert6 := mkRad2Cert L2206Lo L2206Hi L2206Cq L2206Wq

def L2206W : Fin 6 → PInt := rad2W L2206Cert

theorem L2206W_le : ∀ i, (L2206Cert.wq i).toQ ≤ (L2206W i).toQ := rad2W_le _

theorem L2206W_nonneg : ∀ i, 0 ≤ (L2206Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2206Wq i).toQ := by fin_cases i <;> norm_num [L2206Wq, QR.toQ]
  exact h

theorem L2206Shape : L2206Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2206Hlo : ∀ i, ((L2206Lo i).toQ : ℝ) ≤ ((L2206Cq i).toQ : ℝ) := by
  intro i
  have h : (L2206Lo i).toQ ≤ (L2206Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2206Hhi : ∀ i, ((L2206Cq i).toQ : ℝ) ≤ ((L2206Hi i).toQ : ℝ) := by
  intro i
  have h : (L2206Cq i).toQ ≤ (L2206Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2206Hwlo : ∀ i, ((L2206Cq i).toQ : ℝ) - ((L2206Lo i).toQ : ℝ) ≤ ((L2206Wq i).toQ : ℝ) := by
  intro i
  have h : (L2206Cq i).toQ - (L2206Lo i).toQ ≤ (L2206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2206Hwhi : ∀ i, ((L2206Hi i).toQ : ℝ) - ((L2206Cq i).toQ : ℝ) ≤ ((L2206Wq i).toQ : ℝ) := by
  intro i
  have h : (L2206Hi i).toQ - (L2206Cq i).toQ ≤ (L2206Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2206Ctx : NLCtx L2206Cert :=
  mkCtx L2206Cert L2206Hlo L2206Hhi L2206Hwlo L2206Hwhi

/-- **The packed terminal accepts `L2206`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2206Term : pCheckTerm L2206W L2206Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2206TermPos : ∀ x ∈ L2206Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2206Ctx) L2206W_le L2206W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2206Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2206Shape pshapes_len)
    L2206Shape hpos hfoldPS L2206Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2206Bank {x : Fin 6 → ℝ} (hx : x ∈ L2206Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2206TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2207 -/

def L2207Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2207Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2207Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2207Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2207Cert : NLICert6 := mkRad2Cert L2207Lo L2207Hi L2207Cq L2207Wq

def L2207W : Fin 6 → PInt := rad2W L2207Cert

theorem L2207W_le : ∀ i, (L2207Cert.wq i).toQ ≤ (L2207W i).toQ := rad2W_le _

theorem L2207W_nonneg : ∀ i, 0 ≤ (L2207Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2207Wq i).toQ := by fin_cases i <;> norm_num [L2207Wq, QR.toQ]
  exact h

theorem L2207Shape : L2207Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2207Hlo : ∀ i, ((L2207Lo i).toQ : ℝ) ≤ ((L2207Cq i).toQ : ℝ) := by
  intro i
  have h : (L2207Lo i).toQ ≤ (L2207Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2207Hhi : ∀ i, ((L2207Cq i).toQ : ℝ) ≤ ((L2207Hi i).toQ : ℝ) := by
  intro i
  have h : (L2207Cq i).toQ ≤ (L2207Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2207Hwlo : ∀ i, ((L2207Cq i).toQ : ℝ) - ((L2207Lo i).toQ : ℝ) ≤ ((L2207Wq i).toQ : ℝ) := by
  intro i
  have h : (L2207Cq i).toQ - (L2207Lo i).toQ ≤ (L2207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2207Hwhi : ∀ i, ((L2207Hi i).toQ : ℝ) - ((L2207Cq i).toQ : ℝ) ≤ ((L2207Wq i).toQ : ℝ) := by
  intro i
  have h : (L2207Hi i).toQ - (L2207Cq i).toQ ≤ (L2207Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2207Ctx : NLCtx L2207Cert :=
  mkCtx L2207Cert L2207Hlo L2207Hhi L2207Hwlo L2207Hwhi

/-- **The packed terminal accepts `L2207`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2207Term : pCheckTerm L2207W L2207Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2207TermPos : ∀ x ∈ L2207Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2207Ctx) L2207W_le L2207W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2207Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2207Shape pshapes_len)
    L2207Shape hpos hfoldPS L2207Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2207Bank {x : Fin 6 → ℝ} (hx : x ∈ L2207Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2207TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
