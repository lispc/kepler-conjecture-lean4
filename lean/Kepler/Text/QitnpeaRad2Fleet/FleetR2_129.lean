/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_129 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2064 -/

def L2064Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2064Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2064Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2064Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2064Cert : NLICert6 := mkRad2Cert L2064Lo L2064Hi L2064Cq L2064Wq

def L2064W : Fin 6 → PInt := rad2W L2064Cert

theorem L2064W_le : ∀ i, (L2064Cert.wq i).toQ ≤ (L2064W i).toQ := rad2W_le _

theorem L2064W_nonneg : ∀ i, 0 ≤ (L2064Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2064Wq i).toQ := by fin_cases i <;> norm_num [L2064Wq, QR.toQ]
  exact h

theorem L2064Shape : L2064Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2064Hlo : ∀ i, ((L2064Lo i).toQ : ℝ) ≤ ((L2064Cq i).toQ : ℝ) := by
  intro i
  have h : (L2064Lo i).toQ ≤ (L2064Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2064Hhi : ∀ i, ((L2064Cq i).toQ : ℝ) ≤ ((L2064Hi i).toQ : ℝ) := by
  intro i
  have h : (L2064Cq i).toQ ≤ (L2064Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2064Hwlo : ∀ i, ((L2064Cq i).toQ : ℝ) - ((L2064Lo i).toQ : ℝ) ≤ ((L2064Wq i).toQ : ℝ) := by
  intro i
  have h : (L2064Cq i).toQ - (L2064Lo i).toQ ≤ (L2064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2064Hwhi : ∀ i, ((L2064Hi i).toQ : ℝ) - ((L2064Cq i).toQ : ℝ) ≤ ((L2064Wq i).toQ : ℝ) := by
  intro i
  have h : (L2064Hi i).toQ - (L2064Cq i).toQ ≤ (L2064Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2064Ctx : NLCtx L2064Cert :=
  mkCtx L2064Cert L2064Hlo L2064Hhi L2064Hwlo L2064Hwhi

/-- **The packed terminal accepts `L2064`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2064Term : pCheckTerm L2064W L2064Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2064TermPos : ∀ x ∈ L2064Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2064Ctx) L2064W_le L2064W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2064Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2064Shape pshapes_len)
    L2064Shape hpos hfoldPS L2064Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2064Bank {x : Fin 6 → ℝ} (hx : x ∈ L2064Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2064TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2065 -/

def L2065Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2065Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2065Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2065Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2065Cert : NLICert6 := mkRad2Cert L2065Lo L2065Hi L2065Cq L2065Wq

def L2065W : Fin 6 → PInt := rad2W L2065Cert

theorem L2065W_le : ∀ i, (L2065Cert.wq i).toQ ≤ (L2065W i).toQ := rad2W_le _

theorem L2065W_nonneg : ∀ i, 0 ≤ (L2065Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2065Wq i).toQ := by fin_cases i <;> norm_num [L2065Wq, QR.toQ]
  exact h

theorem L2065Shape : L2065Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2065Hlo : ∀ i, ((L2065Lo i).toQ : ℝ) ≤ ((L2065Cq i).toQ : ℝ) := by
  intro i
  have h : (L2065Lo i).toQ ≤ (L2065Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2065Hhi : ∀ i, ((L2065Cq i).toQ : ℝ) ≤ ((L2065Hi i).toQ : ℝ) := by
  intro i
  have h : (L2065Cq i).toQ ≤ (L2065Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2065Hwlo : ∀ i, ((L2065Cq i).toQ : ℝ) - ((L2065Lo i).toQ : ℝ) ≤ ((L2065Wq i).toQ : ℝ) := by
  intro i
  have h : (L2065Cq i).toQ - (L2065Lo i).toQ ≤ (L2065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2065Hwhi : ∀ i, ((L2065Hi i).toQ : ℝ) - ((L2065Cq i).toQ : ℝ) ≤ ((L2065Wq i).toQ : ℝ) := by
  intro i
  have h : (L2065Hi i).toQ - (L2065Cq i).toQ ≤ (L2065Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2065Ctx : NLCtx L2065Cert :=
  mkCtx L2065Cert L2065Hlo L2065Hhi L2065Hwlo L2065Hwhi

/-- **The packed terminal accepts `L2065`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2065Term : pCheckTerm L2065W L2065Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2065TermPos : ∀ x ∈ L2065Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2065Ctx) L2065W_le L2065W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2065Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2065Shape pshapes_len)
    L2065Shape hpos hfoldPS L2065Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2065Bank {x : Fin 6 → ℝ} (hx : x ∈ L2065Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2065TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2066 -/

def L2066Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2066Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2066Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2066Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2066Cert : NLICert6 := mkRad2Cert L2066Lo L2066Hi L2066Cq L2066Wq

def L2066W : Fin 6 → PInt := rad2W L2066Cert

theorem L2066W_le : ∀ i, (L2066Cert.wq i).toQ ≤ (L2066W i).toQ := rad2W_le _

theorem L2066W_nonneg : ∀ i, 0 ≤ (L2066Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2066Wq i).toQ := by fin_cases i <;> norm_num [L2066Wq, QR.toQ]
  exact h

theorem L2066Shape : L2066Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2066Hlo : ∀ i, ((L2066Lo i).toQ : ℝ) ≤ ((L2066Cq i).toQ : ℝ) := by
  intro i
  have h : (L2066Lo i).toQ ≤ (L2066Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2066Hhi : ∀ i, ((L2066Cq i).toQ : ℝ) ≤ ((L2066Hi i).toQ : ℝ) := by
  intro i
  have h : (L2066Cq i).toQ ≤ (L2066Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2066Hwlo : ∀ i, ((L2066Cq i).toQ : ℝ) - ((L2066Lo i).toQ : ℝ) ≤ ((L2066Wq i).toQ : ℝ) := by
  intro i
  have h : (L2066Cq i).toQ - (L2066Lo i).toQ ≤ (L2066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2066Hwhi : ∀ i, ((L2066Hi i).toQ : ℝ) - ((L2066Cq i).toQ : ℝ) ≤ ((L2066Wq i).toQ : ℝ) := by
  intro i
  have h : (L2066Hi i).toQ - (L2066Cq i).toQ ≤ (L2066Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2066Ctx : NLCtx L2066Cert :=
  mkCtx L2066Cert L2066Hlo L2066Hhi L2066Hwlo L2066Hwhi

/-- **The packed terminal accepts `L2066`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2066Term : pCheckTerm L2066W L2066Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2066TermPos : ∀ x ∈ L2066Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2066Ctx) L2066W_le L2066W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2066Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2066Shape pshapes_len)
    L2066Shape hpos hfoldPS L2066Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2066Bank {x : Fin 6 → ℝ} (hx : x ∈ L2066Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2066TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2067 -/

def L2067Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2067Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2067Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2067Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2067Cert : NLICert6 := mkRad2Cert L2067Lo L2067Hi L2067Cq L2067Wq

def L2067W : Fin 6 → PInt := rad2W L2067Cert

theorem L2067W_le : ∀ i, (L2067Cert.wq i).toQ ≤ (L2067W i).toQ := rad2W_le _

theorem L2067W_nonneg : ∀ i, 0 ≤ (L2067Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2067Wq i).toQ := by fin_cases i <;> norm_num [L2067Wq, QR.toQ]
  exact h

theorem L2067Shape : L2067Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2067Hlo : ∀ i, ((L2067Lo i).toQ : ℝ) ≤ ((L2067Cq i).toQ : ℝ) := by
  intro i
  have h : (L2067Lo i).toQ ≤ (L2067Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2067Hhi : ∀ i, ((L2067Cq i).toQ : ℝ) ≤ ((L2067Hi i).toQ : ℝ) := by
  intro i
  have h : (L2067Cq i).toQ ≤ (L2067Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2067Hwlo : ∀ i, ((L2067Cq i).toQ : ℝ) - ((L2067Lo i).toQ : ℝ) ≤ ((L2067Wq i).toQ : ℝ) := by
  intro i
  have h : (L2067Cq i).toQ - (L2067Lo i).toQ ≤ (L2067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2067Hwhi : ∀ i, ((L2067Hi i).toQ : ℝ) - ((L2067Cq i).toQ : ℝ) ≤ ((L2067Wq i).toQ : ℝ) := by
  intro i
  have h : (L2067Hi i).toQ - (L2067Cq i).toQ ≤ (L2067Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2067Ctx : NLCtx L2067Cert :=
  mkCtx L2067Cert L2067Hlo L2067Hhi L2067Hwlo L2067Hwhi

/-- **The packed terminal accepts `L2067`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2067Term : pCheckTerm L2067W L2067Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2067TermPos : ∀ x ∈ L2067Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2067Ctx) L2067W_le L2067W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2067Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2067Shape pshapes_len)
    L2067Shape hpos hfoldPS L2067Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2067Bank {x : Fin 6 → ℝ} (hx : x ∈ L2067Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2067TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2068 -/

def L2068Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2068Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2068Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2068Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2068Cert : NLICert6 := mkRad2Cert L2068Lo L2068Hi L2068Cq L2068Wq

def L2068W : Fin 6 → PInt := rad2W L2068Cert

theorem L2068W_le : ∀ i, (L2068Cert.wq i).toQ ≤ (L2068W i).toQ := rad2W_le _

theorem L2068W_nonneg : ∀ i, 0 ≤ (L2068Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2068Wq i).toQ := by fin_cases i <;> norm_num [L2068Wq, QR.toQ]
  exact h

theorem L2068Shape : L2068Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2068Hlo : ∀ i, ((L2068Lo i).toQ : ℝ) ≤ ((L2068Cq i).toQ : ℝ) := by
  intro i
  have h : (L2068Lo i).toQ ≤ (L2068Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2068Hhi : ∀ i, ((L2068Cq i).toQ : ℝ) ≤ ((L2068Hi i).toQ : ℝ) := by
  intro i
  have h : (L2068Cq i).toQ ≤ (L2068Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2068Hwlo : ∀ i, ((L2068Cq i).toQ : ℝ) - ((L2068Lo i).toQ : ℝ) ≤ ((L2068Wq i).toQ : ℝ) := by
  intro i
  have h : (L2068Cq i).toQ - (L2068Lo i).toQ ≤ (L2068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2068Hwhi : ∀ i, ((L2068Hi i).toQ : ℝ) - ((L2068Cq i).toQ : ℝ) ≤ ((L2068Wq i).toQ : ℝ) := by
  intro i
  have h : (L2068Hi i).toQ - (L2068Cq i).toQ ≤ (L2068Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2068Ctx : NLCtx L2068Cert :=
  mkCtx L2068Cert L2068Hlo L2068Hhi L2068Hwlo L2068Hwhi

/-- **The packed terminal accepts `L2068`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2068Term : pCheckTerm L2068W L2068Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2068TermPos : ∀ x ∈ L2068Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2068Ctx) L2068W_le L2068W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2068Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2068Shape pshapes_len)
    L2068Shape hpos hfoldPS L2068Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2068Bank {x : Fin 6 → ℝ} (hx : x ∈ L2068Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2068TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2069 -/

def L2069Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2069Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2069Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2069Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2069Cert : NLICert6 := mkRad2Cert L2069Lo L2069Hi L2069Cq L2069Wq

def L2069W : Fin 6 → PInt := rad2W L2069Cert

theorem L2069W_le : ∀ i, (L2069Cert.wq i).toQ ≤ (L2069W i).toQ := rad2W_le _

theorem L2069W_nonneg : ∀ i, 0 ≤ (L2069Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2069Wq i).toQ := by fin_cases i <;> norm_num [L2069Wq, QR.toQ]
  exact h

theorem L2069Shape : L2069Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2069Hlo : ∀ i, ((L2069Lo i).toQ : ℝ) ≤ ((L2069Cq i).toQ : ℝ) := by
  intro i
  have h : (L2069Lo i).toQ ≤ (L2069Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2069Hhi : ∀ i, ((L2069Cq i).toQ : ℝ) ≤ ((L2069Hi i).toQ : ℝ) := by
  intro i
  have h : (L2069Cq i).toQ ≤ (L2069Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2069Hwlo : ∀ i, ((L2069Cq i).toQ : ℝ) - ((L2069Lo i).toQ : ℝ) ≤ ((L2069Wq i).toQ : ℝ) := by
  intro i
  have h : (L2069Cq i).toQ - (L2069Lo i).toQ ≤ (L2069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2069Hwhi : ∀ i, ((L2069Hi i).toQ : ℝ) - ((L2069Cq i).toQ : ℝ) ≤ ((L2069Wq i).toQ : ℝ) := by
  intro i
  have h : (L2069Hi i).toQ - (L2069Cq i).toQ ≤ (L2069Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2069Ctx : NLCtx L2069Cert :=
  mkCtx L2069Cert L2069Hlo L2069Hhi L2069Hwlo L2069Hwhi

/-- **The packed terminal accepts `L2069`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2069Term : pCheckTerm L2069W L2069Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2069TermPos : ∀ x ∈ L2069Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2069Ctx) L2069W_le L2069W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2069Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2069Shape pshapes_len)
    L2069Shape hpos hfoldPS L2069Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2069Bank {x : Fin 6 → ℝ} (hx : x ∈ L2069Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2069TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2070 -/

def L2070Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2070Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2070Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2070Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2070Cert : NLICert6 := mkRad2Cert L2070Lo L2070Hi L2070Cq L2070Wq

def L2070W : Fin 6 → PInt := rad2W L2070Cert

theorem L2070W_le : ∀ i, (L2070Cert.wq i).toQ ≤ (L2070W i).toQ := rad2W_le _

theorem L2070W_nonneg : ∀ i, 0 ≤ (L2070Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2070Wq i).toQ := by fin_cases i <;> norm_num [L2070Wq, QR.toQ]
  exact h

theorem L2070Shape : L2070Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2070Hlo : ∀ i, ((L2070Lo i).toQ : ℝ) ≤ ((L2070Cq i).toQ : ℝ) := by
  intro i
  have h : (L2070Lo i).toQ ≤ (L2070Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2070Hhi : ∀ i, ((L2070Cq i).toQ : ℝ) ≤ ((L2070Hi i).toQ : ℝ) := by
  intro i
  have h : (L2070Cq i).toQ ≤ (L2070Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2070Hwlo : ∀ i, ((L2070Cq i).toQ : ℝ) - ((L2070Lo i).toQ : ℝ) ≤ ((L2070Wq i).toQ : ℝ) := by
  intro i
  have h : (L2070Cq i).toQ - (L2070Lo i).toQ ≤ (L2070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2070Hwhi : ∀ i, ((L2070Hi i).toQ : ℝ) - ((L2070Cq i).toQ : ℝ) ≤ ((L2070Wq i).toQ : ℝ) := by
  intro i
  have h : (L2070Hi i).toQ - (L2070Cq i).toQ ≤ (L2070Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2070Ctx : NLCtx L2070Cert :=
  mkCtx L2070Cert L2070Hlo L2070Hhi L2070Hwlo L2070Hwhi

/-- **The packed terminal accepts `L2070`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2070Term : pCheckTerm L2070W L2070Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2070TermPos : ∀ x ∈ L2070Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2070Ctx) L2070W_le L2070W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2070Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2070Shape pshapes_len)
    L2070Shape hpos hfoldPS L2070Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2070Bank {x : Fin 6 → ℝ} (hx : x ∈ L2070Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2070TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2071 -/

def L2071Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2071Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2071Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2071Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2071Cert : NLICert6 := mkRad2Cert L2071Lo L2071Hi L2071Cq L2071Wq

def L2071W : Fin 6 → PInt := rad2W L2071Cert

theorem L2071W_le : ∀ i, (L2071Cert.wq i).toQ ≤ (L2071W i).toQ := rad2W_le _

theorem L2071W_nonneg : ∀ i, 0 ≤ (L2071Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2071Wq i).toQ := by fin_cases i <;> norm_num [L2071Wq, QR.toQ]
  exact h

theorem L2071Shape : L2071Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2071Hlo : ∀ i, ((L2071Lo i).toQ : ℝ) ≤ ((L2071Cq i).toQ : ℝ) := by
  intro i
  have h : (L2071Lo i).toQ ≤ (L2071Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2071Hhi : ∀ i, ((L2071Cq i).toQ : ℝ) ≤ ((L2071Hi i).toQ : ℝ) := by
  intro i
  have h : (L2071Cq i).toQ ≤ (L2071Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2071Hwlo : ∀ i, ((L2071Cq i).toQ : ℝ) - ((L2071Lo i).toQ : ℝ) ≤ ((L2071Wq i).toQ : ℝ) := by
  intro i
  have h : (L2071Cq i).toQ - (L2071Lo i).toQ ≤ (L2071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2071Hwhi : ∀ i, ((L2071Hi i).toQ : ℝ) - ((L2071Cq i).toQ : ℝ) ≤ ((L2071Wq i).toQ : ℝ) := by
  intro i
  have h : (L2071Hi i).toQ - (L2071Cq i).toQ ≤ (L2071Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2071Ctx : NLCtx L2071Cert :=
  mkCtx L2071Cert L2071Hlo L2071Hhi L2071Hwlo L2071Hwhi

/-- **The packed terminal accepts `L2071`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2071Term : pCheckTerm L2071W L2071Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2071TermPos : ∀ x ∈ L2071Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2071Ctx) L2071W_le L2071W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2071Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2071Shape pshapes_len)
    L2071Shape hpos hfoldPS L2071Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2071Bank {x : Fin 6 → ℝ} (hx : x ∈ L2071Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2071TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2072 -/

def L2072Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2072Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2072Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2072Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2072Cert : NLICert6 := mkRad2Cert L2072Lo L2072Hi L2072Cq L2072Wq

def L2072W : Fin 6 → PInt := rad2W L2072Cert

theorem L2072W_le : ∀ i, (L2072Cert.wq i).toQ ≤ (L2072W i).toQ := rad2W_le _

theorem L2072W_nonneg : ∀ i, 0 ≤ (L2072Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2072Wq i).toQ := by fin_cases i <;> norm_num [L2072Wq, QR.toQ]
  exact h

theorem L2072Shape : L2072Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2072Hlo : ∀ i, ((L2072Lo i).toQ : ℝ) ≤ ((L2072Cq i).toQ : ℝ) := by
  intro i
  have h : (L2072Lo i).toQ ≤ (L2072Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2072Hhi : ∀ i, ((L2072Cq i).toQ : ℝ) ≤ ((L2072Hi i).toQ : ℝ) := by
  intro i
  have h : (L2072Cq i).toQ ≤ (L2072Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2072Hwlo : ∀ i, ((L2072Cq i).toQ : ℝ) - ((L2072Lo i).toQ : ℝ) ≤ ((L2072Wq i).toQ : ℝ) := by
  intro i
  have h : (L2072Cq i).toQ - (L2072Lo i).toQ ≤ (L2072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2072Hwhi : ∀ i, ((L2072Hi i).toQ : ℝ) - ((L2072Cq i).toQ : ℝ) ≤ ((L2072Wq i).toQ : ℝ) := by
  intro i
  have h : (L2072Hi i).toQ - (L2072Cq i).toQ ≤ (L2072Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2072Ctx : NLCtx L2072Cert :=
  mkCtx L2072Cert L2072Hlo L2072Hhi L2072Hwlo L2072Hwhi

/-- **The packed terminal accepts `L2072`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2072Term : pCheckTerm L2072W L2072Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2072TermPos : ∀ x ∈ L2072Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2072Ctx) L2072W_le L2072W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2072Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2072Shape pshapes_len)
    L2072Shape hpos hfoldPS L2072Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2072Bank {x : Fin 6 → ℝ} (hx : x ∈ L2072Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2072TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2073 -/

def L2073Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2073Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2073Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2073Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2073Cert : NLICert6 := mkRad2Cert L2073Lo L2073Hi L2073Cq L2073Wq

def L2073W : Fin 6 → PInt := rad2W L2073Cert

theorem L2073W_le : ∀ i, (L2073Cert.wq i).toQ ≤ (L2073W i).toQ := rad2W_le _

theorem L2073W_nonneg : ∀ i, 0 ≤ (L2073Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2073Wq i).toQ := by fin_cases i <;> norm_num [L2073Wq, QR.toQ]
  exact h

theorem L2073Shape : L2073Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2073Hlo : ∀ i, ((L2073Lo i).toQ : ℝ) ≤ ((L2073Cq i).toQ : ℝ) := by
  intro i
  have h : (L2073Lo i).toQ ≤ (L2073Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2073Hhi : ∀ i, ((L2073Cq i).toQ : ℝ) ≤ ((L2073Hi i).toQ : ℝ) := by
  intro i
  have h : (L2073Cq i).toQ ≤ (L2073Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2073Hwlo : ∀ i, ((L2073Cq i).toQ : ℝ) - ((L2073Lo i).toQ : ℝ) ≤ ((L2073Wq i).toQ : ℝ) := by
  intro i
  have h : (L2073Cq i).toQ - (L2073Lo i).toQ ≤ (L2073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2073Hwhi : ∀ i, ((L2073Hi i).toQ : ℝ) - ((L2073Cq i).toQ : ℝ) ≤ ((L2073Wq i).toQ : ℝ) := by
  intro i
  have h : (L2073Hi i).toQ - (L2073Cq i).toQ ≤ (L2073Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2073Ctx : NLCtx L2073Cert :=
  mkCtx L2073Cert L2073Hlo L2073Hhi L2073Hwlo L2073Hwhi

/-- **The packed terminal accepts `L2073`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2073Term : pCheckTerm L2073W L2073Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2073TermPos : ∀ x ∈ L2073Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2073Ctx) L2073W_le L2073W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2073Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2073Shape pshapes_len)
    L2073Shape hpos hfoldPS L2073Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2073Bank {x : Fin 6 → ℝ} (hx : x ∈ L2073Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2073TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2074 -/

def L2074Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2074Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2074Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2074Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2074Cert : NLICert6 := mkRad2Cert L2074Lo L2074Hi L2074Cq L2074Wq

def L2074W : Fin 6 → PInt := rad2W L2074Cert

theorem L2074W_le : ∀ i, (L2074Cert.wq i).toQ ≤ (L2074W i).toQ := rad2W_le _

theorem L2074W_nonneg : ∀ i, 0 ≤ (L2074Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2074Wq i).toQ := by fin_cases i <;> norm_num [L2074Wq, QR.toQ]
  exact h

theorem L2074Shape : L2074Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2074Hlo : ∀ i, ((L2074Lo i).toQ : ℝ) ≤ ((L2074Cq i).toQ : ℝ) := by
  intro i
  have h : (L2074Lo i).toQ ≤ (L2074Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2074Hhi : ∀ i, ((L2074Cq i).toQ : ℝ) ≤ ((L2074Hi i).toQ : ℝ) := by
  intro i
  have h : (L2074Cq i).toQ ≤ (L2074Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2074Hwlo : ∀ i, ((L2074Cq i).toQ : ℝ) - ((L2074Lo i).toQ : ℝ) ≤ ((L2074Wq i).toQ : ℝ) := by
  intro i
  have h : (L2074Cq i).toQ - (L2074Lo i).toQ ≤ (L2074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2074Hwhi : ∀ i, ((L2074Hi i).toQ : ℝ) - ((L2074Cq i).toQ : ℝ) ≤ ((L2074Wq i).toQ : ℝ) := by
  intro i
  have h : (L2074Hi i).toQ - (L2074Cq i).toQ ≤ (L2074Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2074Ctx : NLCtx L2074Cert :=
  mkCtx L2074Cert L2074Hlo L2074Hhi L2074Hwlo L2074Hwhi

/-- **The packed terminal accepts `L2074`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2074Term : pCheckTerm L2074W L2074Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2074TermPos : ∀ x ∈ L2074Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2074Ctx) L2074W_le L2074W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2074Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2074Shape pshapes_len)
    L2074Shape hpos hfoldPS L2074Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2074Bank {x : Fin 6 → ℝ} (hx : x ∈ L2074Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2074TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2075 -/

def L2075Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2075Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2075Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2075Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2075Cert : NLICert6 := mkRad2Cert L2075Lo L2075Hi L2075Cq L2075Wq

def L2075W : Fin 6 → PInt := rad2W L2075Cert

theorem L2075W_le : ∀ i, (L2075Cert.wq i).toQ ≤ (L2075W i).toQ := rad2W_le _

theorem L2075W_nonneg : ∀ i, 0 ≤ (L2075Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2075Wq i).toQ := by fin_cases i <;> norm_num [L2075Wq, QR.toQ]
  exact h

theorem L2075Shape : L2075Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2075Hlo : ∀ i, ((L2075Lo i).toQ : ℝ) ≤ ((L2075Cq i).toQ : ℝ) := by
  intro i
  have h : (L2075Lo i).toQ ≤ (L2075Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2075Hhi : ∀ i, ((L2075Cq i).toQ : ℝ) ≤ ((L2075Hi i).toQ : ℝ) := by
  intro i
  have h : (L2075Cq i).toQ ≤ (L2075Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2075Hwlo : ∀ i, ((L2075Cq i).toQ : ℝ) - ((L2075Lo i).toQ : ℝ) ≤ ((L2075Wq i).toQ : ℝ) := by
  intro i
  have h : (L2075Cq i).toQ - (L2075Lo i).toQ ≤ (L2075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2075Hwhi : ∀ i, ((L2075Hi i).toQ : ℝ) - ((L2075Cq i).toQ : ℝ) ≤ ((L2075Wq i).toQ : ℝ) := by
  intro i
  have h : (L2075Hi i).toQ - (L2075Cq i).toQ ≤ (L2075Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2075Ctx : NLCtx L2075Cert :=
  mkCtx L2075Cert L2075Hlo L2075Hhi L2075Hwlo L2075Hwhi

/-- **The packed terminal accepts `L2075`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2075Term : pCheckTerm L2075W L2075Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2075TermPos : ∀ x ∈ L2075Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2075Ctx) L2075W_le L2075W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2075Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2075Shape pshapes_len)
    L2075Shape hpos hfoldPS L2075Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2075Bank {x : Fin 6 → ℝ} (hx : x ∈ L2075Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2075TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2076 -/

def L2076Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2076Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2076Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2076Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2076Cert : NLICert6 := mkRad2Cert L2076Lo L2076Hi L2076Cq L2076Wq

def L2076W : Fin 6 → PInt := rad2W L2076Cert

theorem L2076W_le : ∀ i, (L2076Cert.wq i).toQ ≤ (L2076W i).toQ := rad2W_le _

theorem L2076W_nonneg : ∀ i, 0 ≤ (L2076Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2076Wq i).toQ := by fin_cases i <;> norm_num [L2076Wq, QR.toQ]
  exact h

theorem L2076Shape : L2076Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2076Hlo : ∀ i, ((L2076Lo i).toQ : ℝ) ≤ ((L2076Cq i).toQ : ℝ) := by
  intro i
  have h : (L2076Lo i).toQ ≤ (L2076Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2076Hhi : ∀ i, ((L2076Cq i).toQ : ℝ) ≤ ((L2076Hi i).toQ : ℝ) := by
  intro i
  have h : (L2076Cq i).toQ ≤ (L2076Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2076Hwlo : ∀ i, ((L2076Cq i).toQ : ℝ) - ((L2076Lo i).toQ : ℝ) ≤ ((L2076Wq i).toQ : ℝ) := by
  intro i
  have h : (L2076Cq i).toQ - (L2076Lo i).toQ ≤ (L2076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2076Hwhi : ∀ i, ((L2076Hi i).toQ : ℝ) - ((L2076Cq i).toQ : ℝ) ≤ ((L2076Wq i).toQ : ℝ) := by
  intro i
  have h : (L2076Hi i).toQ - (L2076Cq i).toQ ≤ (L2076Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2076Ctx : NLCtx L2076Cert :=
  mkCtx L2076Cert L2076Hlo L2076Hhi L2076Hwlo L2076Hwhi

/-- **The packed terminal accepts `L2076`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2076Term : pCheckTerm L2076W L2076Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2076TermPos : ∀ x ∈ L2076Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2076Ctx) L2076W_le L2076W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2076Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2076Shape pshapes_len)
    L2076Shape hpos hfoldPS L2076Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2076Bank {x : Fin 6 → ℝ} (hx : x ∈ L2076Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2076TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2077 -/

def L2077Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2077Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2077Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2077Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2077Cert : NLICert6 := mkRad2Cert L2077Lo L2077Hi L2077Cq L2077Wq

def L2077W : Fin 6 → PInt := rad2W L2077Cert

theorem L2077W_le : ∀ i, (L2077Cert.wq i).toQ ≤ (L2077W i).toQ := rad2W_le _

theorem L2077W_nonneg : ∀ i, 0 ≤ (L2077Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2077Wq i).toQ := by fin_cases i <;> norm_num [L2077Wq, QR.toQ]
  exact h

theorem L2077Shape : L2077Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2077Hlo : ∀ i, ((L2077Lo i).toQ : ℝ) ≤ ((L2077Cq i).toQ : ℝ) := by
  intro i
  have h : (L2077Lo i).toQ ≤ (L2077Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2077Hhi : ∀ i, ((L2077Cq i).toQ : ℝ) ≤ ((L2077Hi i).toQ : ℝ) := by
  intro i
  have h : (L2077Cq i).toQ ≤ (L2077Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2077Hwlo : ∀ i, ((L2077Cq i).toQ : ℝ) - ((L2077Lo i).toQ : ℝ) ≤ ((L2077Wq i).toQ : ℝ) := by
  intro i
  have h : (L2077Cq i).toQ - (L2077Lo i).toQ ≤ (L2077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2077Hwhi : ∀ i, ((L2077Hi i).toQ : ℝ) - ((L2077Cq i).toQ : ℝ) ≤ ((L2077Wq i).toQ : ℝ) := by
  intro i
  have h : (L2077Hi i).toQ - (L2077Cq i).toQ ≤ (L2077Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2077Ctx : NLCtx L2077Cert :=
  mkCtx L2077Cert L2077Hlo L2077Hhi L2077Hwlo L2077Hwhi

/-- **The packed terminal accepts `L2077`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2077Term : pCheckTerm L2077W L2077Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2077TermPos : ∀ x ∈ L2077Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2077Ctx) L2077W_le L2077W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2077Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2077Shape pshapes_len)
    L2077Shape hpos hfoldPS L2077Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2077Bank {x : Fin 6 → ℝ} (hx : x ∈ L2077Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2077TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2078 -/

def L2078Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2078Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2078Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2078Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2078Cert : NLICert6 := mkRad2Cert L2078Lo L2078Hi L2078Cq L2078Wq

def L2078W : Fin 6 → PInt := rad2W L2078Cert

theorem L2078W_le : ∀ i, (L2078Cert.wq i).toQ ≤ (L2078W i).toQ := rad2W_le _

theorem L2078W_nonneg : ∀ i, 0 ≤ (L2078Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2078Wq i).toQ := by fin_cases i <;> norm_num [L2078Wq, QR.toQ]
  exact h

theorem L2078Shape : L2078Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2078Hlo : ∀ i, ((L2078Lo i).toQ : ℝ) ≤ ((L2078Cq i).toQ : ℝ) := by
  intro i
  have h : (L2078Lo i).toQ ≤ (L2078Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2078Hhi : ∀ i, ((L2078Cq i).toQ : ℝ) ≤ ((L2078Hi i).toQ : ℝ) := by
  intro i
  have h : (L2078Cq i).toQ ≤ (L2078Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2078Hwlo : ∀ i, ((L2078Cq i).toQ : ℝ) - ((L2078Lo i).toQ : ℝ) ≤ ((L2078Wq i).toQ : ℝ) := by
  intro i
  have h : (L2078Cq i).toQ - (L2078Lo i).toQ ≤ (L2078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2078Hwhi : ∀ i, ((L2078Hi i).toQ : ℝ) - ((L2078Cq i).toQ : ℝ) ≤ ((L2078Wq i).toQ : ℝ) := by
  intro i
  have h : (L2078Hi i).toQ - (L2078Cq i).toQ ≤ (L2078Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2078Ctx : NLCtx L2078Cert :=
  mkCtx L2078Cert L2078Hlo L2078Hhi L2078Hwlo L2078Hwhi

/-- **The packed terminal accepts `L2078`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2078Term : pCheckTerm L2078W L2078Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2078TermPos : ∀ x ∈ L2078Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2078Ctx) L2078W_le L2078W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2078Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2078Shape pshapes_len)
    L2078Shape hpos hfoldPS L2078Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2078Bank {x : Fin 6 → ℝ} (hx : x ∈ L2078Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2078TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2079 -/

def L2079Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2079Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2079Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2079Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2079Cert : NLICert6 := mkRad2Cert L2079Lo L2079Hi L2079Cq L2079Wq

def L2079W : Fin 6 → PInt := rad2W L2079Cert

theorem L2079W_le : ∀ i, (L2079Cert.wq i).toQ ≤ (L2079W i).toQ := rad2W_le _

theorem L2079W_nonneg : ∀ i, 0 ≤ (L2079Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2079Wq i).toQ := by fin_cases i <;> norm_num [L2079Wq, QR.toQ]
  exact h

theorem L2079Shape : L2079Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2079Hlo : ∀ i, ((L2079Lo i).toQ : ℝ) ≤ ((L2079Cq i).toQ : ℝ) := by
  intro i
  have h : (L2079Lo i).toQ ≤ (L2079Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2079Hhi : ∀ i, ((L2079Cq i).toQ : ℝ) ≤ ((L2079Hi i).toQ : ℝ) := by
  intro i
  have h : (L2079Cq i).toQ ≤ (L2079Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2079Hwlo : ∀ i, ((L2079Cq i).toQ : ℝ) - ((L2079Lo i).toQ : ℝ) ≤ ((L2079Wq i).toQ : ℝ) := by
  intro i
  have h : (L2079Cq i).toQ - (L2079Lo i).toQ ≤ (L2079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2079Hwhi : ∀ i, ((L2079Hi i).toQ : ℝ) - ((L2079Cq i).toQ : ℝ) ≤ ((L2079Wq i).toQ : ℝ) := by
  intro i
  have h : (L2079Hi i).toQ - (L2079Cq i).toQ ≤ (L2079Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2079Ctx : NLCtx L2079Cert :=
  mkCtx L2079Cert L2079Hlo L2079Hhi L2079Hwlo L2079Hwhi

/-- **The packed terminal accepts `L2079`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2079Term : pCheckTerm L2079W L2079Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2079TermPos : ∀ x ∈ L2079Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2079Ctx) L2079W_le L2079W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2079Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2079Shape pshapes_len)
    L2079Shape hpos hfoldPS L2079Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2079Bank {x : Fin 6 → ℝ} (hx : x ∈ L2079Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2079TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
