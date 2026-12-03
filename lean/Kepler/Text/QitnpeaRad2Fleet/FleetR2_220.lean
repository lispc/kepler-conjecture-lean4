/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_220 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L3520 -/

def L3520Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3520Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3520Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3520Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3520Cert : NLICert6 := mkRad2Cert L3520Lo L3520Hi L3520Cq L3520Wq

def L3520W : Fin 6 → PInt := rad2W L3520Cert

theorem L3520W_le : ∀ i, (L3520Cert.wq i).toQ ≤ (L3520W i).toQ := rad2W_le _

theorem L3520W_nonneg : ∀ i, 0 ≤ (L3520Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3520Wq i).toQ := by fin_cases i <;> norm_num [L3520Wq, QR.toQ]
  exact h

theorem L3520Shape : L3520Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3520Hlo : ∀ i, ((L3520Lo i).toQ : ℝ) ≤ ((L3520Cq i).toQ : ℝ) := by
  intro i
  have h : (L3520Lo i).toQ ≤ (L3520Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3520Hhi : ∀ i, ((L3520Cq i).toQ : ℝ) ≤ ((L3520Hi i).toQ : ℝ) := by
  intro i
  have h : (L3520Cq i).toQ ≤ (L3520Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3520Hwlo : ∀ i, ((L3520Cq i).toQ : ℝ) - ((L3520Lo i).toQ : ℝ) ≤ ((L3520Wq i).toQ : ℝ) := by
  intro i
  have h : (L3520Cq i).toQ - (L3520Lo i).toQ ≤ (L3520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3520Hwhi : ∀ i, ((L3520Hi i).toQ : ℝ) - ((L3520Cq i).toQ : ℝ) ≤ ((L3520Wq i).toQ : ℝ) := by
  intro i
  have h : (L3520Hi i).toQ - (L3520Cq i).toQ ≤ (L3520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3520Ctx : NLCtx L3520Cert :=
  mkCtx L3520Cert L3520Hlo L3520Hhi L3520Hwlo L3520Hwhi

/-- **The packed terminal accepts `L3520`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3520Term : pCheckTerm L3520W L3520Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3520TermPos : ∀ x ∈ L3520Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3520Ctx) L3520W_le L3520W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3520Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3520Shape pshapes_len)
    L3520Shape hpos hfoldPS L3520Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3520Bank {x : Fin 6 → ℝ} (hx : x ∈ L3520Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3520TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3521 -/

def L3521Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3521Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3521Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3521Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3521Cert : NLICert6 := mkRad2Cert L3521Lo L3521Hi L3521Cq L3521Wq

def L3521W : Fin 6 → PInt := rad2W L3521Cert

theorem L3521W_le : ∀ i, (L3521Cert.wq i).toQ ≤ (L3521W i).toQ := rad2W_le _

theorem L3521W_nonneg : ∀ i, 0 ≤ (L3521Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3521Wq i).toQ := by fin_cases i <;> norm_num [L3521Wq, QR.toQ]
  exact h

theorem L3521Shape : L3521Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3521Hlo : ∀ i, ((L3521Lo i).toQ : ℝ) ≤ ((L3521Cq i).toQ : ℝ) := by
  intro i
  have h : (L3521Lo i).toQ ≤ (L3521Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3521Hhi : ∀ i, ((L3521Cq i).toQ : ℝ) ≤ ((L3521Hi i).toQ : ℝ) := by
  intro i
  have h : (L3521Cq i).toQ ≤ (L3521Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3521Hwlo : ∀ i, ((L3521Cq i).toQ : ℝ) - ((L3521Lo i).toQ : ℝ) ≤ ((L3521Wq i).toQ : ℝ) := by
  intro i
  have h : (L3521Cq i).toQ - (L3521Lo i).toQ ≤ (L3521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3521Hwhi : ∀ i, ((L3521Hi i).toQ : ℝ) - ((L3521Cq i).toQ : ℝ) ≤ ((L3521Wq i).toQ : ℝ) := by
  intro i
  have h : (L3521Hi i).toQ - (L3521Cq i).toQ ≤ (L3521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3521Ctx : NLCtx L3521Cert :=
  mkCtx L3521Cert L3521Hlo L3521Hhi L3521Hwlo L3521Hwhi

/-- **The packed terminal accepts `L3521`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3521Term : pCheckTerm L3521W L3521Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3521TermPos : ∀ x ∈ L3521Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3521Ctx) L3521W_le L3521W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3521Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3521Shape pshapes_len)
    L3521Shape hpos hfoldPS L3521Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3521Bank {x : Fin 6 → ℝ} (hx : x ∈ L3521Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3521TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3522 -/

def L3522Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3522Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3522Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3522Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3522Cert : NLICert6 := mkRad2Cert L3522Lo L3522Hi L3522Cq L3522Wq

def L3522W : Fin 6 → PInt := rad2W L3522Cert

theorem L3522W_le : ∀ i, (L3522Cert.wq i).toQ ≤ (L3522W i).toQ := rad2W_le _

theorem L3522W_nonneg : ∀ i, 0 ≤ (L3522Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3522Wq i).toQ := by fin_cases i <;> norm_num [L3522Wq, QR.toQ]
  exact h

theorem L3522Shape : L3522Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3522Hlo : ∀ i, ((L3522Lo i).toQ : ℝ) ≤ ((L3522Cq i).toQ : ℝ) := by
  intro i
  have h : (L3522Lo i).toQ ≤ (L3522Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3522Hhi : ∀ i, ((L3522Cq i).toQ : ℝ) ≤ ((L3522Hi i).toQ : ℝ) := by
  intro i
  have h : (L3522Cq i).toQ ≤ (L3522Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3522Hwlo : ∀ i, ((L3522Cq i).toQ : ℝ) - ((L3522Lo i).toQ : ℝ) ≤ ((L3522Wq i).toQ : ℝ) := by
  intro i
  have h : (L3522Cq i).toQ - (L3522Lo i).toQ ≤ (L3522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3522Hwhi : ∀ i, ((L3522Hi i).toQ : ℝ) - ((L3522Cq i).toQ : ℝ) ≤ ((L3522Wq i).toQ : ℝ) := by
  intro i
  have h : (L3522Hi i).toQ - (L3522Cq i).toQ ≤ (L3522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3522Ctx : NLCtx L3522Cert :=
  mkCtx L3522Cert L3522Hlo L3522Hhi L3522Hwlo L3522Hwhi

/-- **The packed terminal accepts `L3522`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3522Term : pCheckTerm L3522W L3522Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3522TermPos : ∀ x ∈ L3522Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3522Ctx) L3522W_le L3522W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3522Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3522Shape pshapes_len)
    L3522Shape hpos hfoldPS L3522Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3522Bank {x : Fin 6 → ℝ} (hx : x ∈ L3522Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3522TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3523 -/

def L3523Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3523Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3523Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3523Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3523Cert : NLICert6 := mkRad2Cert L3523Lo L3523Hi L3523Cq L3523Wq

def L3523W : Fin 6 → PInt := rad2W L3523Cert

theorem L3523W_le : ∀ i, (L3523Cert.wq i).toQ ≤ (L3523W i).toQ := rad2W_le _

theorem L3523W_nonneg : ∀ i, 0 ≤ (L3523Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3523Wq i).toQ := by fin_cases i <;> norm_num [L3523Wq, QR.toQ]
  exact h

theorem L3523Shape : L3523Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3523Hlo : ∀ i, ((L3523Lo i).toQ : ℝ) ≤ ((L3523Cq i).toQ : ℝ) := by
  intro i
  have h : (L3523Lo i).toQ ≤ (L3523Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3523Hhi : ∀ i, ((L3523Cq i).toQ : ℝ) ≤ ((L3523Hi i).toQ : ℝ) := by
  intro i
  have h : (L3523Cq i).toQ ≤ (L3523Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3523Hwlo : ∀ i, ((L3523Cq i).toQ : ℝ) - ((L3523Lo i).toQ : ℝ) ≤ ((L3523Wq i).toQ : ℝ) := by
  intro i
  have h : (L3523Cq i).toQ - (L3523Lo i).toQ ≤ (L3523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3523Hwhi : ∀ i, ((L3523Hi i).toQ : ℝ) - ((L3523Cq i).toQ : ℝ) ≤ ((L3523Wq i).toQ : ℝ) := by
  intro i
  have h : (L3523Hi i).toQ - (L3523Cq i).toQ ≤ (L3523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3523Ctx : NLCtx L3523Cert :=
  mkCtx L3523Cert L3523Hlo L3523Hhi L3523Hwlo L3523Hwhi

/-- **The packed terminal accepts `L3523`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3523Term : pCheckTerm L3523W L3523Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3523TermPos : ∀ x ∈ L3523Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3523Ctx) L3523W_le L3523W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3523Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3523Shape pshapes_len)
    L3523Shape hpos hfoldPS L3523Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3523Bank {x : Fin 6 → ℝ} (hx : x ∈ L3523Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3523TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3524 -/

def L3524Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3524Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(58691 : Int), 24999⟩]
def L3524Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3524Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3524Cert : NLICert6 := mkRad2Cert L3524Lo L3524Hi L3524Cq L3524Wq

def L3524W : Fin 6 → PInt := rad2W L3524Cert

theorem L3524W_le : ∀ i, (L3524Cert.wq i).toQ ≤ (L3524W i).toQ := rad2W_le _

theorem L3524W_nonneg : ∀ i, 0 ≤ (L3524Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3524Wq i).toQ := by fin_cases i <;> norm_num [L3524Wq, QR.toQ]
  exact h

theorem L3524Shape : L3524Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3524Hlo : ∀ i, ((L3524Lo i).toQ : ℝ) ≤ ((L3524Cq i).toQ : ℝ) := by
  intro i
  have h : (L3524Lo i).toQ ≤ (L3524Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3524Hhi : ∀ i, ((L3524Cq i).toQ : ℝ) ≤ ((L3524Hi i).toQ : ℝ) := by
  intro i
  have h : (L3524Cq i).toQ ≤ (L3524Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3524Hwlo : ∀ i, ((L3524Cq i).toQ : ℝ) - ((L3524Lo i).toQ : ℝ) ≤ ((L3524Wq i).toQ : ℝ) := by
  intro i
  have h : (L3524Cq i).toQ - (L3524Lo i).toQ ≤ (L3524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3524Hwhi : ∀ i, ((L3524Hi i).toQ : ℝ) - ((L3524Cq i).toQ : ℝ) ≤ ((L3524Wq i).toQ : ℝ) := by
  intro i
  have h : (L3524Hi i).toQ - (L3524Cq i).toQ ≤ (L3524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3524Ctx : NLCtx L3524Cert :=
  mkCtx L3524Cert L3524Hlo L3524Hhi L3524Hwlo L3524Hwhi

/-- **The packed terminal accepts `L3524`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3524Term : pCheckTerm L3524W L3524Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3524TermPos : ∀ x ∈ L3524Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3524Ctx) L3524W_le L3524W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3524Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3524Shape pshapes_len)
    L3524Shape hpos hfoldPS L3524Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3524Bank {x : Fin 6 → ℝ} (hx : x ∈ L3524Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3524TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3525 -/

def L3525Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3525Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3525Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L3525Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3525Cert : NLICert6 := mkRad2Cert L3525Lo L3525Hi L3525Cq L3525Wq

def L3525W : Fin 6 → PInt := rad2W L3525Cert

theorem L3525W_le : ∀ i, (L3525Cert.wq i).toQ ≤ (L3525W i).toQ := rad2W_le _

theorem L3525W_nonneg : ∀ i, 0 ≤ (L3525Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3525Wq i).toQ := by fin_cases i <;> norm_num [L3525Wq, QR.toQ]
  exact h

theorem L3525Shape : L3525Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3525Hlo : ∀ i, ((L3525Lo i).toQ : ℝ) ≤ ((L3525Cq i).toQ : ℝ) := by
  intro i
  have h : (L3525Lo i).toQ ≤ (L3525Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3525Hhi : ∀ i, ((L3525Cq i).toQ : ℝ) ≤ ((L3525Hi i).toQ : ℝ) := by
  intro i
  have h : (L3525Cq i).toQ ≤ (L3525Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3525Hwlo : ∀ i, ((L3525Cq i).toQ : ℝ) - ((L3525Lo i).toQ : ℝ) ≤ ((L3525Wq i).toQ : ℝ) := by
  intro i
  have h : (L3525Cq i).toQ - (L3525Lo i).toQ ≤ (L3525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3525Hwhi : ∀ i, ((L3525Hi i).toQ : ℝ) - ((L3525Cq i).toQ : ℝ) ≤ ((L3525Wq i).toQ : ℝ) := by
  intro i
  have h : (L3525Hi i).toQ - (L3525Cq i).toQ ≤ (L3525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3525Ctx : NLCtx L3525Cert :=
  mkCtx L3525Cert L3525Hlo L3525Hhi L3525Hwlo L3525Hwhi

/-- **The packed terminal accepts `L3525`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3525Term : pCheckTerm L3525W L3525Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3525TermPos : ∀ x ∈ L3525Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3525Ctx) L3525W_le L3525W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3525Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3525Shape pshapes_len)
    L3525Shape hpos hfoldPS L3525Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3525Bank {x : Fin 6 → ℝ} (hx : x ∈ L3525Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3525TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3526 -/

def L3526Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3526Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(22897 : Int), 9999⟩]
def L3526Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3526Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3526Cert : NLICert6 := mkRad2Cert L3526Lo L3526Hi L3526Cq L3526Wq

def L3526W : Fin 6 → PInt := rad2W L3526Cert

theorem L3526W_le : ∀ i, (L3526Cert.wq i).toQ ≤ (L3526W i).toQ := rad2W_le _

theorem L3526W_nonneg : ∀ i, 0 ≤ (L3526Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3526Wq i).toQ := by fin_cases i <;> norm_num [L3526Wq, QR.toQ]
  exact h

theorem L3526Shape : L3526Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3526Hlo : ∀ i, ((L3526Lo i).toQ : ℝ) ≤ ((L3526Cq i).toQ : ℝ) := by
  intro i
  have h : (L3526Lo i).toQ ≤ (L3526Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3526Hhi : ∀ i, ((L3526Cq i).toQ : ℝ) ≤ ((L3526Hi i).toQ : ℝ) := by
  intro i
  have h : (L3526Cq i).toQ ≤ (L3526Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3526Hwlo : ∀ i, ((L3526Cq i).toQ : ℝ) - ((L3526Lo i).toQ : ℝ) ≤ ((L3526Wq i).toQ : ℝ) := by
  intro i
  have h : (L3526Cq i).toQ - (L3526Lo i).toQ ≤ (L3526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3526Hwhi : ∀ i, ((L3526Hi i).toQ : ℝ) - ((L3526Cq i).toQ : ℝ) ≤ ((L3526Wq i).toQ : ℝ) := by
  intro i
  have h : (L3526Hi i).toQ - (L3526Cq i).toQ ≤ (L3526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3526Ctx : NLCtx L3526Cert :=
  mkCtx L3526Cert L3526Hlo L3526Hhi L3526Hwlo L3526Hwhi

/-- **The packed terminal accepts `L3526`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3526Term : pCheckTerm L3526W L3526Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3526TermPos : ∀ x ∈ L3526Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3526Ctx) L3526W_le L3526W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3526Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3526Shape pshapes_len)
    L3526Shape hpos hfoldPS L3526Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3526Bank {x : Fin 6 → ℝ} (hx : x ∈ L3526Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3526TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3527 -/

def L3527Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(27897 : Int), 12499⟩]
def L3527Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3527Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L3527Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L3527Cert : NLICert6 := mkRad2Cert L3527Lo L3527Hi L3527Cq L3527Wq

def L3527W : Fin 6 → PInt := rad2W L3527Cert

theorem L3527W_le : ∀ i, (L3527Cert.wq i).toQ ≤ (L3527W i).toQ := rad2W_le _

theorem L3527W_nonneg : ∀ i, 0 ≤ (L3527Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3527Wq i).toQ := by fin_cases i <;> norm_num [L3527Wq, QR.toQ]
  exact h

theorem L3527Shape : L3527Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3527Hlo : ∀ i, ((L3527Lo i).toQ : ℝ) ≤ ((L3527Cq i).toQ : ℝ) := by
  intro i
  have h : (L3527Lo i).toQ ≤ (L3527Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3527Hhi : ∀ i, ((L3527Cq i).toQ : ℝ) ≤ ((L3527Hi i).toQ : ℝ) := by
  intro i
  have h : (L3527Cq i).toQ ≤ (L3527Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3527Hwlo : ∀ i, ((L3527Cq i).toQ : ℝ) - ((L3527Lo i).toQ : ℝ) ≤ ((L3527Wq i).toQ : ℝ) := by
  intro i
  have h : (L3527Cq i).toQ - (L3527Lo i).toQ ≤ (L3527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3527Hwhi : ∀ i, ((L3527Hi i).toQ : ℝ) - ((L3527Cq i).toQ : ℝ) ≤ ((L3527Wq i).toQ : ℝ) := by
  intro i
  have h : (L3527Hi i).toQ - (L3527Cq i).toQ ≤ (L3527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3527Ctx : NLCtx L3527Cert :=
  mkCtx L3527Cert L3527Hlo L3527Hhi L3527Hwlo L3527Hwhi

/-- **The packed terminal accepts `L3527`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3527Term : pCheckTerm L3527W L3527Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3527TermPos : ∀ x ∈ L3527Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3527Ctx) L3527W_le L3527W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3527Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3527Shape pshapes_len)
    L3527Shape hpos hfoldPS L3527Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3527Bank {x : Fin 6 → ℝ} (hx : x ∈ L3527Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3527TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3528 -/

def L3528Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3528Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3528Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3528Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3528Cert : NLICert6 := mkRad2Cert L3528Lo L3528Hi L3528Cq L3528Wq

def L3528W : Fin 6 → PInt := rad2W L3528Cert

theorem L3528W_le : ∀ i, (L3528Cert.wq i).toQ ≤ (L3528W i).toQ := rad2W_le _

theorem L3528W_nonneg : ∀ i, 0 ≤ (L3528Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3528Wq i).toQ := by fin_cases i <;> norm_num [L3528Wq, QR.toQ]
  exact h

theorem L3528Shape : L3528Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3528Hlo : ∀ i, ((L3528Lo i).toQ : ℝ) ≤ ((L3528Cq i).toQ : ℝ) := by
  intro i
  have h : (L3528Lo i).toQ ≤ (L3528Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3528Hhi : ∀ i, ((L3528Cq i).toQ : ℝ) ≤ ((L3528Hi i).toQ : ℝ) := by
  intro i
  have h : (L3528Cq i).toQ ≤ (L3528Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3528Hwlo : ∀ i, ((L3528Cq i).toQ : ℝ) - ((L3528Lo i).toQ : ℝ) ≤ ((L3528Wq i).toQ : ℝ) := by
  intro i
  have h : (L3528Cq i).toQ - (L3528Lo i).toQ ≤ (L3528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3528Hwhi : ∀ i, ((L3528Hi i).toQ : ℝ) - ((L3528Cq i).toQ : ℝ) ≤ ((L3528Wq i).toQ : ℝ) := by
  intro i
  have h : (L3528Hi i).toQ - (L3528Cq i).toQ ≤ (L3528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3528Ctx : NLCtx L3528Cert :=
  mkCtx L3528Cert L3528Hlo L3528Hhi L3528Hwlo L3528Hwhi

/-- **The packed terminal accepts `L3528`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3528Term : pCheckTerm L3528W L3528Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3528TermPos : ∀ x ∈ L3528Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3528Ctx) L3528W_le L3528W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3528Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3528Shape pshapes_len)
    L3528Shape hpos hfoldPS L3528Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3528Bank {x : Fin 6 → ℝ} (hx : x ∈ L3528Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3528TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3529 -/

def L3529Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3529Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3529Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3529Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3529Cert : NLICert6 := mkRad2Cert L3529Lo L3529Hi L3529Cq L3529Wq

def L3529W : Fin 6 → PInt := rad2W L3529Cert

theorem L3529W_le : ∀ i, (L3529Cert.wq i).toQ ≤ (L3529W i).toQ := rad2W_le _

theorem L3529W_nonneg : ∀ i, 0 ≤ (L3529Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3529Wq i).toQ := by fin_cases i <;> norm_num [L3529Wq, QR.toQ]
  exact h

theorem L3529Shape : L3529Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3529Hlo : ∀ i, ((L3529Lo i).toQ : ℝ) ≤ ((L3529Cq i).toQ : ℝ) := by
  intro i
  have h : (L3529Lo i).toQ ≤ (L3529Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3529Hhi : ∀ i, ((L3529Cq i).toQ : ℝ) ≤ ((L3529Hi i).toQ : ℝ) := by
  intro i
  have h : (L3529Cq i).toQ ≤ (L3529Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3529Hwlo : ∀ i, ((L3529Cq i).toQ : ℝ) - ((L3529Lo i).toQ : ℝ) ≤ ((L3529Wq i).toQ : ℝ) := by
  intro i
  have h : (L3529Cq i).toQ - (L3529Lo i).toQ ≤ (L3529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3529Hwhi : ∀ i, ((L3529Hi i).toQ : ℝ) - ((L3529Cq i).toQ : ℝ) ≤ ((L3529Wq i).toQ : ℝ) := by
  intro i
  have h : (L3529Hi i).toQ - (L3529Cq i).toQ ≤ (L3529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3529Ctx : NLCtx L3529Cert :=
  mkCtx L3529Cert L3529Hlo L3529Hhi L3529Hwlo L3529Hwhi

/-- **The packed terminal accepts `L3529`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3529Term : pCheckTerm L3529W L3529Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3529TermPos : ∀ x ∈ L3529Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3529Ctx) L3529W_le L3529W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3529Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3529Shape pshapes_len)
    L3529Shape hpos hfoldPS L3529Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3529Bank {x : Fin 6 → ℝ} (hx : x ∈ L3529Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3529TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3530 -/

def L3530Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3530Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3530Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3530Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3530Cert : NLICert6 := mkRad2Cert L3530Lo L3530Hi L3530Cq L3530Wq

def L3530W : Fin 6 → PInt := rad2W L3530Cert

theorem L3530W_le : ∀ i, (L3530Cert.wq i).toQ ≤ (L3530W i).toQ := rad2W_le _

theorem L3530W_nonneg : ∀ i, 0 ≤ (L3530Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3530Wq i).toQ := by fin_cases i <;> norm_num [L3530Wq, QR.toQ]
  exact h

theorem L3530Shape : L3530Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3530Hlo : ∀ i, ((L3530Lo i).toQ : ℝ) ≤ ((L3530Cq i).toQ : ℝ) := by
  intro i
  have h : (L3530Lo i).toQ ≤ (L3530Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3530Hhi : ∀ i, ((L3530Cq i).toQ : ℝ) ≤ ((L3530Hi i).toQ : ℝ) := by
  intro i
  have h : (L3530Cq i).toQ ≤ (L3530Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3530Hwlo : ∀ i, ((L3530Cq i).toQ : ℝ) - ((L3530Lo i).toQ : ℝ) ≤ ((L3530Wq i).toQ : ℝ) := by
  intro i
  have h : (L3530Cq i).toQ - (L3530Lo i).toQ ≤ (L3530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3530Hwhi : ∀ i, ((L3530Hi i).toQ : ℝ) - ((L3530Cq i).toQ : ℝ) ≤ ((L3530Wq i).toQ : ℝ) := by
  intro i
  have h : (L3530Hi i).toQ - (L3530Cq i).toQ ≤ (L3530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3530Ctx : NLCtx L3530Cert :=
  mkCtx L3530Cert L3530Hlo L3530Hhi L3530Hwlo L3530Hwhi

/-- **The packed terminal accepts `L3530`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3530Term : pCheckTerm L3530W L3530Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3530TermPos : ∀ x ∈ L3530Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3530Ctx) L3530W_le L3530W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3530Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3530Shape pshapes_len)
    L3530Shape hpos hfoldPS L3530Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3530Bank {x : Fin 6 → ℝ} (hx : x ∈ L3530Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3530TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3531 -/

def L3531Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3531Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3531Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3531Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3531Cert : NLICert6 := mkRad2Cert L3531Lo L3531Hi L3531Cq L3531Wq

def L3531W : Fin 6 → PInt := rad2W L3531Cert

theorem L3531W_le : ∀ i, (L3531Cert.wq i).toQ ≤ (L3531W i).toQ := rad2W_le _

theorem L3531W_nonneg : ∀ i, 0 ≤ (L3531Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3531Wq i).toQ := by fin_cases i <;> norm_num [L3531Wq, QR.toQ]
  exact h

theorem L3531Shape : L3531Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3531Hlo : ∀ i, ((L3531Lo i).toQ : ℝ) ≤ ((L3531Cq i).toQ : ℝ) := by
  intro i
  have h : (L3531Lo i).toQ ≤ (L3531Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3531Hhi : ∀ i, ((L3531Cq i).toQ : ℝ) ≤ ((L3531Hi i).toQ : ℝ) := by
  intro i
  have h : (L3531Cq i).toQ ≤ (L3531Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3531Hwlo : ∀ i, ((L3531Cq i).toQ : ℝ) - ((L3531Lo i).toQ : ℝ) ≤ ((L3531Wq i).toQ : ℝ) := by
  intro i
  have h : (L3531Cq i).toQ - (L3531Lo i).toQ ≤ (L3531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3531Hwhi : ∀ i, ((L3531Hi i).toQ : ℝ) - ((L3531Cq i).toQ : ℝ) ≤ ((L3531Wq i).toQ : ℝ) := by
  intro i
  have h : (L3531Hi i).toQ - (L3531Cq i).toQ ≤ (L3531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3531Ctx : NLCtx L3531Cert :=
  mkCtx L3531Cert L3531Hlo L3531Hhi L3531Hwlo L3531Hwhi

/-- **The packed terminal accepts `L3531`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3531Term : pCheckTerm L3531W L3531Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3531TermPos : ∀ x ∈ L3531Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3531Ctx) L3531W_le L3531W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3531Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3531Shape pshapes_len)
    L3531Shape hpos hfoldPS L3531Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3531Bank {x : Fin 6 → ℝ} (hx : x ∈ L3531Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3531TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3532 -/

def L3532Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3532Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3532Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3532Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3532Cert : NLICert6 := mkRad2Cert L3532Lo L3532Hi L3532Cq L3532Wq

def L3532W : Fin 6 → PInt := rad2W L3532Cert

theorem L3532W_le : ∀ i, (L3532Cert.wq i).toQ ≤ (L3532W i).toQ := rad2W_le _

theorem L3532W_nonneg : ∀ i, 0 ≤ (L3532Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3532Wq i).toQ := by fin_cases i <;> norm_num [L3532Wq, QR.toQ]
  exact h

theorem L3532Shape : L3532Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3532Hlo : ∀ i, ((L3532Lo i).toQ : ℝ) ≤ ((L3532Cq i).toQ : ℝ) := by
  intro i
  have h : (L3532Lo i).toQ ≤ (L3532Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3532Hhi : ∀ i, ((L3532Cq i).toQ : ℝ) ≤ ((L3532Hi i).toQ : ℝ) := by
  intro i
  have h : (L3532Cq i).toQ ≤ (L3532Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3532Hwlo : ∀ i, ((L3532Cq i).toQ : ℝ) - ((L3532Lo i).toQ : ℝ) ≤ ((L3532Wq i).toQ : ℝ) := by
  intro i
  have h : (L3532Cq i).toQ - (L3532Lo i).toQ ≤ (L3532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3532Hwhi : ∀ i, ((L3532Hi i).toQ : ℝ) - ((L3532Cq i).toQ : ℝ) ≤ ((L3532Wq i).toQ : ℝ) := by
  intro i
  have h : (L3532Hi i).toQ - (L3532Cq i).toQ ≤ (L3532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3532Ctx : NLCtx L3532Cert :=
  mkCtx L3532Cert L3532Hlo L3532Hhi L3532Hwlo L3532Hwhi

/-- **The packed terminal accepts `L3532`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3532Term : pCheckTerm L3532W L3532Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3532TermPos : ∀ x ∈ L3532Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3532Ctx) L3532W_le L3532W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3532Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3532Shape pshapes_len)
    L3532Shape hpos hfoldPS L3532Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3532Bank {x : Fin 6 → ℝ} (hx : x ∈ L3532Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3532TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3533 -/

def L3533Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3533Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3533Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3533Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3533Cert : NLICert6 := mkRad2Cert L3533Lo L3533Hi L3533Cq L3533Wq

def L3533W : Fin 6 → PInt := rad2W L3533Cert

theorem L3533W_le : ∀ i, (L3533Cert.wq i).toQ ≤ (L3533W i).toQ := rad2W_le _

theorem L3533W_nonneg : ∀ i, 0 ≤ (L3533Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3533Wq i).toQ := by fin_cases i <;> norm_num [L3533Wq, QR.toQ]
  exact h

theorem L3533Shape : L3533Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3533Hlo : ∀ i, ((L3533Lo i).toQ : ℝ) ≤ ((L3533Cq i).toQ : ℝ) := by
  intro i
  have h : (L3533Lo i).toQ ≤ (L3533Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3533Hhi : ∀ i, ((L3533Cq i).toQ : ℝ) ≤ ((L3533Hi i).toQ : ℝ) := by
  intro i
  have h : (L3533Cq i).toQ ≤ (L3533Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3533Hwlo : ∀ i, ((L3533Cq i).toQ : ℝ) - ((L3533Lo i).toQ : ℝ) ≤ ((L3533Wq i).toQ : ℝ) := by
  intro i
  have h : (L3533Cq i).toQ - (L3533Lo i).toQ ≤ (L3533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3533Hwhi : ∀ i, ((L3533Hi i).toQ : ℝ) - ((L3533Cq i).toQ : ℝ) ≤ ((L3533Wq i).toQ : ℝ) := by
  intro i
  have h : (L3533Hi i).toQ - (L3533Cq i).toQ ≤ (L3533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3533Ctx : NLCtx L3533Cert :=
  mkCtx L3533Cert L3533Hlo L3533Hhi L3533Hwlo L3533Hwhi

/-- **The packed terminal accepts `L3533`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3533Term : pCheckTerm L3533W L3533Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3533TermPos : ∀ x ∈ L3533Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3533Ctx) L3533W_le L3533W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3533Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3533Shape pshapes_len)
    L3533Shape hpos hfoldPS L3533Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3533Bank {x : Fin 6 → ℝ} (hx : x ∈ L3533Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3533TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3534 -/

def L3534Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L3534Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L3534Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(231867 : Int), 99999⟩]
def L3534Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3534Cert : NLICert6 := mkRad2Cert L3534Lo L3534Hi L3534Cq L3534Wq

def L3534W : Fin 6 → PInt := rad2W L3534Cert

theorem L3534W_le : ∀ i, (L3534Cert.wq i).toQ ≤ (L3534W i).toQ := rad2W_le _

theorem L3534W_nonneg : ∀ i, 0 ≤ (L3534Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3534Wq i).toQ := by fin_cases i <;> norm_num [L3534Wq, QR.toQ]
  exact h

theorem L3534Shape : L3534Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3534Hlo : ∀ i, ((L3534Lo i).toQ : ℝ) ≤ ((L3534Cq i).toQ : ℝ) := by
  intro i
  have h : (L3534Lo i).toQ ≤ (L3534Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3534Hhi : ∀ i, ((L3534Cq i).toQ : ℝ) ≤ ((L3534Hi i).toQ : ℝ) := by
  intro i
  have h : (L3534Cq i).toQ ≤ (L3534Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3534Hwlo : ∀ i, ((L3534Cq i).toQ : ℝ) - ((L3534Lo i).toQ : ℝ) ≤ ((L3534Wq i).toQ : ℝ) := by
  intro i
  have h : (L3534Cq i).toQ - (L3534Lo i).toQ ≤ (L3534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3534Hwhi : ∀ i, ((L3534Hi i).toQ : ℝ) - ((L3534Cq i).toQ : ℝ) ≤ ((L3534Wq i).toQ : ℝ) := by
  intro i
  have h : (L3534Hi i).toQ - (L3534Cq i).toQ ≤ (L3534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3534Ctx : NLCtx L3534Cert :=
  mkCtx L3534Cert L3534Hlo L3534Hhi L3534Hwlo L3534Hwhi

/-- **The packed terminal accepts `L3534`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3534Term : pCheckTerm L3534W L3534Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3534TermPos : ∀ x ∈ L3534Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3534Ctx) L3534W_le L3534W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3534Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3534Shape pshapes_len)
    L3534Shape hpos hfoldPS L3534Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3534Bank {x : Fin 6 → ℝ} (hx : x ∈ L3534Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3534TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L3535 -/

def L3535Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L3535Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L3535Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(226073 : Int), 99999⟩]
def L3535Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L3535Cert : NLICert6 := mkRad2Cert L3535Lo L3535Hi L3535Cq L3535Wq

def L3535W : Fin 6 → PInt := rad2W L3535Cert

theorem L3535W_le : ∀ i, (L3535Cert.wq i).toQ ≤ (L3535W i).toQ := rad2W_le _

theorem L3535W_nonneg : ∀ i, 0 ≤ (L3535Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L3535Wq i).toQ := by fin_cases i <;> norm_num [L3535Wq, QR.toQ]
  exact h

theorem L3535Shape : L3535Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L3535Hlo : ∀ i, ((L3535Lo i).toQ : ℝ) ≤ ((L3535Cq i).toQ : ℝ) := by
  intro i
  have h : (L3535Lo i).toQ ≤ (L3535Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3535Hhi : ∀ i, ((L3535Cq i).toQ : ℝ) ≤ ((L3535Hi i).toQ : ℝ) := by
  intro i
  have h : (L3535Cq i).toQ ≤ (L3535Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3535Hwlo : ∀ i, ((L3535Cq i).toQ : ℝ) - ((L3535Lo i).toQ : ℝ) ≤ ((L3535Wq i).toQ : ℝ) := by
  intro i
  have h : (L3535Cq i).toQ - (L3535Lo i).toQ ≤ (L3535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L3535Hwhi : ∀ i, ((L3535Hi i).toQ : ℝ) - ((L3535Cq i).toQ : ℝ) ≤ ((L3535Wq i).toQ : ℝ) := by
  intro i
  have h : (L3535Hi i).toQ - (L3535Cq i).toQ ≤ (L3535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L3535Ctx : NLCtx L3535Cert :=
  mkCtx L3535Cert L3535Hlo L3535Hhi L3535Hwlo L3535Hwhi

/-- **The packed terminal accepts `L3535`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L3535Term : pCheckTerm L3535W L3535Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L3535TermPos : ∀ x ∈ L3535Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L3535Ctx) L3535W_le L3535W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L3535Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L3535Shape pshapes_len)
    L3535Shape hpos hfoldPS L3535Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L3535Bank {x : Fin 6 → ℝ} (hx : x ∈ L3535Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L3535TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
