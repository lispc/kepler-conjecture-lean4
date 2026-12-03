/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_095 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1520 -/

def L1520Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1520Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1520Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1520Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1520Cert : NLICert6 := mkRad2Cert L1520Lo L1520Hi L1520Cq L1520Wq

def L1520W : Fin 6 → PInt := rad2W L1520Cert

theorem L1520W_le : ∀ i, (L1520Cert.wq i).toQ ≤ (L1520W i).toQ := rad2W_le _

theorem L1520W_nonneg : ∀ i, 0 ≤ (L1520Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1520Wq i).toQ := by fin_cases i <;> norm_num [L1520Wq, QR.toQ]
  exact h

theorem L1520Shape : L1520Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1520Hlo : ∀ i, ((L1520Lo i).toQ : ℝ) ≤ ((L1520Cq i).toQ : ℝ) := by
  intro i
  have h : (L1520Lo i).toQ ≤ (L1520Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1520Hhi : ∀ i, ((L1520Cq i).toQ : ℝ) ≤ ((L1520Hi i).toQ : ℝ) := by
  intro i
  have h : (L1520Cq i).toQ ≤ (L1520Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1520Hwlo : ∀ i, ((L1520Cq i).toQ : ℝ) - ((L1520Lo i).toQ : ℝ) ≤ ((L1520Wq i).toQ : ℝ) := by
  intro i
  have h : (L1520Cq i).toQ - (L1520Lo i).toQ ≤ (L1520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1520Hwhi : ∀ i, ((L1520Hi i).toQ : ℝ) - ((L1520Cq i).toQ : ℝ) ≤ ((L1520Wq i).toQ : ℝ) := by
  intro i
  have h : (L1520Hi i).toQ - (L1520Cq i).toQ ≤ (L1520Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1520Ctx : NLCtx L1520Cert :=
  mkCtx L1520Cert L1520Hlo L1520Hhi L1520Hwlo L1520Hwhi

/-- **The packed terminal accepts `L1520`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1520Term : pCheckTerm L1520W L1520Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1520TermPos : ∀ x ∈ L1520Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1520Ctx) L1520W_le L1520W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1520Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1520Shape pshapes_len)
    L1520Shape hpos hfoldPS L1520Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1520Bank {x : Fin 6 → ℝ} (hx : x ∈ L1520Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1520TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1521 -/

def L1521Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1521Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1521Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1521Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1521Cert : NLICert6 := mkRad2Cert L1521Lo L1521Hi L1521Cq L1521Wq

def L1521W : Fin 6 → PInt := rad2W L1521Cert

theorem L1521W_le : ∀ i, (L1521Cert.wq i).toQ ≤ (L1521W i).toQ := rad2W_le _

theorem L1521W_nonneg : ∀ i, 0 ≤ (L1521Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1521Wq i).toQ := by fin_cases i <;> norm_num [L1521Wq, QR.toQ]
  exact h

theorem L1521Shape : L1521Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1521Hlo : ∀ i, ((L1521Lo i).toQ : ℝ) ≤ ((L1521Cq i).toQ : ℝ) := by
  intro i
  have h : (L1521Lo i).toQ ≤ (L1521Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1521Hhi : ∀ i, ((L1521Cq i).toQ : ℝ) ≤ ((L1521Hi i).toQ : ℝ) := by
  intro i
  have h : (L1521Cq i).toQ ≤ (L1521Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1521Hwlo : ∀ i, ((L1521Cq i).toQ : ℝ) - ((L1521Lo i).toQ : ℝ) ≤ ((L1521Wq i).toQ : ℝ) := by
  intro i
  have h : (L1521Cq i).toQ - (L1521Lo i).toQ ≤ (L1521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1521Hwhi : ∀ i, ((L1521Hi i).toQ : ℝ) - ((L1521Cq i).toQ : ℝ) ≤ ((L1521Wq i).toQ : ℝ) := by
  intro i
  have h : (L1521Hi i).toQ - (L1521Cq i).toQ ≤ (L1521Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1521Ctx : NLCtx L1521Cert :=
  mkCtx L1521Cert L1521Hlo L1521Hhi L1521Hwlo L1521Hwhi

/-- **The packed terminal accepts `L1521`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1521Term : pCheckTerm L1521W L1521Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1521TermPos : ∀ x ∈ L1521Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1521Ctx) L1521W_le L1521W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1521Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1521Shape pshapes_len)
    L1521Shape hpos hfoldPS L1521Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1521Bank {x : Fin 6 → ℝ} (hx : x ∈ L1521Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1521TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1522 -/

def L1522Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1522Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1522Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1522Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1522Cert : NLICert6 := mkRad2Cert L1522Lo L1522Hi L1522Cq L1522Wq

def L1522W : Fin 6 → PInt := rad2W L1522Cert

theorem L1522W_le : ∀ i, (L1522Cert.wq i).toQ ≤ (L1522W i).toQ := rad2W_le _

theorem L1522W_nonneg : ∀ i, 0 ≤ (L1522Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1522Wq i).toQ := by fin_cases i <;> norm_num [L1522Wq, QR.toQ]
  exact h

theorem L1522Shape : L1522Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1522Hlo : ∀ i, ((L1522Lo i).toQ : ℝ) ≤ ((L1522Cq i).toQ : ℝ) := by
  intro i
  have h : (L1522Lo i).toQ ≤ (L1522Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1522Hhi : ∀ i, ((L1522Cq i).toQ : ℝ) ≤ ((L1522Hi i).toQ : ℝ) := by
  intro i
  have h : (L1522Cq i).toQ ≤ (L1522Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1522Hwlo : ∀ i, ((L1522Cq i).toQ : ℝ) - ((L1522Lo i).toQ : ℝ) ≤ ((L1522Wq i).toQ : ℝ) := by
  intro i
  have h : (L1522Cq i).toQ - (L1522Lo i).toQ ≤ (L1522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1522Hwhi : ∀ i, ((L1522Hi i).toQ : ℝ) - ((L1522Cq i).toQ : ℝ) ≤ ((L1522Wq i).toQ : ℝ) := by
  intro i
  have h : (L1522Hi i).toQ - (L1522Cq i).toQ ≤ (L1522Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1522Ctx : NLCtx L1522Cert :=
  mkCtx L1522Cert L1522Hlo L1522Hhi L1522Hwlo L1522Hwhi

/-- **The packed terminal accepts `L1522`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1522Term : pCheckTerm L1522W L1522Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1522TermPos : ∀ x ∈ L1522Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1522Ctx) L1522W_le L1522W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1522Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1522Shape pshapes_len)
    L1522Shape hpos hfoldPS L1522Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1522Bank {x : Fin 6 → ℝ} (hx : x ∈ L1522Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1522TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1523 -/

def L1523Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1523Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1523Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1523Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1523Cert : NLICert6 := mkRad2Cert L1523Lo L1523Hi L1523Cq L1523Wq

def L1523W : Fin 6 → PInt := rad2W L1523Cert

theorem L1523W_le : ∀ i, (L1523Cert.wq i).toQ ≤ (L1523W i).toQ := rad2W_le _

theorem L1523W_nonneg : ∀ i, 0 ≤ (L1523Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1523Wq i).toQ := by fin_cases i <;> norm_num [L1523Wq, QR.toQ]
  exact h

theorem L1523Shape : L1523Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1523Hlo : ∀ i, ((L1523Lo i).toQ : ℝ) ≤ ((L1523Cq i).toQ : ℝ) := by
  intro i
  have h : (L1523Lo i).toQ ≤ (L1523Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1523Hhi : ∀ i, ((L1523Cq i).toQ : ℝ) ≤ ((L1523Hi i).toQ : ℝ) := by
  intro i
  have h : (L1523Cq i).toQ ≤ (L1523Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1523Hwlo : ∀ i, ((L1523Cq i).toQ : ℝ) - ((L1523Lo i).toQ : ℝ) ≤ ((L1523Wq i).toQ : ℝ) := by
  intro i
  have h : (L1523Cq i).toQ - (L1523Lo i).toQ ≤ (L1523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1523Hwhi : ∀ i, ((L1523Hi i).toQ : ℝ) - ((L1523Cq i).toQ : ℝ) ≤ ((L1523Wq i).toQ : ℝ) := by
  intro i
  have h : (L1523Hi i).toQ - (L1523Cq i).toQ ≤ (L1523Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1523Ctx : NLCtx L1523Cert :=
  mkCtx L1523Cert L1523Hlo L1523Hhi L1523Hwlo L1523Hwhi

/-- **The packed terminal accepts `L1523`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1523Term : pCheckTerm L1523W L1523Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1523TermPos : ∀ x ∈ L1523Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1523Ctx) L1523W_le L1523W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1523Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1523Shape pshapes_len)
    L1523Shape hpos hfoldPS L1523Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1523Bank {x : Fin 6 → ℝ} (hx : x ∈ L1523Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1523TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1524 -/

def L1524Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1524Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1524Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1524Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1524Cert : NLICert6 := mkRad2Cert L1524Lo L1524Hi L1524Cq L1524Wq

def L1524W : Fin 6 → PInt := rad2W L1524Cert

theorem L1524W_le : ∀ i, (L1524Cert.wq i).toQ ≤ (L1524W i).toQ := rad2W_le _

theorem L1524W_nonneg : ∀ i, 0 ≤ (L1524Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1524Wq i).toQ := by fin_cases i <;> norm_num [L1524Wq, QR.toQ]
  exact h

theorem L1524Shape : L1524Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1524Hlo : ∀ i, ((L1524Lo i).toQ : ℝ) ≤ ((L1524Cq i).toQ : ℝ) := by
  intro i
  have h : (L1524Lo i).toQ ≤ (L1524Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1524Hhi : ∀ i, ((L1524Cq i).toQ : ℝ) ≤ ((L1524Hi i).toQ : ℝ) := by
  intro i
  have h : (L1524Cq i).toQ ≤ (L1524Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1524Hwlo : ∀ i, ((L1524Cq i).toQ : ℝ) - ((L1524Lo i).toQ : ℝ) ≤ ((L1524Wq i).toQ : ℝ) := by
  intro i
  have h : (L1524Cq i).toQ - (L1524Lo i).toQ ≤ (L1524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1524Hwhi : ∀ i, ((L1524Hi i).toQ : ℝ) - ((L1524Cq i).toQ : ℝ) ≤ ((L1524Wq i).toQ : ℝ) := by
  intro i
  have h : (L1524Hi i).toQ - (L1524Cq i).toQ ≤ (L1524Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1524Ctx : NLCtx L1524Cert :=
  mkCtx L1524Cert L1524Hlo L1524Hhi L1524Hwlo L1524Hwhi

/-- **The packed terminal accepts `L1524`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1524Term : pCheckTerm L1524W L1524Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1524TermPos : ∀ x ∈ L1524Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1524Ctx) L1524W_le L1524W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1524Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1524Shape pshapes_len)
    L1524Shape hpos hfoldPS L1524Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1524Bank {x : Fin 6 → ℝ} (hx : x ∈ L1524Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1524TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1525 -/

def L1525Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1525Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1525Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1525Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1525Cert : NLICert6 := mkRad2Cert L1525Lo L1525Hi L1525Cq L1525Wq

def L1525W : Fin 6 → PInt := rad2W L1525Cert

theorem L1525W_le : ∀ i, (L1525Cert.wq i).toQ ≤ (L1525W i).toQ := rad2W_le _

theorem L1525W_nonneg : ∀ i, 0 ≤ (L1525Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1525Wq i).toQ := by fin_cases i <;> norm_num [L1525Wq, QR.toQ]
  exact h

theorem L1525Shape : L1525Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1525Hlo : ∀ i, ((L1525Lo i).toQ : ℝ) ≤ ((L1525Cq i).toQ : ℝ) := by
  intro i
  have h : (L1525Lo i).toQ ≤ (L1525Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1525Hhi : ∀ i, ((L1525Cq i).toQ : ℝ) ≤ ((L1525Hi i).toQ : ℝ) := by
  intro i
  have h : (L1525Cq i).toQ ≤ (L1525Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1525Hwlo : ∀ i, ((L1525Cq i).toQ : ℝ) - ((L1525Lo i).toQ : ℝ) ≤ ((L1525Wq i).toQ : ℝ) := by
  intro i
  have h : (L1525Cq i).toQ - (L1525Lo i).toQ ≤ (L1525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1525Hwhi : ∀ i, ((L1525Hi i).toQ : ℝ) - ((L1525Cq i).toQ : ℝ) ≤ ((L1525Wq i).toQ : ℝ) := by
  intro i
  have h : (L1525Hi i).toQ - (L1525Cq i).toQ ≤ (L1525Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1525Ctx : NLCtx L1525Cert :=
  mkCtx L1525Cert L1525Hlo L1525Hhi L1525Hwlo L1525Hwhi

/-- **The packed terminal accepts `L1525`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1525Term : pCheckTerm L1525W L1525Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1525TermPos : ∀ x ∈ L1525Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1525Ctx) L1525W_le L1525W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1525Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1525Shape pshapes_len)
    L1525Shape hpos hfoldPS L1525Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1525Bank {x : Fin 6 → ℝ} (hx : x ∈ L1525Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1525TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1526 -/

def L1526Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1526Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1526Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1526Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1526Cert : NLICert6 := mkRad2Cert L1526Lo L1526Hi L1526Cq L1526Wq

def L1526W : Fin 6 → PInt := rad2W L1526Cert

theorem L1526W_le : ∀ i, (L1526Cert.wq i).toQ ≤ (L1526W i).toQ := rad2W_le _

theorem L1526W_nonneg : ∀ i, 0 ≤ (L1526Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1526Wq i).toQ := by fin_cases i <;> norm_num [L1526Wq, QR.toQ]
  exact h

theorem L1526Shape : L1526Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1526Hlo : ∀ i, ((L1526Lo i).toQ : ℝ) ≤ ((L1526Cq i).toQ : ℝ) := by
  intro i
  have h : (L1526Lo i).toQ ≤ (L1526Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1526Hhi : ∀ i, ((L1526Cq i).toQ : ℝ) ≤ ((L1526Hi i).toQ : ℝ) := by
  intro i
  have h : (L1526Cq i).toQ ≤ (L1526Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1526Hwlo : ∀ i, ((L1526Cq i).toQ : ℝ) - ((L1526Lo i).toQ : ℝ) ≤ ((L1526Wq i).toQ : ℝ) := by
  intro i
  have h : (L1526Cq i).toQ - (L1526Lo i).toQ ≤ (L1526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1526Hwhi : ∀ i, ((L1526Hi i).toQ : ℝ) - ((L1526Cq i).toQ : ℝ) ≤ ((L1526Wq i).toQ : ℝ) := by
  intro i
  have h : (L1526Hi i).toQ - (L1526Cq i).toQ ≤ (L1526Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1526Ctx : NLCtx L1526Cert :=
  mkCtx L1526Cert L1526Hlo L1526Hhi L1526Hwlo L1526Hwhi

/-- **The packed terminal accepts `L1526`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1526Term : pCheckTerm L1526W L1526Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1526TermPos : ∀ x ∈ L1526Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1526Ctx) L1526W_le L1526W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1526Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1526Shape pshapes_len)
    L1526Shape hpos hfoldPS L1526Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1526Bank {x : Fin 6 → ℝ} (hx : x ∈ L1526Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1526TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1527 -/

def L1527Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1527Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1527Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1527Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1527Cert : NLICert6 := mkRad2Cert L1527Lo L1527Hi L1527Cq L1527Wq

def L1527W : Fin 6 → PInt := rad2W L1527Cert

theorem L1527W_le : ∀ i, (L1527Cert.wq i).toQ ≤ (L1527W i).toQ := rad2W_le _

theorem L1527W_nonneg : ∀ i, 0 ≤ (L1527Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1527Wq i).toQ := by fin_cases i <;> norm_num [L1527Wq, QR.toQ]
  exact h

theorem L1527Shape : L1527Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1527Hlo : ∀ i, ((L1527Lo i).toQ : ℝ) ≤ ((L1527Cq i).toQ : ℝ) := by
  intro i
  have h : (L1527Lo i).toQ ≤ (L1527Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1527Hhi : ∀ i, ((L1527Cq i).toQ : ℝ) ≤ ((L1527Hi i).toQ : ℝ) := by
  intro i
  have h : (L1527Cq i).toQ ≤ (L1527Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1527Hwlo : ∀ i, ((L1527Cq i).toQ : ℝ) - ((L1527Lo i).toQ : ℝ) ≤ ((L1527Wq i).toQ : ℝ) := by
  intro i
  have h : (L1527Cq i).toQ - (L1527Lo i).toQ ≤ (L1527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1527Hwhi : ∀ i, ((L1527Hi i).toQ : ℝ) - ((L1527Cq i).toQ : ℝ) ≤ ((L1527Wq i).toQ : ℝ) := by
  intro i
  have h : (L1527Hi i).toQ - (L1527Cq i).toQ ≤ (L1527Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1527Ctx : NLCtx L1527Cert :=
  mkCtx L1527Cert L1527Hlo L1527Hhi L1527Hwlo L1527Hwhi

/-- **The packed terminal accepts `L1527`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1527Term : pCheckTerm L1527W L1527Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1527TermPos : ∀ x ∈ L1527Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1527Ctx) L1527W_le L1527W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1527Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1527Shape pshapes_len)
    L1527Shape hpos hfoldPS L1527Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1527Bank {x : Fin 6 → ℝ} (hx : x ∈ L1527Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1527TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1528 -/

def L1528Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1528Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1528Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1528Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1528Cert : NLICert6 := mkRad2Cert L1528Lo L1528Hi L1528Cq L1528Wq

def L1528W : Fin 6 → PInt := rad2W L1528Cert

theorem L1528W_le : ∀ i, (L1528Cert.wq i).toQ ≤ (L1528W i).toQ := rad2W_le _

theorem L1528W_nonneg : ∀ i, 0 ≤ (L1528Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1528Wq i).toQ := by fin_cases i <;> norm_num [L1528Wq, QR.toQ]
  exact h

theorem L1528Shape : L1528Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1528Hlo : ∀ i, ((L1528Lo i).toQ : ℝ) ≤ ((L1528Cq i).toQ : ℝ) := by
  intro i
  have h : (L1528Lo i).toQ ≤ (L1528Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1528Hhi : ∀ i, ((L1528Cq i).toQ : ℝ) ≤ ((L1528Hi i).toQ : ℝ) := by
  intro i
  have h : (L1528Cq i).toQ ≤ (L1528Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1528Hwlo : ∀ i, ((L1528Cq i).toQ : ℝ) - ((L1528Lo i).toQ : ℝ) ≤ ((L1528Wq i).toQ : ℝ) := by
  intro i
  have h : (L1528Cq i).toQ - (L1528Lo i).toQ ≤ (L1528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1528Hwhi : ∀ i, ((L1528Hi i).toQ : ℝ) - ((L1528Cq i).toQ : ℝ) ≤ ((L1528Wq i).toQ : ℝ) := by
  intro i
  have h : (L1528Hi i).toQ - (L1528Cq i).toQ ≤ (L1528Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1528Ctx : NLCtx L1528Cert :=
  mkCtx L1528Cert L1528Hlo L1528Hhi L1528Hwlo L1528Hwhi

/-- **The packed terminal accepts `L1528`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1528Term : pCheckTerm L1528W L1528Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1528TermPos : ∀ x ∈ L1528Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1528Ctx) L1528W_le L1528W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1528Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1528Shape pshapes_len)
    L1528Shape hpos hfoldPS L1528Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1528Bank {x : Fin 6 → ℝ} (hx : x ∈ L1528Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1528TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1529 -/

def L1529Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1529Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1529Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1529Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1529Cert : NLICert6 := mkRad2Cert L1529Lo L1529Hi L1529Cq L1529Wq

def L1529W : Fin 6 → PInt := rad2W L1529Cert

theorem L1529W_le : ∀ i, (L1529Cert.wq i).toQ ≤ (L1529W i).toQ := rad2W_le _

theorem L1529W_nonneg : ∀ i, 0 ≤ (L1529Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1529Wq i).toQ := by fin_cases i <;> norm_num [L1529Wq, QR.toQ]
  exact h

theorem L1529Shape : L1529Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1529Hlo : ∀ i, ((L1529Lo i).toQ : ℝ) ≤ ((L1529Cq i).toQ : ℝ) := by
  intro i
  have h : (L1529Lo i).toQ ≤ (L1529Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1529Hhi : ∀ i, ((L1529Cq i).toQ : ℝ) ≤ ((L1529Hi i).toQ : ℝ) := by
  intro i
  have h : (L1529Cq i).toQ ≤ (L1529Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1529Hwlo : ∀ i, ((L1529Cq i).toQ : ℝ) - ((L1529Lo i).toQ : ℝ) ≤ ((L1529Wq i).toQ : ℝ) := by
  intro i
  have h : (L1529Cq i).toQ - (L1529Lo i).toQ ≤ (L1529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1529Hwhi : ∀ i, ((L1529Hi i).toQ : ℝ) - ((L1529Cq i).toQ : ℝ) ≤ ((L1529Wq i).toQ : ℝ) := by
  intro i
  have h : (L1529Hi i).toQ - (L1529Cq i).toQ ≤ (L1529Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1529Ctx : NLCtx L1529Cert :=
  mkCtx L1529Cert L1529Hlo L1529Hhi L1529Hwlo L1529Hwhi

/-- **The packed terminal accepts `L1529`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1529Term : pCheckTerm L1529W L1529Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1529TermPos : ∀ x ∈ L1529Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1529Ctx) L1529W_le L1529W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1529Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1529Shape pshapes_len)
    L1529Shape hpos hfoldPS L1529Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1529Bank {x : Fin 6 → ℝ} (hx : x ∈ L1529Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1529TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1530 -/

def L1530Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1530Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1530Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1530Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1530Cert : NLICert6 := mkRad2Cert L1530Lo L1530Hi L1530Cq L1530Wq

def L1530W : Fin 6 → PInt := rad2W L1530Cert

theorem L1530W_le : ∀ i, (L1530Cert.wq i).toQ ≤ (L1530W i).toQ := rad2W_le _

theorem L1530W_nonneg : ∀ i, 0 ≤ (L1530Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1530Wq i).toQ := by fin_cases i <;> norm_num [L1530Wq, QR.toQ]
  exact h

theorem L1530Shape : L1530Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1530Hlo : ∀ i, ((L1530Lo i).toQ : ℝ) ≤ ((L1530Cq i).toQ : ℝ) := by
  intro i
  have h : (L1530Lo i).toQ ≤ (L1530Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1530Hhi : ∀ i, ((L1530Cq i).toQ : ℝ) ≤ ((L1530Hi i).toQ : ℝ) := by
  intro i
  have h : (L1530Cq i).toQ ≤ (L1530Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1530Hwlo : ∀ i, ((L1530Cq i).toQ : ℝ) - ((L1530Lo i).toQ : ℝ) ≤ ((L1530Wq i).toQ : ℝ) := by
  intro i
  have h : (L1530Cq i).toQ - (L1530Lo i).toQ ≤ (L1530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1530Hwhi : ∀ i, ((L1530Hi i).toQ : ℝ) - ((L1530Cq i).toQ : ℝ) ≤ ((L1530Wq i).toQ : ℝ) := by
  intro i
  have h : (L1530Hi i).toQ - (L1530Cq i).toQ ≤ (L1530Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1530Ctx : NLCtx L1530Cert :=
  mkCtx L1530Cert L1530Hlo L1530Hhi L1530Hwlo L1530Hwhi

/-- **The packed terminal accepts `L1530`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1530Term : pCheckTerm L1530W L1530Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1530TermPos : ∀ x ∈ L1530Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1530Ctx) L1530W_le L1530W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1530Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1530Shape pshapes_len)
    L1530Shape hpos hfoldPS L1530Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1530Bank {x : Fin 6 → ℝ} (hx : x ∈ L1530Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1530TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1531 -/

def L1531Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1531Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1531Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1531Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1531Cert : NLICert6 := mkRad2Cert L1531Lo L1531Hi L1531Cq L1531Wq

def L1531W : Fin 6 → PInt := rad2W L1531Cert

theorem L1531W_le : ∀ i, (L1531Cert.wq i).toQ ≤ (L1531W i).toQ := rad2W_le _

theorem L1531W_nonneg : ∀ i, 0 ≤ (L1531Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1531Wq i).toQ := by fin_cases i <;> norm_num [L1531Wq, QR.toQ]
  exact h

theorem L1531Shape : L1531Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1531Hlo : ∀ i, ((L1531Lo i).toQ : ℝ) ≤ ((L1531Cq i).toQ : ℝ) := by
  intro i
  have h : (L1531Lo i).toQ ≤ (L1531Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1531Hhi : ∀ i, ((L1531Cq i).toQ : ℝ) ≤ ((L1531Hi i).toQ : ℝ) := by
  intro i
  have h : (L1531Cq i).toQ ≤ (L1531Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1531Hwlo : ∀ i, ((L1531Cq i).toQ : ℝ) - ((L1531Lo i).toQ : ℝ) ≤ ((L1531Wq i).toQ : ℝ) := by
  intro i
  have h : (L1531Cq i).toQ - (L1531Lo i).toQ ≤ (L1531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1531Hwhi : ∀ i, ((L1531Hi i).toQ : ℝ) - ((L1531Cq i).toQ : ℝ) ≤ ((L1531Wq i).toQ : ℝ) := by
  intro i
  have h : (L1531Hi i).toQ - (L1531Cq i).toQ ≤ (L1531Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1531Ctx : NLCtx L1531Cert :=
  mkCtx L1531Cert L1531Hlo L1531Hhi L1531Hwlo L1531Hwhi

/-- **The packed terminal accepts `L1531`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1531Term : pCheckTerm L1531W L1531Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1531TermPos : ∀ x ∈ L1531Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1531Ctx) L1531W_le L1531W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1531Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1531Shape pshapes_len)
    L1531Shape hpos hfoldPS L1531Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1531Bank {x : Fin 6 → ℝ} (hx : x ∈ L1531Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1531TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1532 -/

def L1532Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1532Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1532Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1532Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1532Cert : NLICert6 := mkRad2Cert L1532Lo L1532Hi L1532Cq L1532Wq

def L1532W : Fin 6 → PInt := rad2W L1532Cert

theorem L1532W_le : ∀ i, (L1532Cert.wq i).toQ ≤ (L1532W i).toQ := rad2W_le _

theorem L1532W_nonneg : ∀ i, 0 ≤ (L1532Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1532Wq i).toQ := by fin_cases i <;> norm_num [L1532Wq, QR.toQ]
  exact h

theorem L1532Shape : L1532Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1532Hlo : ∀ i, ((L1532Lo i).toQ : ℝ) ≤ ((L1532Cq i).toQ : ℝ) := by
  intro i
  have h : (L1532Lo i).toQ ≤ (L1532Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1532Hhi : ∀ i, ((L1532Cq i).toQ : ℝ) ≤ ((L1532Hi i).toQ : ℝ) := by
  intro i
  have h : (L1532Cq i).toQ ≤ (L1532Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1532Hwlo : ∀ i, ((L1532Cq i).toQ : ℝ) - ((L1532Lo i).toQ : ℝ) ≤ ((L1532Wq i).toQ : ℝ) := by
  intro i
  have h : (L1532Cq i).toQ - (L1532Lo i).toQ ≤ (L1532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1532Hwhi : ∀ i, ((L1532Hi i).toQ : ℝ) - ((L1532Cq i).toQ : ℝ) ≤ ((L1532Wq i).toQ : ℝ) := by
  intro i
  have h : (L1532Hi i).toQ - (L1532Cq i).toQ ≤ (L1532Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1532Ctx : NLCtx L1532Cert :=
  mkCtx L1532Cert L1532Hlo L1532Hhi L1532Hwlo L1532Hwhi

/-- **The packed terminal accepts `L1532`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1532Term : pCheckTerm L1532W L1532Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1532TermPos : ∀ x ∈ L1532Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1532Ctx) L1532W_le L1532W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1532Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1532Shape pshapes_len)
    L1532Shape hpos hfoldPS L1532Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1532Bank {x : Fin 6 → ℝ} (hx : x ∈ L1532Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1532TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1533 -/

def L1533Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1533Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1533Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1533Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1533Cert : NLICert6 := mkRad2Cert L1533Lo L1533Hi L1533Cq L1533Wq

def L1533W : Fin 6 → PInt := rad2W L1533Cert

theorem L1533W_le : ∀ i, (L1533Cert.wq i).toQ ≤ (L1533W i).toQ := rad2W_le _

theorem L1533W_nonneg : ∀ i, 0 ≤ (L1533Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1533Wq i).toQ := by fin_cases i <;> norm_num [L1533Wq, QR.toQ]
  exact h

theorem L1533Shape : L1533Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1533Hlo : ∀ i, ((L1533Lo i).toQ : ℝ) ≤ ((L1533Cq i).toQ : ℝ) := by
  intro i
  have h : (L1533Lo i).toQ ≤ (L1533Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1533Hhi : ∀ i, ((L1533Cq i).toQ : ℝ) ≤ ((L1533Hi i).toQ : ℝ) := by
  intro i
  have h : (L1533Cq i).toQ ≤ (L1533Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1533Hwlo : ∀ i, ((L1533Cq i).toQ : ℝ) - ((L1533Lo i).toQ : ℝ) ≤ ((L1533Wq i).toQ : ℝ) := by
  intro i
  have h : (L1533Cq i).toQ - (L1533Lo i).toQ ≤ (L1533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1533Hwhi : ∀ i, ((L1533Hi i).toQ : ℝ) - ((L1533Cq i).toQ : ℝ) ≤ ((L1533Wq i).toQ : ℝ) := by
  intro i
  have h : (L1533Hi i).toQ - (L1533Cq i).toQ ≤ (L1533Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1533Ctx : NLCtx L1533Cert :=
  mkCtx L1533Cert L1533Hlo L1533Hhi L1533Hwlo L1533Hwhi

/-- **The packed terminal accepts `L1533`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1533Term : pCheckTerm L1533W L1533Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1533TermPos : ∀ x ∈ L1533Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1533Ctx) L1533W_le L1533W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1533Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1533Shape pshapes_len)
    L1533Shape hpos hfoldPS L1533Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1533Bank {x : Fin 6 → ℝ} (hx : x ∈ L1533Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1533TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1534 -/

def L1534Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L1534Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1534Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1534Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1534Cert : NLICert6 := mkRad2Cert L1534Lo L1534Hi L1534Cq L1534Wq

def L1534W : Fin 6 → PInt := rad2W L1534Cert

theorem L1534W_le : ∀ i, (L1534Cert.wq i).toQ ≤ (L1534W i).toQ := rad2W_le _

theorem L1534W_nonneg : ∀ i, 0 ≤ (L1534Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1534Wq i).toQ := by fin_cases i <;> norm_num [L1534Wq, QR.toQ]
  exact h

theorem L1534Shape : L1534Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1534Hlo : ∀ i, ((L1534Lo i).toQ : ℝ) ≤ ((L1534Cq i).toQ : ℝ) := by
  intro i
  have h : (L1534Lo i).toQ ≤ (L1534Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1534Hhi : ∀ i, ((L1534Cq i).toQ : ℝ) ≤ ((L1534Hi i).toQ : ℝ) := by
  intro i
  have h : (L1534Cq i).toQ ≤ (L1534Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1534Hwlo : ∀ i, ((L1534Cq i).toQ : ℝ) - ((L1534Lo i).toQ : ℝ) ≤ ((L1534Wq i).toQ : ℝ) := by
  intro i
  have h : (L1534Cq i).toQ - (L1534Lo i).toQ ≤ (L1534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1534Hwhi : ∀ i, ((L1534Hi i).toQ : ℝ) - ((L1534Cq i).toQ : ℝ) ≤ ((L1534Wq i).toQ : ℝ) := by
  intro i
  have h : (L1534Hi i).toQ - (L1534Cq i).toQ ≤ (L1534Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1534Ctx : NLCtx L1534Cert :=
  mkCtx L1534Cert L1534Hlo L1534Hhi L1534Hwlo L1534Hwhi

/-- **The packed terminal accepts `L1534`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1534Term : pCheckTerm L1534W L1534Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1534TermPos : ∀ x ∈ L1534Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1534Ctx) L1534W_le L1534W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1534Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1534Shape pshapes_len)
    L1534Shape hpos hfoldPS L1534Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1534Bank {x : Fin 6 → ℝ} (hx : x ∈ L1534Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1534TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1535 -/

def L1535Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1535Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1535Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1535Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1535Cert : NLICert6 := mkRad2Cert L1535Lo L1535Hi L1535Cq L1535Wq

def L1535W : Fin 6 → PInt := rad2W L1535Cert

theorem L1535W_le : ∀ i, (L1535Cert.wq i).toQ ≤ (L1535W i).toQ := rad2W_le _

theorem L1535W_nonneg : ∀ i, 0 ≤ (L1535Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1535Wq i).toQ := by fin_cases i <;> norm_num [L1535Wq, QR.toQ]
  exact h

theorem L1535Shape : L1535Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1535Hlo : ∀ i, ((L1535Lo i).toQ : ℝ) ≤ ((L1535Cq i).toQ : ℝ) := by
  intro i
  have h : (L1535Lo i).toQ ≤ (L1535Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1535Hhi : ∀ i, ((L1535Cq i).toQ : ℝ) ≤ ((L1535Hi i).toQ : ℝ) := by
  intro i
  have h : (L1535Cq i).toQ ≤ (L1535Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1535Hwlo : ∀ i, ((L1535Cq i).toQ : ℝ) - ((L1535Lo i).toQ : ℝ) ≤ ((L1535Wq i).toQ : ℝ) := by
  intro i
  have h : (L1535Cq i).toQ - (L1535Lo i).toQ ≤ (L1535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1535Hwhi : ∀ i, ((L1535Hi i).toQ : ℝ) - ((L1535Cq i).toQ : ℝ) ≤ ((L1535Wq i).toQ : ℝ) := by
  intro i
  have h : (L1535Hi i).toQ - (L1535Cq i).toQ ≤ (L1535Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1535Ctx : NLCtx L1535Cert :=
  mkCtx L1535Cert L1535Hlo L1535Hhi L1535Hwlo L1535Hwhi

/-- **The packed terminal accepts `L1535`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1535Term : pCheckTerm L1535W L1535Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1535TermPos : ∀ x ∈ L1535Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1535Ctx) L1535W_le L1535W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1535Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1535Shape pshapes_len)
    L1535Shape hpos hfoldPS L1535Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1535Bank {x : Fin 6 → ℝ} (hx : x ∈ L1535Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1535TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
