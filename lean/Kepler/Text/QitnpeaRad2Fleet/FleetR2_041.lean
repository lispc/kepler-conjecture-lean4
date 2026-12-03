/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_041 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0656 -/

def L0656Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0656Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0656Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0656Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0656Cert : NLICert6 := mkRad2Cert L0656Lo L0656Hi L0656Cq L0656Wq

def L0656W : Fin 6 → PInt := rad2W L0656Cert

theorem L0656W_le : ∀ i, (L0656Cert.wq i).toQ ≤ (L0656W i).toQ := rad2W_le _

theorem L0656W_nonneg : ∀ i, 0 ≤ (L0656Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0656Wq i).toQ := by fin_cases i <;> norm_num [L0656Wq, QR.toQ]
  exact h

theorem L0656Shape : L0656Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0656Hlo : ∀ i, ((L0656Lo i).toQ : ℝ) ≤ ((L0656Cq i).toQ : ℝ) := by
  intro i
  have h : (L0656Lo i).toQ ≤ (L0656Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0656Hhi : ∀ i, ((L0656Cq i).toQ : ℝ) ≤ ((L0656Hi i).toQ : ℝ) := by
  intro i
  have h : (L0656Cq i).toQ ≤ (L0656Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0656Hwlo : ∀ i, ((L0656Cq i).toQ : ℝ) - ((L0656Lo i).toQ : ℝ) ≤ ((L0656Wq i).toQ : ℝ) := by
  intro i
  have h : (L0656Cq i).toQ - (L0656Lo i).toQ ≤ (L0656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0656Hwhi : ∀ i, ((L0656Hi i).toQ : ℝ) - ((L0656Cq i).toQ : ℝ) ≤ ((L0656Wq i).toQ : ℝ) := by
  intro i
  have h : (L0656Hi i).toQ - (L0656Cq i).toQ ≤ (L0656Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0656Ctx : NLCtx L0656Cert :=
  mkCtx L0656Cert L0656Hlo L0656Hhi L0656Hwlo L0656Hwhi

/-- **The packed terminal accepts `L0656`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0656Term : pCheckTerm L0656W L0656Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0656TermPos : ∀ x ∈ L0656Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0656Ctx) L0656W_le L0656W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0656Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0656Shape pshapes_len)
    L0656Shape hpos hfoldPS L0656Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0656Bank {x : Fin 6 → ℝ} (hx : x ∈ L0656Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0656TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0657 -/

def L0657Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0657Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0657Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0657Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0657Cert : NLICert6 := mkRad2Cert L0657Lo L0657Hi L0657Cq L0657Wq

def L0657W : Fin 6 → PInt := rad2W L0657Cert

theorem L0657W_le : ∀ i, (L0657Cert.wq i).toQ ≤ (L0657W i).toQ := rad2W_le _

theorem L0657W_nonneg : ∀ i, 0 ≤ (L0657Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0657Wq i).toQ := by fin_cases i <;> norm_num [L0657Wq, QR.toQ]
  exact h

theorem L0657Shape : L0657Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0657Hlo : ∀ i, ((L0657Lo i).toQ : ℝ) ≤ ((L0657Cq i).toQ : ℝ) := by
  intro i
  have h : (L0657Lo i).toQ ≤ (L0657Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0657Hhi : ∀ i, ((L0657Cq i).toQ : ℝ) ≤ ((L0657Hi i).toQ : ℝ) := by
  intro i
  have h : (L0657Cq i).toQ ≤ (L0657Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0657Hwlo : ∀ i, ((L0657Cq i).toQ : ℝ) - ((L0657Lo i).toQ : ℝ) ≤ ((L0657Wq i).toQ : ℝ) := by
  intro i
  have h : (L0657Cq i).toQ - (L0657Lo i).toQ ≤ (L0657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0657Hwhi : ∀ i, ((L0657Hi i).toQ : ℝ) - ((L0657Cq i).toQ : ℝ) ≤ ((L0657Wq i).toQ : ℝ) := by
  intro i
  have h : (L0657Hi i).toQ - (L0657Cq i).toQ ≤ (L0657Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0657Ctx : NLCtx L0657Cert :=
  mkCtx L0657Cert L0657Hlo L0657Hhi L0657Hwlo L0657Hwhi

/-- **The packed terminal accepts `L0657`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0657Term : pCheckTerm L0657W L0657Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0657TermPos : ∀ x ∈ L0657Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0657Ctx) L0657W_le L0657W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0657Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0657Shape pshapes_len)
    L0657Shape hpos hfoldPS L0657Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0657Bank {x : Fin 6 → ℝ} (hx : x ∈ L0657Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0657TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0658 -/

def L0658Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0658Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0658Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0658Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0658Cert : NLICert6 := mkRad2Cert L0658Lo L0658Hi L0658Cq L0658Wq

def L0658W : Fin 6 → PInt := rad2W L0658Cert

theorem L0658W_le : ∀ i, (L0658Cert.wq i).toQ ≤ (L0658W i).toQ := rad2W_le _

theorem L0658W_nonneg : ∀ i, 0 ≤ (L0658Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0658Wq i).toQ := by fin_cases i <;> norm_num [L0658Wq, QR.toQ]
  exact h

theorem L0658Shape : L0658Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0658Hlo : ∀ i, ((L0658Lo i).toQ : ℝ) ≤ ((L0658Cq i).toQ : ℝ) := by
  intro i
  have h : (L0658Lo i).toQ ≤ (L0658Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0658Hhi : ∀ i, ((L0658Cq i).toQ : ℝ) ≤ ((L0658Hi i).toQ : ℝ) := by
  intro i
  have h : (L0658Cq i).toQ ≤ (L0658Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0658Hwlo : ∀ i, ((L0658Cq i).toQ : ℝ) - ((L0658Lo i).toQ : ℝ) ≤ ((L0658Wq i).toQ : ℝ) := by
  intro i
  have h : (L0658Cq i).toQ - (L0658Lo i).toQ ≤ (L0658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0658Hwhi : ∀ i, ((L0658Hi i).toQ : ℝ) - ((L0658Cq i).toQ : ℝ) ≤ ((L0658Wq i).toQ : ℝ) := by
  intro i
  have h : (L0658Hi i).toQ - (L0658Cq i).toQ ≤ (L0658Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0658Ctx : NLCtx L0658Cert :=
  mkCtx L0658Cert L0658Hlo L0658Hhi L0658Hwlo L0658Hwhi

/-- **The packed terminal accepts `L0658`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0658Term : pCheckTerm L0658W L0658Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0658TermPos : ∀ x ∈ L0658Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0658Ctx) L0658W_le L0658W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0658Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0658Shape pshapes_len)
    L0658Shape hpos hfoldPS L0658Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0658Bank {x : Fin 6 → ℝ} (hx : x ∈ L0658Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0658TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0659 -/

def L0659Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0659Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0659Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0659Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0659Cert : NLICert6 := mkRad2Cert L0659Lo L0659Hi L0659Cq L0659Wq

def L0659W : Fin 6 → PInt := rad2W L0659Cert

theorem L0659W_le : ∀ i, (L0659Cert.wq i).toQ ≤ (L0659W i).toQ := rad2W_le _

theorem L0659W_nonneg : ∀ i, 0 ≤ (L0659Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0659Wq i).toQ := by fin_cases i <;> norm_num [L0659Wq, QR.toQ]
  exact h

theorem L0659Shape : L0659Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0659Hlo : ∀ i, ((L0659Lo i).toQ : ℝ) ≤ ((L0659Cq i).toQ : ℝ) := by
  intro i
  have h : (L0659Lo i).toQ ≤ (L0659Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0659Hhi : ∀ i, ((L0659Cq i).toQ : ℝ) ≤ ((L0659Hi i).toQ : ℝ) := by
  intro i
  have h : (L0659Cq i).toQ ≤ (L0659Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0659Hwlo : ∀ i, ((L0659Cq i).toQ : ℝ) - ((L0659Lo i).toQ : ℝ) ≤ ((L0659Wq i).toQ : ℝ) := by
  intro i
  have h : (L0659Cq i).toQ - (L0659Lo i).toQ ≤ (L0659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0659Hwhi : ∀ i, ((L0659Hi i).toQ : ℝ) - ((L0659Cq i).toQ : ℝ) ≤ ((L0659Wq i).toQ : ℝ) := by
  intro i
  have h : (L0659Hi i).toQ - (L0659Cq i).toQ ≤ (L0659Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0659Ctx : NLCtx L0659Cert :=
  mkCtx L0659Cert L0659Hlo L0659Hhi L0659Hwlo L0659Hwhi

/-- **The packed terminal accepts `L0659`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0659Term : pCheckTerm L0659W L0659Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0659TermPos : ∀ x ∈ L0659Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0659Ctx) L0659W_le L0659W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0659Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0659Shape pshapes_len)
    L0659Shape hpos hfoldPS L0659Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0659Bank {x : Fin 6 → ℝ} (hx : x ∈ L0659Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0659TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0660 -/

def L0660Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0660Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0660Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0660Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0660Cert : NLICert6 := mkRad2Cert L0660Lo L0660Hi L0660Cq L0660Wq

def L0660W : Fin 6 → PInt := rad2W L0660Cert

theorem L0660W_le : ∀ i, (L0660Cert.wq i).toQ ≤ (L0660W i).toQ := rad2W_le _

theorem L0660W_nonneg : ∀ i, 0 ≤ (L0660Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0660Wq i).toQ := by fin_cases i <;> norm_num [L0660Wq, QR.toQ]
  exact h

theorem L0660Shape : L0660Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0660Hlo : ∀ i, ((L0660Lo i).toQ : ℝ) ≤ ((L0660Cq i).toQ : ℝ) := by
  intro i
  have h : (L0660Lo i).toQ ≤ (L0660Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0660Hhi : ∀ i, ((L0660Cq i).toQ : ℝ) ≤ ((L0660Hi i).toQ : ℝ) := by
  intro i
  have h : (L0660Cq i).toQ ≤ (L0660Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0660Hwlo : ∀ i, ((L0660Cq i).toQ : ℝ) - ((L0660Lo i).toQ : ℝ) ≤ ((L0660Wq i).toQ : ℝ) := by
  intro i
  have h : (L0660Cq i).toQ - (L0660Lo i).toQ ≤ (L0660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0660Hwhi : ∀ i, ((L0660Hi i).toQ : ℝ) - ((L0660Cq i).toQ : ℝ) ≤ ((L0660Wq i).toQ : ℝ) := by
  intro i
  have h : (L0660Hi i).toQ - (L0660Cq i).toQ ≤ (L0660Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0660Ctx : NLCtx L0660Cert :=
  mkCtx L0660Cert L0660Hlo L0660Hhi L0660Hwlo L0660Hwhi

/-- **The packed terminal accepts `L0660`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0660Term : pCheckTerm L0660W L0660Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0660TermPos : ∀ x ∈ L0660Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0660Ctx) L0660W_le L0660W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0660Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0660Shape pshapes_len)
    L0660Shape hpos hfoldPS L0660Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0660Bank {x : Fin 6 → ℝ} (hx : x ∈ L0660Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0660TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0661 -/

def L0661Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0661Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0661Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0661Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0661Cert : NLICert6 := mkRad2Cert L0661Lo L0661Hi L0661Cq L0661Wq

def L0661W : Fin 6 → PInt := rad2W L0661Cert

theorem L0661W_le : ∀ i, (L0661Cert.wq i).toQ ≤ (L0661W i).toQ := rad2W_le _

theorem L0661W_nonneg : ∀ i, 0 ≤ (L0661Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0661Wq i).toQ := by fin_cases i <;> norm_num [L0661Wq, QR.toQ]
  exact h

theorem L0661Shape : L0661Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0661Hlo : ∀ i, ((L0661Lo i).toQ : ℝ) ≤ ((L0661Cq i).toQ : ℝ) := by
  intro i
  have h : (L0661Lo i).toQ ≤ (L0661Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0661Hhi : ∀ i, ((L0661Cq i).toQ : ℝ) ≤ ((L0661Hi i).toQ : ℝ) := by
  intro i
  have h : (L0661Cq i).toQ ≤ (L0661Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0661Hwlo : ∀ i, ((L0661Cq i).toQ : ℝ) - ((L0661Lo i).toQ : ℝ) ≤ ((L0661Wq i).toQ : ℝ) := by
  intro i
  have h : (L0661Cq i).toQ - (L0661Lo i).toQ ≤ (L0661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0661Hwhi : ∀ i, ((L0661Hi i).toQ : ℝ) - ((L0661Cq i).toQ : ℝ) ≤ ((L0661Wq i).toQ : ℝ) := by
  intro i
  have h : (L0661Hi i).toQ - (L0661Cq i).toQ ≤ (L0661Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0661Ctx : NLCtx L0661Cert :=
  mkCtx L0661Cert L0661Hlo L0661Hhi L0661Hwlo L0661Hwhi

/-- **The packed terminal accepts `L0661`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0661Term : pCheckTerm L0661W L0661Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0661TermPos : ∀ x ∈ L0661Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0661Ctx) L0661W_le L0661W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0661Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0661Shape pshapes_len)
    L0661Shape hpos hfoldPS L0661Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0661Bank {x : Fin 6 → ℝ} (hx : x ∈ L0661Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0661TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0662 -/

def L0662Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0662Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0662Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0662Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0662Cert : NLICert6 := mkRad2Cert L0662Lo L0662Hi L0662Cq L0662Wq

def L0662W : Fin 6 → PInt := rad2W L0662Cert

theorem L0662W_le : ∀ i, (L0662Cert.wq i).toQ ≤ (L0662W i).toQ := rad2W_le _

theorem L0662W_nonneg : ∀ i, 0 ≤ (L0662Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0662Wq i).toQ := by fin_cases i <;> norm_num [L0662Wq, QR.toQ]
  exact h

theorem L0662Shape : L0662Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0662Hlo : ∀ i, ((L0662Lo i).toQ : ℝ) ≤ ((L0662Cq i).toQ : ℝ) := by
  intro i
  have h : (L0662Lo i).toQ ≤ (L0662Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0662Hhi : ∀ i, ((L0662Cq i).toQ : ℝ) ≤ ((L0662Hi i).toQ : ℝ) := by
  intro i
  have h : (L0662Cq i).toQ ≤ (L0662Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0662Hwlo : ∀ i, ((L0662Cq i).toQ : ℝ) - ((L0662Lo i).toQ : ℝ) ≤ ((L0662Wq i).toQ : ℝ) := by
  intro i
  have h : (L0662Cq i).toQ - (L0662Lo i).toQ ≤ (L0662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0662Hwhi : ∀ i, ((L0662Hi i).toQ : ℝ) - ((L0662Cq i).toQ : ℝ) ≤ ((L0662Wq i).toQ : ℝ) := by
  intro i
  have h : (L0662Hi i).toQ - (L0662Cq i).toQ ≤ (L0662Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0662Ctx : NLCtx L0662Cert :=
  mkCtx L0662Cert L0662Hlo L0662Hhi L0662Hwlo L0662Hwhi

/-- **The packed terminal accepts `L0662`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0662Term : pCheckTerm L0662W L0662Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0662TermPos : ∀ x ∈ L0662Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0662Ctx) L0662W_le L0662W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0662Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0662Shape pshapes_len)
    L0662Shape hpos hfoldPS L0662Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0662Bank {x : Fin 6 → ℝ} (hx : x ∈ L0662Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0662TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0663 -/

def L0663Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0663Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0663Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0663Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0663Cert : NLICert6 := mkRad2Cert L0663Lo L0663Hi L0663Cq L0663Wq

def L0663W : Fin 6 → PInt := rad2W L0663Cert

theorem L0663W_le : ∀ i, (L0663Cert.wq i).toQ ≤ (L0663W i).toQ := rad2W_le _

theorem L0663W_nonneg : ∀ i, 0 ≤ (L0663Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0663Wq i).toQ := by fin_cases i <;> norm_num [L0663Wq, QR.toQ]
  exact h

theorem L0663Shape : L0663Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0663Hlo : ∀ i, ((L0663Lo i).toQ : ℝ) ≤ ((L0663Cq i).toQ : ℝ) := by
  intro i
  have h : (L0663Lo i).toQ ≤ (L0663Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0663Hhi : ∀ i, ((L0663Cq i).toQ : ℝ) ≤ ((L0663Hi i).toQ : ℝ) := by
  intro i
  have h : (L0663Cq i).toQ ≤ (L0663Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0663Hwlo : ∀ i, ((L0663Cq i).toQ : ℝ) - ((L0663Lo i).toQ : ℝ) ≤ ((L0663Wq i).toQ : ℝ) := by
  intro i
  have h : (L0663Cq i).toQ - (L0663Lo i).toQ ≤ (L0663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0663Hwhi : ∀ i, ((L0663Hi i).toQ : ℝ) - ((L0663Cq i).toQ : ℝ) ≤ ((L0663Wq i).toQ : ℝ) := by
  intro i
  have h : (L0663Hi i).toQ - (L0663Cq i).toQ ≤ (L0663Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0663Ctx : NLCtx L0663Cert :=
  mkCtx L0663Cert L0663Hlo L0663Hhi L0663Hwlo L0663Hwhi

/-- **The packed terminal accepts `L0663`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0663Term : pCheckTerm L0663W L0663Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0663TermPos : ∀ x ∈ L0663Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0663Ctx) L0663W_le L0663W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0663Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0663Shape pshapes_len)
    L0663Shape hpos hfoldPS L0663Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0663Bank {x : Fin 6 → ℝ} (hx : x ∈ L0663Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0663TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0664 -/

def L0664Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0664Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0664Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0664Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0664Cert : NLICert6 := mkRad2Cert L0664Lo L0664Hi L0664Cq L0664Wq

def L0664W : Fin 6 → PInt := rad2W L0664Cert

theorem L0664W_le : ∀ i, (L0664Cert.wq i).toQ ≤ (L0664W i).toQ := rad2W_le _

theorem L0664W_nonneg : ∀ i, 0 ≤ (L0664Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0664Wq i).toQ := by fin_cases i <;> norm_num [L0664Wq, QR.toQ]
  exact h

theorem L0664Shape : L0664Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0664Hlo : ∀ i, ((L0664Lo i).toQ : ℝ) ≤ ((L0664Cq i).toQ : ℝ) := by
  intro i
  have h : (L0664Lo i).toQ ≤ (L0664Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0664Hhi : ∀ i, ((L0664Cq i).toQ : ℝ) ≤ ((L0664Hi i).toQ : ℝ) := by
  intro i
  have h : (L0664Cq i).toQ ≤ (L0664Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0664Hwlo : ∀ i, ((L0664Cq i).toQ : ℝ) - ((L0664Lo i).toQ : ℝ) ≤ ((L0664Wq i).toQ : ℝ) := by
  intro i
  have h : (L0664Cq i).toQ - (L0664Lo i).toQ ≤ (L0664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0664Hwhi : ∀ i, ((L0664Hi i).toQ : ℝ) - ((L0664Cq i).toQ : ℝ) ≤ ((L0664Wq i).toQ : ℝ) := by
  intro i
  have h : (L0664Hi i).toQ - (L0664Cq i).toQ ≤ (L0664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0664Ctx : NLCtx L0664Cert :=
  mkCtx L0664Cert L0664Hlo L0664Hhi L0664Hwlo L0664Hwhi

/-- **The packed terminal accepts `L0664`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0664Term : pCheckTerm L0664W L0664Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0664TermPos : ∀ x ∈ L0664Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0664Ctx) L0664W_le L0664W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0664Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0664Shape pshapes_len)
    L0664Shape hpos hfoldPS L0664Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0664Bank {x : Fin 6 → ℝ} (hx : x ∈ L0664Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0664TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0665 -/

def L0665Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0665Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0665Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0665Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0665Cert : NLICert6 := mkRad2Cert L0665Lo L0665Hi L0665Cq L0665Wq

def L0665W : Fin 6 → PInt := rad2W L0665Cert

theorem L0665W_le : ∀ i, (L0665Cert.wq i).toQ ≤ (L0665W i).toQ := rad2W_le _

theorem L0665W_nonneg : ∀ i, 0 ≤ (L0665Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0665Wq i).toQ := by fin_cases i <;> norm_num [L0665Wq, QR.toQ]
  exact h

theorem L0665Shape : L0665Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0665Hlo : ∀ i, ((L0665Lo i).toQ : ℝ) ≤ ((L0665Cq i).toQ : ℝ) := by
  intro i
  have h : (L0665Lo i).toQ ≤ (L0665Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0665Hhi : ∀ i, ((L0665Cq i).toQ : ℝ) ≤ ((L0665Hi i).toQ : ℝ) := by
  intro i
  have h : (L0665Cq i).toQ ≤ (L0665Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0665Hwlo : ∀ i, ((L0665Cq i).toQ : ℝ) - ((L0665Lo i).toQ : ℝ) ≤ ((L0665Wq i).toQ : ℝ) := by
  intro i
  have h : (L0665Cq i).toQ - (L0665Lo i).toQ ≤ (L0665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0665Hwhi : ∀ i, ((L0665Hi i).toQ : ℝ) - ((L0665Cq i).toQ : ℝ) ≤ ((L0665Wq i).toQ : ℝ) := by
  intro i
  have h : (L0665Hi i).toQ - (L0665Cq i).toQ ≤ (L0665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0665Ctx : NLCtx L0665Cert :=
  mkCtx L0665Cert L0665Hlo L0665Hhi L0665Hwlo L0665Hwhi

/-- **The packed terminal accepts `L0665`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0665Term : pCheckTerm L0665W L0665Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0665TermPos : ∀ x ∈ L0665Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0665Ctx) L0665W_le L0665W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0665Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0665Shape pshapes_len)
    L0665Shape hpos hfoldPS L0665Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0665Bank {x : Fin 6 → ℝ} (hx : x ∈ L0665Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0665TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0666 -/

def L0666Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0666Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0666Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0666Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0666Cert : NLICert6 := mkRad2Cert L0666Lo L0666Hi L0666Cq L0666Wq

def L0666W : Fin 6 → PInt := rad2W L0666Cert

theorem L0666W_le : ∀ i, (L0666Cert.wq i).toQ ≤ (L0666W i).toQ := rad2W_le _

theorem L0666W_nonneg : ∀ i, 0 ≤ (L0666Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0666Wq i).toQ := by fin_cases i <;> norm_num [L0666Wq, QR.toQ]
  exact h

theorem L0666Shape : L0666Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0666Hlo : ∀ i, ((L0666Lo i).toQ : ℝ) ≤ ((L0666Cq i).toQ : ℝ) := by
  intro i
  have h : (L0666Lo i).toQ ≤ (L0666Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0666Hhi : ∀ i, ((L0666Cq i).toQ : ℝ) ≤ ((L0666Hi i).toQ : ℝ) := by
  intro i
  have h : (L0666Cq i).toQ ≤ (L0666Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0666Hwlo : ∀ i, ((L0666Cq i).toQ : ℝ) - ((L0666Lo i).toQ : ℝ) ≤ ((L0666Wq i).toQ : ℝ) := by
  intro i
  have h : (L0666Cq i).toQ - (L0666Lo i).toQ ≤ (L0666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0666Hwhi : ∀ i, ((L0666Hi i).toQ : ℝ) - ((L0666Cq i).toQ : ℝ) ≤ ((L0666Wq i).toQ : ℝ) := by
  intro i
  have h : (L0666Hi i).toQ - (L0666Cq i).toQ ≤ (L0666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0666Ctx : NLCtx L0666Cert :=
  mkCtx L0666Cert L0666Hlo L0666Hhi L0666Hwlo L0666Hwhi

/-- **The packed terminal accepts `L0666`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0666Term : pCheckTerm L0666W L0666Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0666TermPos : ∀ x ∈ L0666Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0666Ctx) L0666W_le L0666W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0666Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0666Shape pshapes_len)
    L0666Shape hpos hfoldPS L0666Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0666Bank {x : Fin 6 → ℝ} (hx : x ∈ L0666Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0666TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0667 -/

def L0667Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0667Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0667Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0667Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0667Cert : NLICert6 := mkRad2Cert L0667Lo L0667Hi L0667Cq L0667Wq

def L0667W : Fin 6 → PInt := rad2W L0667Cert

theorem L0667W_le : ∀ i, (L0667Cert.wq i).toQ ≤ (L0667W i).toQ := rad2W_le _

theorem L0667W_nonneg : ∀ i, 0 ≤ (L0667Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0667Wq i).toQ := by fin_cases i <;> norm_num [L0667Wq, QR.toQ]
  exact h

theorem L0667Shape : L0667Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0667Hlo : ∀ i, ((L0667Lo i).toQ : ℝ) ≤ ((L0667Cq i).toQ : ℝ) := by
  intro i
  have h : (L0667Lo i).toQ ≤ (L0667Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0667Hhi : ∀ i, ((L0667Cq i).toQ : ℝ) ≤ ((L0667Hi i).toQ : ℝ) := by
  intro i
  have h : (L0667Cq i).toQ ≤ (L0667Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0667Hwlo : ∀ i, ((L0667Cq i).toQ : ℝ) - ((L0667Lo i).toQ : ℝ) ≤ ((L0667Wq i).toQ : ℝ) := by
  intro i
  have h : (L0667Cq i).toQ - (L0667Lo i).toQ ≤ (L0667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0667Hwhi : ∀ i, ((L0667Hi i).toQ : ℝ) - ((L0667Cq i).toQ : ℝ) ≤ ((L0667Wq i).toQ : ℝ) := by
  intro i
  have h : (L0667Hi i).toQ - (L0667Cq i).toQ ≤ (L0667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0667Ctx : NLCtx L0667Cert :=
  mkCtx L0667Cert L0667Hlo L0667Hhi L0667Hwlo L0667Hwhi

/-- **The packed terminal accepts `L0667`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0667Term : pCheckTerm L0667W L0667Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0667TermPos : ∀ x ∈ L0667Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0667Ctx) L0667W_le L0667W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0667Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0667Shape pshapes_len)
    L0667Shape hpos hfoldPS L0667Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0667Bank {x : Fin 6 → ℝ} (hx : x ∈ L0667Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0667TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0668 -/

def L0668Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0668Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0668Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0668Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0668Cert : NLICert6 := mkRad2Cert L0668Lo L0668Hi L0668Cq L0668Wq

def L0668W : Fin 6 → PInt := rad2W L0668Cert

theorem L0668W_le : ∀ i, (L0668Cert.wq i).toQ ≤ (L0668W i).toQ := rad2W_le _

theorem L0668W_nonneg : ∀ i, 0 ≤ (L0668Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0668Wq i).toQ := by fin_cases i <;> norm_num [L0668Wq, QR.toQ]
  exact h

theorem L0668Shape : L0668Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0668Hlo : ∀ i, ((L0668Lo i).toQ : ℝ) ≤ ((L0668Cq i).toQ : ℝ) := by
  intro i
  have h : (L0668Lo i).toQ ≤ (L0668Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0668Hhi : ∀ i, ((L0668Cq i).toQ : ℝ) ≤ ((L0668Hi i).toQ : ℝ) := by
  intro i
  have h : (L0668Cq i).toQ ≤ (L0668Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0668Hwlo : ∀ i, ((L0668Cq i).toQ : ℝ) - ((L0668Lo i).toQ : ℝ) ≤ ((L0668Wq i).toQ : ℝ) := by
  intro i
  have h : (L0668Cq i).toQ - (L0668Lo i).toQ ≤ (L0668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0668Hwhi : ∀ i, ((L0668Hi i).toQ : ℝ) - ((L0668Cq i).toQ : ℝ) ≤ ((L0668Wq i).toQ : ℝ) := by
  intro i
  have h : (L0668Hi i).toQ - (L0668Cq i).toQ ≤ (L0668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0668Ctx : NLCtx L0668Cert :=
  mkCtx L0668Cert L0668Hlo L0668Hhi L0668Hwlo L0668Hwhi

/-- **The packed terminal accepts `L0668`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0668Term : pCheckTerm L0668W L0668Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0668TermPos : ∀ x ∈ L0668Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0668Ctx) L0668W_le L0668W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0668Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0668Shape pshapes_len)
    L0668Shape hpos hfoldPS L0668Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0668Bank {x : Fin 6 → ℝ} (hx : x ∈ L0668Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0668TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0669 -/

def L0669Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0669Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0669Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0669Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0669Cert : NLICert6 := mkRad2Cert L0669Lo L0669Hi L0669Cq L0669Wq

def L0669W : Fin 6 → PInt := rad2W L0669Cert

theorem L0669W_le : ∀ i, (L0669Cert.wq i).toQ ≤ (L0669W i).toQ := rad2W_le _

theorem L0669W_nonneg : ∀ i, 0 ≤ (L0669Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0669Wq i).toQ := by fin_cases i <;> norm_num [L0669Wq, QR.toQ]
  exact h

theorem L0669Shape : L0669Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0669Hlo : ∀ i, ((L0669Lo i).toQ : ℝ) ≤ ((L0669Cq i).toQ : ℝ) := by
  intro i
  have h : (L0669Lo i).toQ ≤ (L0669Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0669Hhi : ∀ i, ((L0669Cq i).toQ : ℝ) ≤ ((L0669Hi i).toQ : ℝ) := by
  intro i
  have h : (L0669Cq i).toQ ≤ (L0669Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0669Hwlo : ∀ i, ((L0669Cq i).toQ : ℝ) - ((L0669Lo i).toQ : ℝ) ≤ ((L0669Wq i).toQ : ℝ) := by
  intro i
  have h : (L0669Cq i).toQ - (L0669Lo i).toQ ≤ (L0669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0669Hwhi : ∀ i, ((L0669Hi i).toQ : ℝ) - ((L0669Cq i).toQ : ℝ) ≤ ((L0669Wq i).toQ : ℝ) := by
  intro i
  have h : (L0669Hi i).toQ - (L0669Cq i).toQ ≤ (L0669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0669Ctx : NLCtx L0669Cert :=
  mkCtx L0669Cert L0669Hlo L0669Hhi L0669Hwlo L0669Hwhi

/-- **The packed terminal accepts `L0669`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0669Term : pCheckTerm L0669W L0669Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0669TermPos : ∀ x ∈ L0669Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0669Ctx) L0669W_le L0669W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0669Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0669Shape pshapes_len)
    L0669Shape hpos hfoldPS L0669Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0669Bank {x : Fin 6 → ℝ} (hx : x ∈ L0669Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0669TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0670 -/

def L0670Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0670Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0670Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0670Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0670Cert : NLICert6 := mkRad2Cert L0670Lo L0670Hi L0670Cq L0670Wq

def L0670W : Fin 6 → PInt := rad2W L0670Cert

theorem L0670W_le : ∀ i, (L0670Cert.wq i).toQ ≤ (L0670W i).toQ := rad2W_le _

theorem L0670W_nonneg : ∀ i, 0 ≤ (L0670Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0670Wq i).toQ := by fin_cases i <;> norm_num [L0670Wq, QR.toQ]
  exact h

theorem L0670Shape : L0670Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0670Hlo : ∀ i, ((L0670Lo i).toQ : ℝ) ≤ ((L0670Cq i).toQ : ℝ) := by
  intro i
  have h : (L0670Lo i).toQ ≤ (L0670Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0670Hhi : ∀ i, ((L0670Cq i).toQ : ℝ) ≤ ((L0670Hi i).toQ : ℝ) := by
  intro i
  have h : (L0670Cq i).toQ ≤ (L0670Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0670Hwlo : ∀ i, ((L0670Cq i).toQ : ℝ) - ((L0670Lo i).toQ : ℝ) ≤ ((L0670Wq i).toQ : ℝ) := by
  intro i
  have h : (L0670Cq i).toQ - (L0670Lo i).toQ ≤ (L0670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0670Hwhi : ∀ i, ((L0670Hi i).toQ : ℝ) - ((L0670Cq i).toQ : ℝ) ≤ ((L0670Wq i).toQ : ℝ) := by
  intro i
  have h : (L0670Hi i).toQ - (L0670Cq i).toQ ≤ (L0670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0670Ctx : NLCtx L0670Cert :=
  mkCtx L0670Cert L0670Hlo L0670Hhi L0670Hwlo L0670Hwhi

/-- **The packed terminal accepts `L0670`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0670Term : pCheckTerm L0670W L0670Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0670TermPos : ∀ x ∈ L0670Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0670Ctx) L0670W_le L0670W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0670Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0670Shape pshapes_len)
    L0670Shape hpos hfoldPS L0670Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0670Bank {x : Fin 6 → ℝ} (hx : x ∈ L0670Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0670TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0671 -/

def L0671Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0671Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0671Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0671Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0671Cert : NLICert6 := mkRad2Cert L0671Lo L0671Hi L0671Cq L0671Wq

def L0671W : Fin 6 → PInt := rad2W L0671Cert

theorem L0671W_le : ∀ i, (L0671Cert.wq i).toQ ≤ (L0671W i).toQ := rad2W_le _

theorem L0671W_nonneg : ∀ i, 0 ≤ (L0671Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0671Wq i).toQ := by fin_cases i <;> norm_num [L0671Wq, QR.toQ]
  exact h

theorem L0671Shape : L0671Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0671Hlo : ∀ i, ((L0671Lo i).toQ : ℝ) ≤ ((L0671Cq i).toQ : ℝ) := by
  intro i
  have h : (L0671Lo i).toQ ≤ (L0671Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0671Hhi : ∀ i, ((L0671Cq i).toQ : ℝ) ≤ ((L0671Hi i).toQ : ℝ) := by
  intro i
  have h : (L0671Cq i).toQ ≤ (L0671Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0671Hwlo : ∀ i, ((L0671Cq i).toQ : ℝ) - ((L0671Lo i).toQ : ℝ) ≤ ((L0671Wq i).toQ : ℝ) := by
  intro i
  have h : (L0671Cq i).toQ - (L0671Lo i).toQ ≤ (L0671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0671Hwhi : ∀ i, ((L0671Hi i).toQ : ℝ) - ((L0671Cq i).toQ : ℝ) ≤ ((L0671Wq i).toQ : ℝ) := by
  intro i
  have h : (L0671Hi i).toQ - (L0671Cq i).toQ ≤ (L0671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0671Ctx : NLCtx L0671Cert :=
  mkCtx L0671Cert L0671Hlo L0671Hhi L0671Hwlo L0671Hwhi

/-- **The packed terminal accepts `L0671`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0671Term : pCheckTerm L0671W L0671Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0671TermPos : ∀ x ∈ L0671Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0671Ctx) L0671W_le L0671W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0671Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0671Shape pshapes_len)
    L0671Shape hpos hfoldPS L0671Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0671Bank {x : Fin 6 → ℝ} (hx : x ∈ L0671Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0671TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
