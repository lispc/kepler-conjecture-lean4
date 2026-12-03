/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_045 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0720 -/

def L0720Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0720Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0720Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0720Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0720Cert : NLICert6 := mkRad2Cert L0720Lo L0720Hi L0720Cq L0720Wq

def L0720W : Fin 6 → PInt := rad2W L0720Cert

theorem L0720W_le : ∀ i, (L0720Cert.wq i).toQ ≤ (L0720W i).toQ := rad2W_le _

theorem L0720W_nonneg : ∀ i, 0 ≤ (L0720Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0720Wq i).toQ := by fin_cases i <;> norm_num [L0720Wq, QR.toQ]
  exact h

theorem L0720Shape : L0720Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0720Hlo : ∀ i, ((L0720Lo i).toQ : ℝ) ≤ ((L0720Cq i).toQ : ℝ) := by
  intro i
  have h : (L0720Lo i).toQ ≤ (L0720Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0720Hhi : ∀ i, ((L0720Cq i).toQ : ℝ) ≤ ((L0720Hi i).toQ : ℝ) := by
  intro i
  have h : (L0720Cq i).toQ ≤ (L0720Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0720Hwlo : ∀ i, ((L0720Cq i).toQ : ℝ) - ((L0720Lo i).toQ : ℝ) ≤ ((L0720Wq i).toQ : ℝ) := by
  intro i
  have h : (L0720Cq i).toQ - (L0720Lo i).toQ ≤ (L0720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0720Hwhi : ∀ i, ((L0720Hi i).toQ : ℝ) - ((L0720Cq i).toQ : ℝ) ≤ ((L0720Wq i).toQ : ℝ) := by
  intro i
  have h : (L0720Hi i).toQ - (L0720Cq i).toQ ≤ (L0720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0720Ctx : NLCtx L0720Cert :=
  mkCtx L0720Cert L0720Hlo L0720Hhi L0720Hwlo L0720Hwhi

/-- **The packed terminal accepts `L0720`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0720Term : pCheckTerm L0720W L0720Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0720TermPos : ∀ x ∈ L0720Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0720Ctx) L0720W_le L0720W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0720Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0720Shape pshapes_len)
    L0720Shape hpos hfoldPS L0720Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0720Bank {x : Fin 6 → ℝ} (hx : x ∈ L0720Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0720TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0721 -/

def L0721Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0721Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0721Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0721Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0721Cert : NLICert6 := mkRad2Cert L0721Lo L0721Hi L0721Cq L0721Wq

def L0721W : Fin 6 → PInt := rad2W L0721Cert

theorem L0721W_le : ∀ i, (L0721Cert.wq i).toQ ≤ (L0721W i).toQ := rad2W_le _

theorem L0721W_nonneg : ∀ i, 0 ≤ (L0721Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0721Wq i).toQ := by fin_cases i <;> norm_num [L0721Wq, QR.toQ]
  exact h

theorem L0721Shape : L0721Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0721Hlo : ∀ i, ((L0721Lo i).toQ : ℝ) ≤ ((L0721Cq i).toQ : ℝ) := by
  intro i
  have h : (L0721Lo i).toQ ≤ (L0721Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0721Hhi : ∀ i, ((L0721Cq i).toQ : ℝ) ≤ ((L0721Hi i).toQ : ℝ) := by
  intro i
  have h : (L0721Cq i).toQ ≤ (L0721Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0721Hwlo : ∀ i, ((L0721Cq i).toQ : ℝ) - ((L0721Lo i).toQ : ℝ) ≤ ((L0721Wq i).toQ : ℝ) := by
  intro i
  have h : (L0721Cq i).toQ - (L0721Lo i).toQ ≤ (L0721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0721Hwhi : ∀ i, ((L0721Hi i).toQ : ℝ) - ((L0721Cq i).toQ : ℝ) ≤ ((L0721Wq i).toQ : ℝ) := by
  intro i
  have h : (L0721Hi i).toQ - (L0721Cq i).toQ ≤ (L0721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0721Ctx : NLCtx L0721Cert :=
  mkCtx L0721Cert L0721Hlo L0721Hhi L0721Hwlo L0721Hwhi

/-- **The packed terminal accepts `L0721`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0721Term : pCheckTerm L0721W L0721Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0721TermPos : ∀ x ∈ L0721Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0721Ctx) L0721W_le L0721W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0721Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0721Shape pshapes_len)
    L0721Shape hpos hfoldPS L0721Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0721Bank {x : Fin 6 → ℝ} (hx : x ∈ L0721Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0721TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0722 -/

def L0722Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0722Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0722Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0722Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0722Cert : NLICert6 := mkRad2Cert L0722Lo L0722Hi L0722Cq L0722Wq

def L0722W : Fin 6 → PInt := rad2W L0722Cert

theorem L0722W_le : ∀ i, (L0722Cert.wq i).toQ ≤ (L0722W i).toQ := rad2W_le _

theorem L0722W_nonneg : ∀ i, 0 ≤ (L0722Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0722Wq i).toQ := by fin_cases i <;> norm_num [L0722Wq, QR.toQ]
  exact h

theorem L0722Shape : L0722Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0722Hlo : ∀ i, ((L0722Lo i).toQ : ℝ) ≤ ((L0722Cq i).toQ : ℝ) := by
  intro i
  have h : (L0722Lo i).toQ ≤ (L0722Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0722Hhi : ∀ i, ((L0722Cq i).toQ : ℝ) ≤ ((L0722Hi i).toQ : ℝ) := by
  intro i
  have h : (L0722Cq i).toQ ≤ (L0722Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0722Hwlo : ∀ i, ((L0722Cq i).toQ : ℝ) - ((L0722Lo i).toQ : ℝ) ≤ ((L0722Wq i).toQ : ℝ) := by
  intro i
  have h : (L0722Cq i).toQ - (L0722Lo i).toQ ≤ (L0722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0722Hwhi : ∀ i, ((L0722Hi i).toQ : ℝ) - ((L0722Cq i).toQ : ℝ) ≤ ((L0722Wq i).toQ : ℝ) := by
  intro i
  have h : (L0722Hi i).toQ - (L0722Cq i).toQ ≤ (L0722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0722Ctx : NLCtx L0722Cert :=
  mkCtx L0722Cert L0722Hlo L0722Hhi L0722Hwlo L0722Hwhi

/-- **The packed terminal accepts `L0722`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0722Term : pCheckTerm L0722W L0722Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0722TermPos : ∀ x ∈ L0722Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0722Ctx) L0722W_le L0722W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0722Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0722Shape pshapes_len)
    L0722Shape hpos hfoldPS L0722Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0722Bank {x : Fin 6 → ℝ} (hx : x ∈ L0722Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0722TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0723 -/

def L0723Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0723Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0723Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0723Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0723Cert : NLICert6 := mkRad2Cert L0723Lo L0723Hi L0723Cq L0723Wq

def L0723W : Fin 6 → PInt := rad2W L0723Cert

theorem L0723W_le : ∀ i, (L0723Cert.wq i).toQ ≤ (L0723W i).toQ := rad2W_le _

theorem L0723W_nonneg : ∀ i, 0 ≤ (L0723Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0723Wq i).toQ := by fin_cases i <;> norm_num [L0723Wq, QR.toQ]
  exact h

theorem L0723Shape : L0723Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0723Hlo : ∀ i, ((L0723Lo i).toQ : ℝ) ≤ ((L0723Cq i).toQ : ℝ) := by
  intro i
  have h : (L0723Lo i).toQ ≤ (L0723Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0723Hhi : ∀ i, ((L0723Cq i).toQ : ℝ) ≤ ((L0723Hi i).toQ : ℝ) := by
  intro i
  have h : (L0723Cq i).toQ ≤ (L0723Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0723Hwlo : ∀ i, ((L0723Cq i).toQ : ℝ) - ((L0723Lo i).toQ : ℝ) ≤ ((L0723Wq i).toQ : ℝ) := by
  intro i
  have h : (L0723Cq i).toQ - (L0723Lo i).toQ ≤ (L0723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0723Hwhi : ∀ i, ((L0723Hi i).toQ : ℝ) - ((L0723Cq i).toQ : ℝ) ≤ ((L0723Wq i).toQ : ℝ) := by
  intro i
  have h : (L0723Hi i).toQ - (L0723Cq i).toQ ≤ (L0723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0723Ctx : NLCtx L0723Cert :=
  mkCtx L0723Cert L0723Hlo L0723Hhi L0723Hwlo L0723Hwhi

/-- **The packed terminal accepts `L0723`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0723Term : pCheckTerm L0723W L0723Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0723TermPos : ∀ x ∈ L0723Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0723Ctx) L0723W_le L0723W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0723Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0723Shape pshapes_len)
    L0723Shape hpos hfoldPS L0723Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0723Bank {x : Fin 6 → ℝ} (hx : x ∈ L0723Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0723TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0724 -/

def L0724Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0724Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0724Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0724Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0724Cert : NLICert6 := mkRad2Cert L0724Lo L0724Hi L0724Cq L0724Wq

def L0724W : Fin 6 → PInt := rad2W L0724Cert

theorem L0724W_le : ∀ i, (L0724Cert.wq i).toQ ≤ (L0724W i).toQ := rad2W_le _

theorem L0724W_nonneg : ∀ i, 0 ≤ (L0724Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0724Wq i).toQ := by fin_cases i <;> norm_num [L0724Wq, QR.toQ]
  exact h

theorem L0724Shape : L0724Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0724Hlo : ∀ i, ((L0724Lo i).toQ : ℝ) ≤ ((L0724Cq i).toQ : ℝ) := by
  intro i
  have h : (L0724Lo i).toQ ≤ (L0724Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0724Hhi : ∀ i, ((L0724Cq i).toQ : ℝ) ≤ ((L0724Hi i).toQ : ℝ) := by
  intro i
  have h : (L0724Cq i).toQ ≤ (L0724Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0724Hwlo : ∀ i, ((L0724Cq i).toQ : ℝ) - ((L0724Lo i).toQ : ℝ) ≤ ((L0724Wq i).toQ : ℝ) := by
  intro i
  have h : (L0724Cq i).toQ - (L0724Lo i).toQ ≤ (L0724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0724Hwhi : ∀ i, ((L0724Hi i).toQ : ℝ) - ((L0724Cq i).toQ : ℝ) ≤ ((L0724Wq i).toQ : ℝ) := by
  intro i
  have h : (L0724Hi i).toQ - (L0724Cq i).toQ ≤ (L0724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0724Ctx : NLCtx L0724Cert :=
  mkCtx L0724Cert L0724Hlo L0724Hhi L0724Hwlo L0724Hwhi

/-- **The packed terminal accepts `L0724`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0724Term : pCheckTerm L0724W L0724Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0724TermPos : ∀ x ∈ L0724Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0724Ctx) L0724W_le L0724W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0724Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0724Shape pshapes_len)
    L0724Shape hpos hfoldPS L0724Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0724Bank {x : Fin 6 → ℝ} (hx : x ∈ L0724Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0724TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0725 -/

def L0725Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0725Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0725Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0725Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0725Cert : NLICert6 := mkRad2Cert L0725Lo L0725Hi L0725Cq L0725Wq

def L0725W : Fin 6 → PInt := rad2W L0725Cert

theorem L0725W_le : ∀ i, (L0725Cert.wq i).toQ ≤ (L0725W i).toQ := rad2W_le _

theorem L0725W_nonneg : ∀ i, 0 ≤ (L0725Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0725Wq i).toQ := by fin_cases i <;> norm_num [L0725Wq, QR.toQ]
  exact h

theorem L0725Shape : L0725Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0725Hlo : ∀ i, ((L0725Lo i).toQ : ℝ) ≤ ((L0725Cq i).toQ : ℝ) := by
  intro i
  have h : (L0725Lo i).toQ ≤ (L0725Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0725Hhi : ∀ i, ((L0725Cq i).toQ : ℝ) ≤ ((L0725Hi i).toQ : ℝ) := by
  intro i
  have h : (L0725Cq i).toQ ≤ (L0725Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0725Hwlo : ∀ i, ((L0725Cq i).toQ : ℝ) - ((L0725Lo i).toQ : ℝ) ≤ ((L0725Wq i).toQ : ℝ) := by
  intro i
  have h : (L0725Cq i).toQ - (L0725Lo i).toQ ≤ (L0725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0725Hwhi : ∀ i, ((L0725Hi i).toQ : ℝ) - ((L0725Cq i).toQ : ℝ) ≤ ((L0725Wq i).toQ : ℝ) := by
  intro i
  have h : (L0725Hi i).toQ - (L0725Cq i).toQ ≤ (L0725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0725Ctx : NLCtx L0725Cert :=
  mkCtx L0725Cert L0725Hlo L0725Hhi L0725Hwlo L0725Hwhi

/-- **The packed terminal accepts `L0725`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0725Term : pCheckTerm L0725W L0725Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0725TermPos : ∀ x ∈ L0725Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0725Ctx) L0725W_le L0725W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0725Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0725Shape pshapes_len)
    L0725Shape hpos hfoldPS L0725Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0725Bank {x : Fin 6 → ℝ} (hx : x ∈ L0725Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0725TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0726 -/

def L0726Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0726Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0726Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0726Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0726Cert : NLICert6 := mkRad2Cert L0726Lo L0726Hi L0726Cq L0726Wq

def L0726W : Fin 6 → PInt := rad2W L0726Cert

theorem L0726W_le : ∀ i, (L0726Cert.wq i).toQ ≤ (L0726W i).toQ := rad2W_le _

theorem L0726W_nonneg : ∀ i, 0 ≤ (L0726Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0726Wq i).toQ := by fin_cases i <;> norm_num [L0726Wq, QR.toQ]
  exact h

theorem L0726Shape : L0726Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0726Hlo : ∀ i, ((L0726Lo i).toQ : ℝ) ≤ ((L0726Cq i).toQ : ℝ) := by
  intro i
  have h : (L0726Lo i).toQ ≤ (L0726Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0726Hhi : ∀ i, ((L0726Cq i).toQ : ℝ) ≤ ((L0726Hi i).toQ : ℝ) := by
  intro i
  have h : (L0726Cq i).toQ ≤ (L0726Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0726Hwlo : ∀ i, ((L0726Cq i).toQ : ℝ) - ((L0726Lo i).toQ : ℝ) ≤ ((L0726Wq i).toQ : ℝ) := by
  intro i
  have h : (L0726Cq i).toQ - (L0726Lo i).toQ ≤ (L0726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0726Hwhi : ∀ i, ((L0726Hi i).toQ : ℝ) - ((L0726Cq i).toQ : ℝ) ≤ ((L0726Wq i).toQ : ℝ) := by
  intro i
  have h : (L0726Hi i).toQ - (L0726Cq i).toQ ≤ (L0726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0726Ctx : NLCtx L0726Cert :=
  mkCtx L0726Cert L0726Hlo L0726Hhi L0726Hwlo L0726Hwhi

/-- **The packed terminal accepts `L0726`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0726Term : pCheckTerm L0726W L0726Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0726TermPos : ∀ x ∈ L0726Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0726Ctx) L0726W_le L0726W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0726Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0726Shape pshapes_len)
    L0726Shape hpos hfoldPS L0726Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0726Bank {x : Fin 6 → ℝ} (hx : x ∈ L0726Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0726TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0727 -/

def L0727Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0727Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0727Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0727Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0727Cert : NLICert6 := mkRad2Cert L0727Lo L0727Hi L0727Cq L0727Wq

def L0727W : Fin 6 → PInt := rad2W L0727Cert

theorem L0727W_le : ∀ i, (L0727Cert.wq i).toQ ≤ (L0727W i).toQ := rad2W_le _

theorem L0727W_nonneg : ∀ i, 0 ≤ (L0727Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0727Wq i).toQ := by fin_cases i <;> norm_num [L0727Wq, QR.toQ]
  exact h

theorem L0727Shape : L0727Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0727Hlo : ∀ i, ((L0727Lo i).toQ : ℝ) ≤ ((L0727Cq i).toQ : ℝ) := by
  intro i
  have h : (L0727Lo i).toQ ≤ (L0727Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0727Hhi : ∀ i, ((L0727Cq i).toQ : ℝ) ≤ ((L0727Hi i).toQ : ℝ) := by
  intro i
  have h : (L0727Cq i).toQ ≤ (L0727Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0727Hwlo : ∀ i, ((L0727Cq i).toQ : ℝ) - ((L0727Lo i).toQ : ℝ) ≤ ((L0727Wq i).toQ : ℝ) := by
  intro i
  have h : (L0727Cq i).toQ - (L0727Lo i).toQ ≤ (L0727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0727Hwhi : ∀ i, ((L0727Hi i).toQ : ℝ) - ((L0727Cq i).toQ : ℝ) ≤ ((L0727Wq i).toQ : ℝ) := by
  intro i
  have h : (L0727Hi i).toQ - (L0727Cq i).toQ ≤ (L0727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0727Ctx : NLCtx L0727Cert :=
  mkCtx L0727Cert L0727Hlo L0727Hhi L0727Hwlo L0727Hwhi

/-- **The packed terminal accepts `L0727`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0727Term : pCheckTerm L0727W L0727Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0727TermPos : ∀ x ∈ L0727Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0727Ctx) L0727W_le L0727W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0727Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0727Shape pshapes_len)
    L0727Shape hpos hfoldPS L0727Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0727Bank {x : Fin 6 → ℝ} (hx : x ∈ L0727Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0727TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0728 -/

def L0728Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0728Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0728Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0728Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0728Cert : NLICert6 := mkRad2Cert L0728Lo L0728Hi L0728Cq L0728Wq

def L0728W : Fin 6 → PInt := rad2W L0728Cert

theorem L0728W_le : ∀ i, (L0728Cert.wq i).toQ ≤ (L0728W i).toQ := rad2W_le _

theorem L0728W_nonneg : ∀ i, 0 ≤ (L0728Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0728Wq i).toQ := by fin_cases i <;> norm_num [L0728Wq, QR.toQ]
  exact h

theorem L0728Shape : L0728Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0728Hlo : ∀ i, ((L0728Lo i).toQ : ℝ) ≤ ((L0728Cq i).toQ : ℝ) := by
  intro i
  have h : (L0728Lo i).toQ ≤ (L0728Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0728Hhi : ∀ i, ((L0728Cq i).toQ : ℝ) ≤ ((L0728Hi i).toQ : ℝ) := by
  intro i
  have h : (L0728Cq i).toQ ≤ (L0728Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0728Hwlo : ∀ i, ((L0728Cq i).toQ : ℝ) - ((L0728Lo i).toQ : ℝ) ≤ ((L0728Wq i).toQ : ℝ) := by
  intro i
  have h : (L0728Cq i).toQ - (L0728Lo i).toQ ≤ (L0728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0728Hwhi : ∀ i, ((L0728Hi i).toQ : ℝ) - ((L0728Cq i).toQ : ℝ) ≤ ((L0728Wq i).toQ : ℝ) := by
  intro i
  have h : (L0728Hi i).toQ - (L0728Cq i).toQ ≤ (L0728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0728Ctx : NLCtx L0728Cert :=
  mkCtx L0728Cert L0728Hlo L0728Hhi L0728Hwlo L0728Hwhi

/-- **The packed terminal accepts `L0728`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0728Term : pCheckTerm L0728W L0728Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0728TermPos : ∀ x ∈ L0728Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0728Ctx) L0728W_le L0728W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0728Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0728Shape pshapes_len)
    L0728Shape hpos hfoldPS L0728Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0728Bank {x : Fin 6 → ℝ} (hx : x ∈ L0728Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0728TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0729 -/

def L0729Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0729Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0729Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0729Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0729Cert : NLICert6 := mkRad2Cert L0729Lo L0729Hi L0729Cq L0729Wq

def L0729W : Fin 6 → PInt := rad2W L0729Cert

theorem L0729W_le : ∀ i, (L0729Cert.wq i).toQ ≤ (L0729W i).toQ := rad2W_le _

theorem L0729W_nonneg : ∀ i, 0 ≤ (L0729Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0729Wq i).toQ := by fin_cases i <;> norm_num [L0729Wq, QR.toQ]
  exact h

theorem L0729Shape : L0729Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0729Hlo : ∀ i, ((L0729Lo i).toQ : ℝ) ≤ ((L0729Cq i).toQ : ℝ) := by
  intro i
  have h : (L0729Lo i).toQ ≤ (L0729Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0729Hhi : ∀ i, ((L0729Cq i).toQ : ℝ) ≤ ((L0729Hi i).toQ : ℝ) := by
  intro i
  have h : (L0729Cq i).toQ ≤ (L0729Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0729Hwlo : ∀ i, ((L0729Cq i).toQ : ℝ) - ((L0729Lo i).toQ : ℝ) ≤ ((L0729Wq i).toQ : ℝ) := by
  intro i
  have h : (L0729Cq i).toQ - (L0729Lo i).toQ ≤ (L0729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0729Hwhi : ∀ i, ((L0729Hi i).toQ : ℝ) - ((L0729Cq i).toQ : ℝ) ≤ ((L0729Wq i).toQ : ℝ) := by
  intro i
  have h : (L0729Hi i).toQ - (L0729Cq i).toQ ≤ (L0729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0729Ctx : NLCtx L0729Cert :=
  mkCtx L0729Cert L0729Hlo L0729Hhi L0729Hwlo L0729Hwhi

/-- **The packed terminal accepts `L0729`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0729Term : pCheckTerm L0729W L0729Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0729TermPos : ∀ x ∈ L0729Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0729Ctx) L0729W_le L0729W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0729Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0729Shape pshapes_len)
    L0729Shape hpos hfoldPS L0729Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0729Bank {x : Fin 6 → ℝ} (hx : x ∈ L0729Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0729TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0730 -/

def L0730Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0730Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0730Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0730Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0730Cert : NLICert6 := mkRad2Cert L0730Lo L0730Hi L0730Cq L0730Wq

def L0730W : Fin 6 → PInt := rad2W L0730Cert

theorem L0730W_le : ∀ i, (L0730Cert.wq i).toQ ≤ (L0730W i).toQ := rad2W_le _

theorem L0730W_nonneg : ∀ i, 0 ≤ (L0730Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0730Wq i).toQ := by fin_cases i <;> norm_num [L0730Wq, QR.toQ]
  exact h

theorem L0730Shape : L0730Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0730Hlo : ∀ i, ((L0730Lo i).toQ : ℝ) ≤ ((L0730Cq i).toQ : ℝ) := by
  intro i
  have h : (L0730Lo i).toQ ≤ (L0730Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0730Hhi : ∀ i, ((L0730Cq i).toQ : ℝ) ≤ ((L0730Hi i).toQ : ℝ) := by
  intro i
  have h : (L0730Cq i).toQ ≤ (L0730Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0730Hwlo : ∀ i, ((L0730Cq i).toQ : ℝ) - ((L0730Lo i).toQ : ℝ) ≤ ((L0730Wq i).toQ : ℝ) := by
  intro i
  have h : (L0730Cq i).toQ - (L0730Lo i).toQ ≤ (L0730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0730Hwhi : ∀ i, ((L0730Hi i).toQ : ℝ) - ((L0730Cq i).toQ : ℝ) ≤ ((L0730Wq i).toQ : ℝ) := by
  intro i
  have h : (L0730Hi i).toQ - (L0730Cq i).toQ ≤ (L0730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0730Ctx : NLCtx L0730Cert :=
  mkCtx L0730Cert L0730Hlo L0730Hhi L0730Hwlo L0730Hwhi

/-- **The packed terminal accepts `L0730`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0730Term : pCheckTerm L0730W L0730Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0730TermPos : ∀ x ∈ L0730Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0730Ctx) L0730W_le L0730W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0730Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0730Shape pshapes_len)
    L0730Shape hpos hfoldPS L0730Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0730Bank {x : Fin 6 → ℝ} (hx : x ∈ L0730Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0730TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0731 -/

def L0731Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0731Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0731Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0731Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0731Cert : NLICert6 := mkRad2Cert L0731Lo L0731Hi L0731Cq L0731Wq

def L0731W : Fin 6 → PInt := rad2W L0731Cert

theorem L0731W_le : ∀ i, (L0731Cert.wq i).toQ ≤ (L0731W i).toQ := rad2W_le _

theorem L0731W_nonneg : ∀ i, 0 ≤ (L0731Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0731Wq i).toQ := by fin_cases i <;> norm_num [L0731Wq, QR.toQ]
  exact h

theorem L0731Shape : L0731Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0731Hlo : ∀ i, ((L0731Lo i).toQ : ℝ) ≤ ((L0731Cq i).toQ : ℝ) := by
  intro i
  have h : (L0731Lo i).toQ ≤ (L0731Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0731Hhi : ∀ i, ((L0731Cq i).toQ : ℝ) ≤ ((L0731Hi i).toQ : ℝ) := by
  intro i
  have h : (L0731Cq i).toQ ≤ (L0731Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0731Hwlo : ∀ i, ((L0731Cq i).toQ : ℝ) - ((L0731Lo i).toQ : ℝ) ≤ ((L0731Wq i).toQ : ℝ) := by
  intro i
  have h : (L0731Cq i).toQ - (L0731Lo i).toQ ≤ (L0731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0731Hwhi : ∀ i, ((L0731Hi i).toQ : ℝ) - ((L0731Cq i).toQ : ℝ) ≤ ((L0731Wq i).toQ : ℝ) := by
  intro i
  have h : (L0731Hi i).toQ - (L0731Cq i).toQ ≤ (L0731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0731Ctx : NLCtx L0731Cert :=
  mkCtx L0731Cert L0731Hlo L0731Hhi L0731Hwlo L0731Hwhi

/-- **The packed terminal accepts `L0731`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0731Term : pCheckTerm L0731W L0731Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0731TermPos : ∀ x ∈ L0731Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0731Ctx) L0731W_le L0731W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0731Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0731Shape pshapes_len)
    L0731Shape hpos hfoldPS L0731Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0731Bank {x : Fin 6 → ℝ} (hx : x ∈ L0731Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0731TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0732 -/

def L0732Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0732Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0732Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0732Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0732Cert : NLICert6 := mkRad2Cert L0732Lo L0732Hi L0732Cq L0732Wq

def L0732W : Fin 6 → PInt := rad2W L0732Cert

theorem L0732W_le : ∀ i, (L0732Cert.wq i).toQ ≤ (L0732W i).toQ := rad2W_le _

theorem L0732W_nonneg : ∀ i, 0 ≤ (L0732Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0732Wq i).toQ := by fin_cases i <;> norm_num [L0732Wq, QR.toQ]
  exact h

theorem L0732Shape : L0732Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0732Hlo : ∀ i, ((L0732Lo i).toQ : ℝ) ≤ ((L0732Cq i).toQ : ℝ) := by
  intro i
  have h : (L0732Lo i).toQ ≤ (L0732Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0732Hhi : ∀ i, ((L0732Cq i).toQ : ℝ) ≤ ((L0732Hi i).toQ : ℝ) := by
  intro i
  have h : (L0732Cq i).toQ ≤ (L0732Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0732Hwlo : ∀ i, ((L0732Cq i).toQ : ℝ) - ((L0732Lo i).toQ : ℝ) ≤ ((L0732Wq i).toQ : ℝ) := by
  intro i
  have h : (L0732Cq i).toQ - (L0732Lo i).toQ ≤ (L0732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0732Hwhi : ∀ i, ((L0732Hi i).toQ : ℝ) - ((L0732Cq i).toQ : ℝ) ≤ ((L0732Wq i).toQ : ℝ) := by
  intro i
  have h : (L0732Hi i).toQ - (L0732Cq i).toQ ≤ (L0732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0732Ctx : NLCtx L0732Cert :=
  mkCtx L0732Cert L0732Hlo L0732Hhi L0732Hwlo L0732Hwhi

/-- **The packed terminal accepts `L0732`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0732Term : pCheckTerm L0732W L0732Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0732TermPos : ∀ x ∈ L0732Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0732Ctx) L0732W_le L0732W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0732Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0732Shape pshapes_len)
    L0732Shape hpos hfoldPS L0732Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0732Bank {x : Fin 6 → ℝ} (hx : x ∈ L0732Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0732TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0733 -/

def L0733Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0733Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0733Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0733Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0733Cert : NLICert6 := mkRad2Cert L0733Lo L0733Hi L0733Cq L0733Wq

def L0733W : Fin 6 → PInt := rad2W L0733Cert

theorem L0733W_le : ∀ i, (L0733Cert.wq i).toQ ≤ (L0733W i).toQ := rad2W_le _

theorem L0733W_nonneg : ∀ i, 0 ≤ (L0733Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0733Wq i).toQ := by fin_cases i <;> norm_num [L0733Wq, QR.toQ]
  exact h

theorem L0733Shape : L0733Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0733Hlo : ∀ i, ((L0733Lo i).toQ : ℝ) ≤ ((L0733Cq i).toQ : ℝ) := by
  intro i
  have h : (L0733Lo i).toQ ≤ (L0733Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0733Hhi : ∀ i, ((L0733Cq i).toQ : ℝ) ≤ ((L0733Hi i).toQ : ℝ) := by
  intro i
  have h : (L0733Cq i).toQ ≤ (L0733Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0733Hwlo : ∀ i, ((L0733Cq i).toQ : ℝ) - ((L0733Lo i).toQ : ℝ) ≤ ((L0733Wq i).toQ : ℝ) := by
  intro i
  have h : (L0733Cq i).toQ - (L0733Lo i).toQ ≤ (L0733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0733Hwhi : ∀ i, ((L0733Hi i).toQ : ℝ) - ((L0733Cq i).toQ : ℝ) ≤ ((L0733Wq i).toQ : ℝ) := by
  intro i
  have h : (L0733Hi i).toQ - (L0733Cq i).toQ ≤ (L0733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0733Ctx : NLCtx L0733Cert :=
  mkCtx L0733Cert L0733Hlo L0733Hhi L0733Hwlo L0733Hwhi

/-- **The packed terminal accepts `L0733`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0733Term : pCheckTerm L0733W L0733Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0733TermPos : ∀ x ∈ L0733Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0733Ctx) L0733W_le L0733W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0733Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0733Shape pshapes_len)
    L0733Shape hpos hfoldPS L0733Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0733Bank {x : Fin 6 → ℝ} (hx : x ∈ L0733Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0733TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0734 -/

def L0734Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0734Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0734Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0734Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0734Cert : NLICert6 := mkRad2Cert L0734Lo L0734Hi L0734Cq L0734Wq

def L0734W : Fin 6 → PInt := rad2W L0734Cert

theorem L0734W_le : ∀ i, (L0734Cert.wq i).toQ ≤ (L0734W i).toQ := rad2W_le _

theorem L0734W_nonneg : ∀ i, 0 ≤ (L0734Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0734Wq i).toQ := by fin_cases i <;> norm_num [L0734Wq, QR.toQ]
  exact h

theorem L0734Shape : L0734Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0734Hlo : ∀ i, ((L0734Lo i).toQ : ℝ) ≤ ((L0734Cq i).toQ : ℝ) := by
  intro i
  have h : (L0734Lo i).toQ ≤ (L0734Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0734Hhi : ∀ i, ((L0734Cq i).toQ : ℝ) ≤ ((L0734Hi i).toQ : ℝ) := by
  intro i
  have h : (L0734Cq i).toQ ≤ (L0734Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0734Hwlo : ∀ i, ((L0734Cq i).toQ : ℝ) - ((L0734Lo i).toQ : ℝ) ≤ ((L0734Wq i).toQ : ℝ) := by
  intro i
  have h : (L0734Cq i).toQ - (L0734Lo i).toQ ≤ (L0734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0734Hwhi : ∀ i, ((L0734Hi i).toQ : ℝ) - ((L0734Cq i).toQ : ℝ) ≤ ((L0734Wq i).toQ : ℝ) := by
  intro i
  have h : (L0734Hi i).toQ - (L0734Cq i).toQ ≤ (L0734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0734Ctx : NLCtx L0734Cert :=
  mkCtx L0734Cert L0734Hlo L0734Hhi L0734Hwlo L0734Hwhi

/-- **The packed terminal accepts `L0734`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0734Term : pCheckTerm L0734W L0734Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0734TermPos : ∀ x ∈ L0734Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0734Ctx) L0734W_le L0734W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0734Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0734Shape pshapes_len)
    L0734Shape hpos hfoldPS L0734Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0734Bank {x : Fin 6 → ℝ} (hx : x ∈ L0734Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0734TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0735 -/

def L0735Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0735Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0735Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0735Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0735Cert : NLICert6 := mkRad2Cert L0735Lo L0735Hi L0735Cq L0735Wq

def L0735W : Fin 6 → PInt := rad2W L0735Cert

theorem L0735W_le : ∀ i, (L0735Cert.wq i).toQ ≤ (L0735W i).toQ := rad2W_le _

theorem L0735W_nonneg : ∀ i, 0 ≤ (L0735Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0735Wq i).toQ := by fin_cases i <;> norm_num [L0735Wq, QR.toQ]
  exact h

theorem L0735Shape : L0735Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0735Hlo : ∀ i, ((L0735Lo i).toQ : ℝ) ≤ ((L0735Cq i).toQ : ℝ) := by
  intro i
  have h : (L0735Lo i).toQ ≤ (L0735Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0735Hhi : ∀ i, ((L0735Cq i).toQ : ℝ) ≤ ((L0735Hi i).toQ : ℝ) := by
  intro i
  have h : (L0735Cq i).toQ ≤ (L0735Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0735Hwlo : ∀ i, ((L0735Cq i).toQ : ℝ) - ((L0735Lo i).toQ : ℝ) ≤ ((L0735Wq i).toQ : ℝ) := by
  intro i
  have h : (L0735Cq i).toQ - (L0735Lo i).toQ ≤ (L0735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0735Hwhi : ∀ i, ((L0735Hi i).toQ : ℝ) - ((L0735Cq i).toQ : ℝ) ≤ ((L0735Wq i).toQ : ℝ) := by
  intro i
  have h : (L0735Hi i).toQ - (L0735Cq i).toQ ≤ (L0735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0735Ctx : NLCtx L0735Cert :=
  mkCtx L0735Cert L0735Hlo L0735Hhi L0735Hwlo L0735Hwhi

/-- **The packed terminal accepts `L0735`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0735Term : pCheckTerm L0735W L0735Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0735TermPos : ∀ x ∈ L0735Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0735Ctx) L0735W_le L0735W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0735Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0735Shape pshapes_len)
    L0735Shape hpos hfoldPS L0735Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0735Bank {x : Fin 6 → ℝ} (hx : x ∈ L0735Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0735TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
