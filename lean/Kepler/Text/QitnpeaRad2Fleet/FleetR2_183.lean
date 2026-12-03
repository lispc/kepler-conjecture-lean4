/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_183 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2928 -/

def L2928Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2928Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2928Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2928Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2928Cert : NLICert6 := mkRad2Cert L2928Lo L2928Hi L2928Cq L2928Wq

def L2928W : Fin 6 → PInt := rad2W L2928Cert

theorem L2928W_le : ∀ i, (L2928Cert.wq i).toQ ≤ (L2928W i).toQ := rad2W_le _

theorem L2928W_nonneg : ∀ i, 0 ≤ (L2928Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2928Wq i).toQ := by fin_cases i <;> norm_num [L2928Wq, QR.toQ]
  exact h

theorem L2928Shape : L2928Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2928Hlo : ∀ i, ((L2928Lo i).toQ : ℝ) ≤ ((L2928Cq i).toQ : ℝ) := by
  intro i
  have h : (L2928Lo i).toQ ≤ (L2928Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2928Hhi : ∀ i, ((L2928Cq i).toQ : ℝ) ≤ ((L2928Hi i).toQ : ℝ) := by
  intro i
  have h : (L2928Cq i).toQ ≤ (L2928Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2928Hwlo : ∀ i, ((L2928Cq i).toQ : ℝ) - ((L2928Lo i).toQ : ℝ) ≤ ((L2928Wq i).toQ : ℝ) := by
  intro i
  have h : (L2928Cq i).toQ - (L2928Lo i).toQ ≤ (L2928Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2928Hwhi : ∀ i, ((L2928Hi i).toQ : ℝ) - ((L2928Cq i).toQ : ℝ) ≤ ((L2928Wq i).toQ : ℝ) := by
  intro i
  have h : (L2928Hi i).toQ - (L2928Cq i).toQ ≤ (L2928Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2928Ctx : NLCtx L2928Cert :=
  mkCtx L2928Cert L2928Hlo L2928Hhi L2928Hwlo L2928Hwhi

/-- **The packed terminal accepts `L2928`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2928Term : pCheckTerm L2928W L2928Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2928TermPos : ∀ x ∈ L2928Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2928Ctx) L2928W_le L2928W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2928Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2928Shape pshapes_len)
    L2928Shape hpos hfoldPS L2928Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2928Bank {x : Fin 6 → ℝ} (hx : x ∈ L2928Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2928TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2929 -/

def L2929Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2929Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2929Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2929Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2929Cert : NLICert6 := mkRad2Cert L2929Lo L2929Hi L2929Cq L2929Wq

def L2929W : Fin 6 → PInt := rad2W L2929Cert

theorem L2929W_le : ∀ i, (L2929Cert.wq i).toQ ≤ (L2929W i).toQ := rad2W_le _

theorem L2929W_nonneg : ∀ i, 0 ≤ (L2929Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2929Wq i).toQ := by fin_cases i <;> norm_num [L2929Wq, QR.toQ]
  exact h

theorem L2929Shape : L2929Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2929Hlo : ∀ i, ((L2929Lo i).toQ : ℝ) ≤ ((L2929Cq i).toQ : ℝ) := by
  intro i
  have h : (L2929Lo i).toQ ≤ (L2929Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2929Hhi : ∀ i, ((L2929Cq i).toQ : ℝ) ≤ ((L2929Hi i).toQ : ℝ) := by
  intro i
  have h : (L2929Cq i).toQ ≤ (L2929Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2929Hwlo : ∀ i, ((L2929Cq i).toQ : ℝ) - ((L2929Lo i).toQ : ℝ) ≤ ((L2929Wq i).toQ : ℝ) := by
  intro i
  have h : (L2929Cq i).toQ - (L2929Lo i).toQ ≤ (L2929Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2929Hwhi : ∀ i, ((L2929Hi i).toQ : ℝ) - ((L2929Cq i).toQ : ℝ) ≤ ((L2929Wq i).toQ : ℝ) := by
  intro i
  have h : (L2929Hi i).toQ - (L2929Cq i).toQ ≤ (L2929Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2929Ctx : NLCtx L2929Cert :=
  mkCtx L2929Cert L2929Hlo L2929Hhi L2929Hwlo L2929Hwhi

/-- **The packed terminal accepts `L2929`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2929Term : pCheckTerm L2929W L2929Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2929TermPos : ∀ x ∈ L2929Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2929Ctx) L2929W_le L2929W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2929Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2929Shape pshapes_len)
    L2929Shape hpos hfoldPS L2929Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2929Bank {x : Fin 6 → ℝ} (hx : x ∈ L2929Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2929TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2930 -/

def L2930Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2930Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2930Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2930Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2930Cert : NLICert6 := mkRad2Cert L2930Lo L2930Hi L2930Cq L2930Wq

def L2930W : Fin 6 → PInt := rad2W L2930Cert

theorem L2930W_le : ∀ i, (L2930Cert.wq i).toQ ≤ (L2930W i).toQ := rad2W_le _

theorem L2930W_nonneg : ∀ i, 0 ≤ (L2930Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2930Wq i).toQ := by fin_cases i <;> norm_num [L2930Wq, QR.toQ]
  exact h

theorem L2930Shape : L2930Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2930Hlo : ∀ i, ((L2930Lo i).toQ : ℝ) ≤ ((L2930Cq i).toQ : ℝ) := by
  intro i
  have h : (L2930Lo i).toQ ≤ (L2930Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2930Hhi : ∀ i, ((L2930Cq i).toQ : ℝ) ≤ ((L2930Hi i).toQ : ℝ) := by
  intro i
  have h : (L2930Cq i).toQ ≤ (L2930Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2930Hwlo : ∀ i, ((L2930Cq i).toQ : ℝ) - ((L2930Lo i).toQ : ℝ) ≤ ((L2930Wq i).toQ : ℝ) := by
  intro i
  have h : (L2930Cq i).toQ - (L2930Lo i).toQ ≤ (L2930Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2930Hwhi : ∀ i, ((L2930Hi i).toQ : ℝ) - ((L2930Cq i).toQ : ℝ) ≤ ((L2930Wq i).toQ : ℝ) := by
  intro i
  have h : (L2930Hi i).toQ - (L2930Cq i).toQ ≤ (L2930Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2930Ctx : NLCtx L2930Cert :=
  mkCtx L2930Cert L2930Hlo L2930Hhi L2930Hwlo L2930Hwhi

/-- **The packed terminal accepts `L2930`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2930Term : pCheckTerm L2930W L2930Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2930TermPos : ∀ x ∈ L2930Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2930Ctx) L2930W_le L2930W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2930Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2930Shape pshapes_len)
    L2930Shape hpos hfoldPS L2930Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2930Bank {x : Fin 6 → ℝ} (hx : x ∈ L2930Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2930TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2931 -/

def L2931Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2931Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2931Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2931Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2931Cert : NLICert6 := mkRad2Cert L2931Lo L2931Hi L2931Cq L2931Wq

def L2931W : Fin 6 → PInt := rad2W L2931Cert

theorem L2931W_le : ∀ i, (L2931Cert.wq i).toQ ≤ (L2931W i).toQ := rad2W_le _

theorem L2931W_nonneg : ∀ i, 0 ≤ (L2931Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2931Wq i).toQ := by fin_cases i <;> norm_num [L2931Wq, QR.toQ]
  exact h

theorem L2931Shape : L2931Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2931Hlo : ∀ i, ((L2931Lo i).toQ : ℝ) ≤ ((L2931Cq i).toQ : ℝ) := by
  intro i
  have h : (L2931Lo i).toQ ≤ (L2931Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2931Hhi : ∀ i, ((L2931Cq i).toQ : ℝ) ≤ ((L2931Hi i).toQ : ℝ) := by
  intro i
  have h : (L2931Cq i).toQ ≤ (L2931Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2931Hwlo : ∀ i, ((L2931Cq i).toQ : ℝ) - ((L2931Lo i).toQ : ℝ) ≤ ((L2931Wq i).toQ : ℝ) := by
  intro i
  have h : (L2931Cq i).toQ - (L2931Lo i).toQ ≤ (L2931Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2931Hwhi : ∀ i, ((L2931Hi i).toQ : ℝ) - ((L2931Cq i).toQ : ℝ) ≤ ((L2931Wq i).toQ : ℝ) := by
  intro i
  have h : (L2931Hi i).toQ - (L2931Cq i).toQ ≤ (L2931Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2931Ctx : NLCtx L2931Cert :=
  mkCtx L2931Cert L2931Hlo L2931Hhi L2931Hwlo L2931Hwhi

/-- **The packed terminal accepts `L2931`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2931Term : pCheckTerm L2931W L2931Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2931TermPos : ∀ x ∈ L2931Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2931Ctx) L2931W_le L2931W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2931Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2931Shape pshapes_len)
    L2931Shape hpos hfoldPS L2931Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2931Bank {x : Fin 6 → ℝ} (hx : x ∈ L2931Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2931TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2932 -/

def L2932Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2932Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2932Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2932Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2932Cert : NLICert6 := mkRad2Cert L2932Lo L2932Hi L2932Cq L2932Wq

def L2932W : Fin 6 → PInt := rad2W L2932Cert

theorem L2932W_le : ∀ i, (L2932Cert.wq i).toQ ≤ (L2932W i).toQ := rad2W_le _

theorem L2932W_nonneg : ∀ i, 0 ≤ (L2932Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2932Wq i).toQ := by fin_cases i <;> norm_num [L2932Wq, QR.toQ]
  exact h

theorem L2932Shape : L2932Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2932Hlo : ∀ i, ((L2932Lo i).toQ : ℝ) ≤ ((L2932Cq i).toQ : ℝ) := by
  intro i
  have h : (L2932Lo i).toQ ≤ (L2932Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2932Hhi : ∀ i, ((L2932Cq i).toQ : ℝ) ≤ ((L2932Hi i).toQ : ℝ) := by
  intro i
  have h : (L2932Cq i).toQ ≤ (L2932Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2932Hwlo : ∀ i, ((L2932Cq i).toQ : ℝ) - ((L2932Lo i).toQ : ℝ) ≤ ((L2932Wq i).toQ : ℝ) := by
  intro i
  have h : (L2932Cq i).toQ - (L2932Lo i).toQ ≤ (L2932Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2932Hwhi : ∀ i, ((L2932Hi i).toQ : ℝ) - ((L2932Cq i).toQ : ℝ) ≤ ((L2932Wq i).toQ : ℝ) := by
  intro i
  have h : (L2932Hi i).toQ - (L2932Cq i).toQ ≤ (L2932Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2932Ctx : NLCtx L2932Cert :=
  mkCtx L2932Cert L2932Hlo L2932Hhi L2932Hwlo L2932Hwhi

/-- **The packed terminal accepts `L2932`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2932Term : pCheckTerm L2932W L2932Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2932TermPos : ∀ x ∈ L2932Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2932Ctx) L2932W_le L2932W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2932Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2932Shape pshapes_len)
    L2932Shape hpos hfoldPS L2932Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2932Bank {x : Fin 6 → ℝ} (hx : x ∈ L2932Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2932TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2933 -/

def L2933Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2933Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2933Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2933Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2933Cert : NLICert6 := mkRad2Cert L2933Lo L2933Hi L2933Cq L2933Wq

def L2933W : Fin 6 → PInt := rad2W L2933Cert

theorem L2933W_le : ∀ i, (L2933Cert.wq i).toQ ≤ (L2933W i).toQ := rad2W_le _

theorem L2933W_nonneg : ∀ i, 0 ≤ (L2933Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2933Wq i).toQ := by fin_cases i <;> norm_num [L2933Wq, QR.toQ]
  exact h

theorem L2933Shape : L2933Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2933Hlo : ∀ i, ((L2933Lo i).toQ : ℝ) ≤ ((L2933Cq i).toQ : ℝ) := by
  intro i
  have h : (L2933Lo i).toQ ≤ (L2933Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2933Hhi : ∀ i, ((L2933Cq i).toQ : ℝ) ≤ ((L2933Hi i).toQ : ℝ) := by
  intro i
  have h : (L2933Cq i).toQ ≤ (L2933Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2933Hwlo : ∀ i, ((L2933Cq i).toQ : ℝ) - ((L2933Lo i).toQ : ℝ) ≤ ((L2933Wq i).toQ : ℝ) := by
  intro i
  have h : (L2933Cq i).toQ - (L2933Lo i).toQ ≤ (L2933Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2933Hwhi : ∀ i, ((L2933Hi i).toQ : ℝ) - ((L2933Cq i).toQ : ℝ) ≤ ((L2933Wq i).toQ : ℝ) := by
  intro i
  have h : (L2933Hi i).toQ - (L2933Cq i).toQ ≤ (L2933Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2933Ctx : NLCtx L2933Cert :=
  mkCtx L2933Cert L2933Hlo L2933Hhi L2933Hwlo L2933Hwhi

/-- **The packed terminal accepts `L2933`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2933Term : pCheckTerm L2933W L2933Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2933TermPos : ∀ x ∈ L2933Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2933Ctx) L2933W_le L2933W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2933Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2933Shape pshapes_len)
    L2933Shape hpos hfoldPS L2933Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2933Bank {x : Fin 6 → ℝ} (hx : x ∈ L2933Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2933TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2934 -/

def L2934Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2934Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2934Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2934Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2934Cert : NLICert6 := mkRad2Cert L2934Lo L2934Hi L2934Cq L2934Wq

def L2934W : Fin 6 → PInt := rad2W L2934Cert

theorem L2934W_le : ∀ i, (L2934Cert.wq i).toQ ≤ (L2934W i).toQ := rad2W_le _

theorem L2934W_nonneg : ∀ i, 0 ≤ (L2934Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2934Wq i).toQ := by fin_cases i <;> norm_num [L2934Wq, QR.toQ]
  exact h

theorem L2934Shape : L2934Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2934Hlo : ∀ i, ((L2934Lo i).toQ : ℝ) ≤ ((L2934Cq i).toQ : ℝ) := by
  intro i
  have h : (L2934Lo i).toQ ≤ (L2934Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2934Hhi : ∀ i, ((L2934Cq i).toQ : ℝ) ≤ ((L2934Hi i).toQ : ℝ) := by
  intro i
  have h : (L2934Cq i).toQ ≤ (L2934Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2934Hwlo : ∀ i, ((L2934Cq i).toQ : ℝ) - ((L2934Lo i).toQ : ℝ) ≤ ((L2934Wq i).toQ : ℝ) := by
  intro i
  have h : (L2934Cq i).toQ - (L2934Lo i).toQ ≤ (L2934Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2934Hwhi : ∀ i, ((L2934Hi i).toQ : ℝ) - ((L2934Cq i).toQ : ℝ) ≤ ((L2934Wq i).toQ : ℝ) := by
  intro i
  have h : (L2934Hi i).toQ - (L2934Cq i).toQ ≤ (L2934Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2934Ctx : NLCtx L2934Cert :=
  mkCtx L2934Cert L2934Hlo L2934Hhi L2934Hwlo L2934Hwhi

/-- **The packed terminal accepts `L2934`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2934Term : pCheckTerm L2934W L2934Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2934TermPos : ∀ x ∈ L2934Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2934Ctx) L2934W_le L2934W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2934Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2934Shape pshapes_len)
    L2934Shape hpos hfoldPS L2934Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2934Bank {x : Fin 6 → ℝ} (hx : x ∈ L2934Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2934TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2935 -/

def L2935Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2935Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2935Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2935Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2935Cert : NLICert6 := mkRad2Cert L2935Lo L2935Hi L2935Cq L2935Wq

def L2935W : Fin 6 → PInt := rad2W L2935Cert

theorem L2935W_le : ∀ i, (L2935Cert.wq i).toQ ≤ (L2935W i).toQ := rad2W_le _

theorem L2935W_nonneg : ∀ i, 0 ≤ (L2935Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2935Wq i).toQ := by fin_cases i <;> norm_num [L2935Wq, QR.toQ]
  exact h

theorem L2935Shape : L2935Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2935Hlo : ∀ i, ((L2935Lo i).toQ : ℝ) ≤ ((L2935Cq i).toQ : ℝ) := by
  intro i
  have h : (L2935Lo i).toQ ≤ (L2935Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2935Hhi : ∀ i, ((L2935Cq i).toQ : ℝ) ≤ ((L2935Hi i).toQ : ℝ) := by
  intro i
  have h : (L2935Cq i).toQ ≤ (L2935Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2935Hwlo : ∀ i, ((L2935Cq i).toQ : ℝ) - ((L2935Lo i).toQ : ℝ) ≤ ((L2935Wq i).toQ : ℝ) := by
  intro i
  have h : (L2935Cq i).toQ - (L2935Lo i).toQ ≤ (L2935Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2935Hwhi : ∀ i, ((L2935Hi i).toQ : ℝ) - ((L2935Cq i).toQ : ℝ) ≤ ((L2935Wq i).toQ : ℝ) := by
  intro i
  have h : (L2935Hi i).toQ - (L2935Cq i).toQ ≤ (L2935Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2935Ctx : NLCtx L2935Cert :=
  mkCtx L2935Cert L2935Hlo L2935Hhi L2935Hwlo L2935Hwhi

/-- **The packed terminal accepts `L2935`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2935Term : pCheckTerm L2935W L2935Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2935TermPos : ∀ x ∈ L2935Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2935Ctx) L2935W_le L2935W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2935Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2935Shape pshapes_len)
    L2935Shape hpos hfoldPS L2935Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2935Bank {x : Fin 6 → ℝ} (hx : x ∈ L2935Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2935TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2936 -/

def L2936Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2936Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2936Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2936Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2936Cert : NLICert6 := mkRad2Cert L2936Lo L2936Hi L2936Cq L2936Wq

def L2936W : Fin 6 → PInt := rad2W L2936Cert

theorem L2936W_le : ∀ i, (L2936Cert.wq i).toQ ≤ (L2936W i).toQ := rad2W_le _

theorem L2936W_nonneg : ∀ i, 0 ≤ (L2936Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2936Wq i).toQ := by fin_cases i <;> norm_num [L2936Wq, QR.toQ]
  exact h

theorem L2936Shape : L2936Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2936Hlo : ∀ i, ((L2936Lo i).toQ : ℝ) ≤ ((L2936Cq i).toQ : ℝ) := by
  intro i
  have h : (L2936Lo i).toQ ≤ (L2936Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2936Hhi : ∀ i, ((L2936Cq i).toQ : ℝ) ≤ ((L2936Hi i).toQ : ℝ) := by
  intro i
  have h : (L2936Cq i).toQ ≤ (L2936Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2936Hwlo : ∀ i, ((L2936Cq i).toQ : ℝ) - ((L2936Lo i).toQ : ℝ) ≤ ((L2936Wq i).toQ : ℝ) := by
  intro i
  have h : (L2936Cq i).toQ - (L2936Lo i).toQ ≤ (L2936Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2936Hwhi : ∀ i, ((L2936Hi i).toQ : ℝ) - ((L2936Cq i).toQ : ℝ) ≤ ((L2936Wq i).toQ : ℝ) := by
  intro i
  have h : (L2936Hi i).toQ - (L2936Cq i).toQ ≤ (L2936Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2936Ctx : NLCtx L2936Cert :=
  mkCtx L2936Cert L2936Hlo L2936Hhi L2936Hwlo L2936Hwhi

/-- **The packed terminal accepts `L2936`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2936Term : pCheckTerm L2936W L2936Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2936TermPos : ∀ x ∈ L2936Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2936Ctx) L2936W_le L2936W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2936Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2936Shape pshapes_len)
    L2936Shape hpos hfoldPS L2936Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2936Bank {x : Fin 6 → ℝ} (hx : x ∈ L2936Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2936TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2937 -/

def L2937Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2937Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2937Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2937Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2937Cert : NLICert6 := mkRad2Cert L2937Lo L2937Hi L2937Cq L2937Wq

def L2937W : Fin 6 → PInt := rad2W L2937Cert

theorem L2937W_le : ∀ i, (L2937Cert.wq i).toQ ≤ (L2937W i).toQ := rad2W_le _

theorem L2937W_nonneg : ∀ i, 0 ≤ (L2937Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2937Wq i).toQ := by fin_cases i <;> norm_num [L2937Wq, QR.toQ]
  exact h

theorem L2937Shape : L2937Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2937Hlo : ∀ i, ((L2937Lo i).toQ : ℝ) ≤ ((L2937Cq i).toQ : ℝ) := by
  intro i
  have h : (L2937Lo i).toQ ≤ (L2937Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2937Hhi : ∀ i, ((L2937Cq i).toQ : ℝ) ≤ ((L2937Hi i).toQ : ℝ) := by
  intro i
  have h : (L2937Cq i).toQ ≤ (L2937Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2937Hwlo : ∀ i, ((L2937Cq i).toQ : ℝ) - ((L2937Lo i).toQ : ℝ) ≤ ((L2937Wq i).toQ : ℝ) := by
  intro i
  have h : (L2937Cq i).toQ - (L2937Lo i).toQ ≤ (L2937Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2937Hwhi : ∀ i, ((L2937Hi i).toQ : ℝ) - ((L2937Cq i).toQ : ℝ) ≤ ((L2937Wq i).toQ : ℝ) := by
  intro i
  have h : (L2937Hi i).toQ - (L2937Cq i).toQ ≤ (L2937Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2937Ctx : NLCtx L2937Cert :=
  mkCtx L2937Cert L2937Hlo L2937Hhi L2937Hwlo L2937Hwhi

/-- **The packed terminal accepts `L2937`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2937Term : pCheckTerm L2937W L2937Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2937TermPos : ∀ x ∈ L2937Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2937Ctx) L2937W_le L2937W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2937Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2937Shape pshapes_len)
    L2937Shape hpos hfoldPS L2937Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2937Bank {x : Fin 6 → ℝ} (hx : x ∈ L2937Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2937TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2938 -/

def L2938Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2938Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2938Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2938Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2938Cert : NLICert6 := mkRad2Cert L2938Lo L2938Hi L2938Cq L2938Wq

def L2938W : Fin 6 → PInt := rad2W L2938Cert

theorem L2938W_le : ∀ i, (L2938Cert.wq i).toQ ≤ (L2938W i).toQ := rad2W_le _

theorem L2938W_nonneg : ∀ i, 0 ≤ (L2938Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2938Wq i).toQ := by fin_cases i <;> norm_num [L2938Wq, QR.toQ]
  exact h

theorem L2938Shape : L2938Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2938Hlo : ∀ i, ((L2938Lo i).toQ : ℝ) ≤ ((L2938Cq i).toQ : ℝ) := by
  intro i
  have h : (L2938Lo i).toQ ≤ (L2938Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2938Hhi : ∀ i, ((L2938Cq i).toQ : ℝ) ≤ ((L2938Hi i).toQ : ℝ) := by
  intro i
  have h : (L2938Cq i).toQ ≤ (L2938Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2938Hwlo : ∀ i, ((L2938Cq i).toQ : ℝ) - ((L2938Lo i).toQ : ℝ) ≤ ((L2938Wq i).toQ : ℝ) := by
  intro i
  have h : (L2938Cq i).toQ - (L2938Lo i).toQ ≤ (L2938Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2938Hwhi : ∀ i, ((L2938Hi i).toQ : ℝ) - ((L2938Cq i).toQ : ℝ) ≤ ((L2938Wq i).toQ : ℝ) := by
  intro i
  have h : (L2938Hi i).toQ - (L2938Cq i).toQ ≤ (L2938Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2938Ctx : NLCtx L2938Cert :=
  mkCtx L2938Cert L2938Hlo L2938Hhi L2938Hwlo L2938Hwhi

/-- **The packed terminal accepts `L2938`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2938Term : pCheckTerm L2938W L2938Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2938TermPos : ∀ x ∈ L2938Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2938Ctx) L2938W_le L2938W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2938Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2938Shape pshapes_len)
    L2938Shape hpos hfoldPS L2938Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2938Bank {x : Fin 6 → ℝ} (hx : x ∈ L2938Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2938TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2939 -/

def L2939Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2939Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2939Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2939Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2939Cert : NLICert6 := mkRad2Cert L2939Lo L2939Hi L2939Cq L2939Wq

def L2939W : Fin 6 → PInt := rad2W L2939Cert

theorem L2939W_le : ∀ i, (L2939Cert.wq i).toQ ≤ (L2939W i).toQ := rad2W_le _

theorem L2939W_nonneg : ∀ i, 0 ≤ (L2939Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2939Wq i).toQ := by fin_cases i <;> norm_num [L2939Wq, QR.toQ]
  exact h

theorem L2939Shape : L2939Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2939Hlo : ∀ i, ((L2939Lo i).toQ : ℝ) ≤ ((L2939Cq i).toQ : ℝ) := by
  intro i
  have h : (L2939Lo i).toQ ≤ (L2939Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2939Hhi : ∀ i, ((L2939Cq i).toQ : ℝ) ≤ ((L2939Hi i).toQ : ℝ) := by
  intro i
  have h : (L2939Cq i).toQ ≤ (L2939Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2939Hwlo : ∀ i, ((L2939Cq i).toQ : ℝ) - ((L2939Lo i).toQ : ℝ) ≤ ((L2939Wq i).toQ : ℝ) := by
  intro i
  have h : (L2939Cq i).toQ - (L2939Lo i).toQ ≤ (L2939Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2939Hwhi : ∀ i, ((L2939Hi i).toQ : ℝ) - ((L2939Cq i).toQ : ℝ) ≤ ((L2939Wq i).toQ : ℝ) := by
  intro i
  have h : (L2939Hi i).toQ - (L2939Cq i).toQ ≤ (L2939Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2939Ctx : NLCtx L2939Cert :=
  mkCtx L2939Cert L2939Hlo L2939Hhi L2939Hwlo L2939Hwhi

/-- **The packed terminal accepts `L2939`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2939Term : pCheckTerm L2939W L2939Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2939TermPos : ∀ x ∈ L2939Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2939Ctx) L2939W_le L2939W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2939Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2939Shape pshapes_len)
    L2939Shape hpos hfoldPS L2939Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2939Bank {x : Fin 6 → ℝ} (hx : x ∈ L2939Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2939TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2940 -/

def L2940Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2940Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2940Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2940Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2940Cert : NLICert6 := mkRad2Cert L2940Lo L2940Hi L2940Cq L2940Wq

def L2940W : Fin 6 → PInt := rad2W L2940Cert

theorem L2940W_le : ∀ i, (L2940Cert.wq i).toQ ≤ (L2940W i).toQ := rad2W_le _

theorem L2940W_nonneg : ∀ i, 0 ≤ (L2940Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2940Wq i).toQ := by fin_cases i <;> norm_num [L2940Wq, QR.toQ]
  exact h

theorem L2940Shape : L2940Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2940Hlo : ∀ i, ((L2940Lo i).toQ : ℝ) ≤ ((L2940Cq i).toQ : ℝ) := by
  intro i
  have h : (L2940Lo i).toQ ≤ (L2940Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2940Hhi : ∀ i, ((L2940Cq i).toQ : ℝ) ≤ ((L2940Hi i).toQ : ℝ) := by
  intro i
  have h : (L2940Cq i).toQ ≤ (L2940Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2940Hwlo : ∀ i, ((L2940Cq i).toQ : ℝ) - ((L2940Lo i).toQ : ℝ) ≤ ((L2940Wq i).toQ : ℝ) := by
  intro i
  have h : (L2940Cq i).toQ - (L2940Lo i).toQ ≤ (L2940Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2940Hwhi : ∀ i, ((L2940Hi i).toQ : ℝ) - ((L2940Cq i).toQ : ℝ) ≤ ((L2940Wq i).toQ : ℝ) := by
  intro i
  have h : (L2940Hi i).toQ - (L2940Cq i).toQ ≤ (L2940Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2940Ctx : NLCtx L2940Cert :=
  mkCtx L2940Cert L2940Hlo L2940Hhi L2940Hwlo L2940Hwhi

/-- **The packed terminal accepts `L2940`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2940Term : pCheckTerm L2940W L2940Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2940TermPos : ∀ x ∈ L2940Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2940Ctx) L2940W_le L2940W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2940Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2940Shape pshapes_len)
    L2940Shape hpos hfoldPS L2940Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2940Bank {x : Fin 6 → ℝ} (hx : x ∈ L2940Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2940TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2941 -/

def L2941Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2941Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2941Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2941Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2941Cert : NLICert6 := mkRad2Cert L2941Lo L2941Hi L2941Cq L2941Wq

def L2941W : Fin 6 → PInt := rad2W L2941Cert

theorem L2941W_le : ∀ i, (L2941Cert.wq i).toQ ≤ (L2941W i).toQ := rad2W_le _

theorem L2941W_nonneg : ∀ i, 0 ≤ (L2941Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2941Wq i).toQ := by fin_cases i <;> norm_num [L2941Wq, QR.toQ]
  exact h

theorem L2941Shape : L2941Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2941Hlo : ∀ i, ((L2941Lo i).toQ : ℝ) ≤ ((L2941Cq i).toQ : ℝ) := by
  intro i
  have h : (L2941Lo i).toQ ≤ (L2941Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2941Hhi : ∀ i, ((L2941Cq i).toQ : ℝ) ≤ ((L2941Hi i).toQ : ℝ) := by
  intro i
  have h : (L2941Cq i).toQ ≤ (L2941Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2941Hwlo : ∀ i, ((L2941Cq i).toQ : ℝ) - ((L2941Lo i).toQ : ℝ) ≤ ((L2941Wq i).toQ : ℝ) := by
  intro i
  have h : (L2941Cq i).toQ - (L2941Lo i).toQ ≤ (L2941Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2941Hwhi : ∀ i, ((L2941Hi i).toQ : ℝ) - ((L2941Cq i).toQ : ℝ) ≤ ((L2941Wq i).toQ : ℝ) := by
  intro i
  have h : (L2941Hi i).toQ - (L2941Cq i).toQ ≤ (L2941Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2941Ctx : NLCtx L2941Cert :=
  mkCtx L2941Cert L2941Hlo L2941Hhi L2941Hwlo L2941Hwhi

/-- **The packed terminal accepts `L2941`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2941Term : pCheckTerm L2941W L2941Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2941TermPos : ∀ x ∈ L2941Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2941Ctx) L2941W_le L2941W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2941Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2941Shape pshapes_len)
    L2941Shape hpos hfoldPS L2941Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2941Bank {x : Fin 6 → ℝ} (hx : x ∈ L2941Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2941TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2942 -/

def L2942Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2942Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2942Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2942Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2942Cert : NLICert6 := mkRad2Cert L2942Lo L2942Hi L2942Cq L2942Wq

def L2942W : Fin 6 → PInt := rad2W L2942Cert

theorem L2942W_le : ∀ i, (L2942Cert.wq i).toQ ≤ (L2942W i).toQ := rad2W_le _

theorem L2942W_nonneg : ∀ i, 0 ≤ (L2942Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2942Wq i).toQ := by fin_cases i <;> norm_num [L2942Wq, QR.toQ]
  exact h

theorem L2942Shape : L2942Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2942Hlo : ∀ i, ((L2942Lo i).toQ : ℝ) ≤ ((L2942Cq i).toQ : ℝ) := by
  intro i
  have h : (L2942Lo i).toQ ≤ (L2942Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2942Hhi : ∀ i, ((L2942Cq i).toQ : ℝ) ≤ ((L2942Hi i).toQ : ℝ) := by
  intro i
  have h : (L2942Cq i).toQ ≤ (L2942Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2942Hwlo : ∀ i, ((L2942Cq i).toQ : ℝ) - ((L2942Lo i).toQ : ℝ) ≤ ((L2942Wq i).toQ : ℝ) := by
  intro i
  have h : (L2942Cq i).toQ - (L2942Lo i).toQ ≤ (L2942Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2942Hwhi : ∀ i, ((L2942Hi i).toQ : ℝ) - ((L2942Cq i).toQ : ℝ) ≤ ((L2942Wq i).toQ : ℝ) := by
  intro i
  have h : (L2942Hi i).toQ - (L2942Cq i).toQ ≤ (L2942Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2942Ctx : NLCtx L2942Cert :=
  mkCtx L2942Cert L2942Hlo L2942Hhi L2942Hwlo L2942Hwhi

/-- **The packed terminal accepts `L2942`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2942Term : pCheckTerm L2942W L2942Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2942TermPos : ∀ x ∈ L2942Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2942Ctx) L2942W_le L2942W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2942Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2942Shape pshapes_len)
    L2942Shape hpos hfoldPS L2942Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2942Bank {x : Fin 6 → ℝ} (hx : x ∈ L2942Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2942TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2943 -/

def L2943Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2943Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2943Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2943Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2943Cert : NLICert6 := mkRad2Cert L2943Lo L2943Hi L2943Cq L2943Wq

def L2943W : Fin 6 → PInt := rad2W L2943Cert

theorem L2943W_le : ∀ i, (L2943Cert.wq i).toQ ≤ (L2943W i).toQ := rad2W_le _

theorem L2943W_nonneg : ∀ i, 0 ≤ (L2943Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2943Wq i).toQ := by fin_cases i <;> norm_num [L2943Wq, QR.toQ]
  exact h

theorem L2943Shape : L2943Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2943Hlo : ∀ i, ((L2943Lo i).toQ : ℝ) ≤ ((L2943Cq i).toQ : ℝ) := by
  intro i
  have h : (L2943Lo i).toQ ≤ (L2943Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2943Hhi : ∀ i, ((L2943Cq i).toQ : ℝ) ≤ ((L2943Hi i).toQ : ℝ) := by
  intro i
  have h : (L2943Cq i).toQ ≤ (L2943Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2943Hwlo : ∀ i, ((L2943Cq i).toQ : ℝ) - ((L2943Lo i).toQ : ℝ) ≤ ((L2943Wq i).toQ : ℝ) := by
  intro i
  have h : (L2943Cq i).toQ - (L2943Lo i).toQ ≤ (L2943Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2943Hwhi : ∀ i, ((L2943Hi i).toQ : ℝ) - ((L2943Cq i).toQ : ℝ) ≤ ((L2943Wq i).toQ : ℝ) := by
  intro i
  have h : (L2943Hi i).toQ - (L2943Cq i).toQ ≤ (L2943Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2943Ctx : NLCtx L2943Cert :=
  mkCtx L2943Cert L2943Hlo L2943Hhi L2943Hwlo L2943Hwhi

/-- **The packed terminal accepts `L2943`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2943Term : pCheckTerm L2943W L2943Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2943TermPos : ∀ x ∈ L2943Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2943Ctx) L2943W_le L2943W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2943Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2943Shape pshapes_len)
    L2943Shape hpos hfoldPS L2943Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2943Bank {x : Fin 6 → ℝ} (hx : x ∈ L2943Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2943TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
