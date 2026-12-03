/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_013 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0208 -/

def L0208Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0208Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0208Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0208Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0208Cert : NLICert6 := mkRad2Cert L0208Lo L0208Hi L0208Cq L0208Wq

def L0208W : Fin 6 → PInt := rad2W L0208Cert

theorem L0208W_le : ∀ i, (L0208Cert.wq i).toQ ≤ (L0208W i).toQ := rad2W_le _

theorem L0208W_nonneg : ∀ i, 0 ≤ (L0208Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0208Wq i).toQ := by fin_cases i <;> norm_num [L0208Wq, QR.toQ]
  exact h

theorem L0208Shape : L0208Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0208Hlo : ∀ i, ((L0208Lo i).toQ : ℝ) ≤ ((L0208Cq i).toQ : ℝ) := by
  intro i
  have h : (L0208Lo i).toQ ≤ (L0208Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0208Hhi : ∀ i, ((L0208Cq i).toQ : ℝ) ≤ ((L0208Hi i).toQ : ℝ) := by
  intro i
  have h : (L0208Cq i).toQ ≤ (L0208Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0208Hwlo : ∀ i, ((L0208Cq i).toQ : ℝ) - ((L0208Lo i).toQ : ℝ) ≤ ((L0208Wq i).toQ : ℝ) := by
  intro i
  have h : (L0208Cq i).toQ - (L0208Lo i).toQ ≤ (L0208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0208Hwhi : ∀ i, ((L0208Hi i).toQ : ℝ) - ((L0208Cq i).toQ : ℝ) ≤ ((L0208Wq i).toQ : ℝ) := by
  intro i
  have h : (L0208Hi i).toQ - (L0208Cq i).toQ ≤ (L0208Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0208Ctx : NLCtx L0208Cert :=
  mkCtx L0208Cert L0208Hlo L0208Hhi L0208Hwlo L0208Hwhi

/-- **The packed terminal accepts `L0208`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0208Term : pCheckTerm L0208W L0208Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0208TermPos : ∀ x ∈ L0208Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0208Ctx) L0208W_le L0208W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0208Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0208Shape pshapes_len)
    L0208Shape hpos hfoldPS L0208Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0208Bank {x : Fin 6 → ℝ} (hx : x ∈ L0208Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0208TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0209 -/

def L0209Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0209Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0209Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0209Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0209Cert : NLICert6 := mkRad2Cert L0209Lo L0209Hi L0209Cq L0209Wq

def L0209W : Fin 6 → PInt := rad2W L0209Cert

theorem L0209W_le : ∀ i, (L0209Cert.wq i).toQ ≤ (L0209W i).toQ := rad2W_le _

theorem L0209W_nonneg : ∀ i, 0 ≤ (L0209Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0209Wq i).toQ := by fin_cases i <;> norm_num [L0209Wq, QR.toQ]
  exact h

theorem L0209Shape : L0209Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0209Hlo : ∀ i, ((L0209Lo i).toQ : ℝ) ≤ ((L0209Cq i).toQ : ℝ) := by
  intro i
  have h : (L0209Lo i).toQ ≤ (L0209Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0209Hhi : ∀ i, ((L0209Cq i).toQ : ℝ) ≤ ((L0209Hi i).toQ : ℝ) := by
  intro i
  have h : (L0209Cq i).toQ ≤ (L0209Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0209Hwlo : ∀ i, ((L0209Cq i).toQ : ℝ) - ((L0209Lo i).toQ : ℝ) ≤ ((L0209Wq i).toQ : ℝ) := by
  intro i
  have h : (L0209Cq i).toQ - (L0209Lo i).toQ ≤ (L0209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0209Hwhi : ∀ i, ((L0209Hi i).toQ : ℝ) - ((L0209Cq i).toQ : ℝ) ≤ ((L0209Wq i).toQ : ℝ) := by
  intro i
  have h : (L0209Hi i).toQ - (L0209Cq i).toQ ≤ (L0209Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0209Ctx : NLCtx L0209Cert :=
  mkCtx L0209Cert L0209Hlo L0209Hhi L0209Hwlo L0209Hwhi

/-- **The packed terminal accepts `L0209`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0209Term : pCheckTerm L0209W L0209Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0209TermPos : ∀ x ∈ L0209Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0209Ctx) L0209W_le L0209W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0209Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0209Shape pshapes_len)
    L0209Shape hpos hfoldPS L0209Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0209Bank {x : Fin 6 → ℝ} (hx : x ∈ L0209Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0209TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0210 -/

def L0210Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0210Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0210Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0210Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0210Cert : NLICert6 := mkRad2Cert L0210Lo L0210Hi L0210Cq L0210Wq

def L0210W : Fin 6 → PInt := rad2W L0210Cert

theorem L0210W_le : ∀ i, (L0210Cert.wq i).toQ ≤ (L0210W i).toQ := rad2W_le _

theorem L0210W_nonneg : ∀ i, 0 ≤ (L0210Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0210Wq i).toQ := by fin_cases i <;> norm_num [L0210Wq, QR.toQ]
  exact h

theorem L0210Shape : L0210Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0210Hlo : ∀ i, ((L0210Lo i).toQ : ℝ) ≤ ((L0210Cq i).toQ : ℝ) := by
  intro i
  have h : (L0210Lo i).toQ ≤ (L0210Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0210Hhi : ∀ i, ((L0210Cq i).toQ : ℝ) ≤ ((L0210Hi i).toQ : ℝ) := by
  intro i
  have h : (L0210Cq i).toQ ≤ (L0210Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0210Hwlo : ∀ i, ((L0210Cq i).toQ : ℝ) - ((L0210Lo i).toQ : ℝ) ≤ ((L0210Wq i).toQ : ℝ) := by
  intro i
  have h : (L0210Cq i).toQ - (L0210Lo i).toQ ≤ (L0210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0210Hwhi : ∀ i, ((L0210Hi i).toQ : ℝ) - ((L0210Cq i).toQ : ℝ) ≤ ((L0210Wq i).toQ : ℝ) := by
  intro i
  have h : (L0210Hi i).toQ - (L0210Cq i).toQ ≤ (L0210Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0210Ctx : NLCtx L0210Cert :=
  mkCtx L0210Cert L0210Hlo L0210Hhi L0210Hwlo L0210Hwhi

/-- **The packed terminal accepts `L0210`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0210Term : pCheckTerm L0210W L0210Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0210TermPos : ∀ x ∈ L0210Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0210Ctx) L0210W_le L0210W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0210Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0210Shape pshapes_len)
    L0210Shape hpos hfoldPS L0210Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0210Bank {x : Fin 6 → ℝ} (hx : x ∈ L0210Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0210TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0211 -/

def L0211Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0211Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0211Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0211Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0211Cert : NLICert6 := mkRad2Cert L0211Lo L0211Hi L0211Cq L0211Wq

def L0211W : Fin 6 → PInt := rad2W L0211Cert

theorem L0211W_le : ∀ i, (L0211Cert.wq i).toQ ≤ (L0211W i).toQ := rad2W_le _

theorem L0211W_nonneg : ∀ i, 0 ≤ (L0211Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0211Wq i).toQ := by fin_cases i <;> norm_num [L0211Wq, QR.toQ]
  exact h

theorem L0211Shape : L0211Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0211Hlo : ∀ i, ((L0211Lo i).toQ : ℝ) ≤ ((L0211Cq i).toQ : ℝ) := by
  intro i
  have h : (L0211Lo i).toQ ≤ (L0211Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0211Hhi : ∀ i, ((L0211Cq i).toQ : ℝ) ≤ ((L0211Hi i).toQ : ℝ) := by
  intro i
  have h : (L0211Cq i).toQ ≤ (L0211Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0211Hwlo : ∀ i, ((L0211Cq i).toQ : ℝ) - ((L0211Lo i).toQ : ℝ) ≤ ((L0211Wq i).toQ : ℝ) := by
  intro i
  have h : (L0211Cq i).toQ - (L0211Lo i).toQ ≤ (L0211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0211Hwhi : ∀ i, ((L0211Hi i).toQ : ℝ) - ((L0211Cq i).toQ : ℝ) ≤ ((L0211Wq i).toQ : ℝ) := by
  intro i
  have h : (L0211Hi i).toQ - (L0211Cq i).toQ ≤ (L0211Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0211Ctx : NLCtx L0211Cert :=
  mkCtx L0211Cert L0211Hlo L0211Hhi L0211Hwlo L0211Hwhi

/-- **The packed terminal accepts `L0211`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0211Term : pCheckTerm L0211W L0211Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0211TermPos : ∀ x ∈ L0211Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0211Ctx) L0211W_le L0211W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0211Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0211Shape pshapes_len)
    L0211Shape hpos hfoldPS L0211Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0211Bank {x : Fin 6 → ℝ} (hx : x ∈ L0211Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0211TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0212 -/

def L0212Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0212Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0212Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0212Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0212Cert : NLICert6 := mkRad2Cert L0212Lo L0212Hi L0212Cq L0212Wq

def L0212W : Fin 6 → PInt := rad2W L0212Cert

theorem L0212W_le : ∀ i, (L0212Cert.wq i).toQ ≤ (L0212W i).toQ := rad2W_le _

theorem L0212W_nonneg : ∀ i, 0 ≤ (L0212Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0212Wq i).toQ := by fin_cases i <;> norm_num [L0212Wq, QR.toQ]
  exact h

theorem L0212Shape : L0212Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0212Hlo : ∀ i, ((L0212Lo i).toQ : ℝ) ≤ ((L0212Cq i).toQ : ℝ) := by
  intro i
  have h : (L0212Lo i).toQ ≤ (L0212Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0212Hhi : ∀ i, ((L0212Cq i).toQ : ℝ) ≤ ((L0212Hi i).toQ : ℝ) := by
  intro i
  have h : (L0212Cq i).toQ ≤ (L0212Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0212Hwlo : ∀ i, ((L0212Cq i).toQ : ℝ) - ((L0212Lo i).toQ : ℝ) ≤ ((L0212Wq i).toQ : ℝ) := by
  intro i
  have h : (L0212Cq i).toQ - (L0212Lo i).toQ ≤ (L0212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0212Hwhi : ∀ i, ((L0212Hi i).toQ : ℝ) - ((L0212Cq i).toQ : ℝ) ≤ ((L0212Wq i).toQ : ℝ) := by
  intro i
  have h : (L0212Hi i).toQ - (L0212Cq i).toQ ≤ (L0212Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0212Ctx : NLCtx L0212Cert :=
  mkCtx L0212Cert L0212Hlo L0212Hhi L0212Hwlo L0212Hwhi

/-- **The packed terminal accepts `L0212`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0212Term : pCheckTerm L0212W L0212Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0212TermPos : ∀ x ∈ L0212Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0212Ctx) L0212W_le L0212W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0212Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0212Shape pshapes_len)
    L0212Shape hpos hfoldPS L0212Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0212Bank {x : Fin 6 → ℝ} (hx : x ∈ L0212Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0212TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0213 -/

def L0213Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0213Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0213Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0213Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0213Cert : NLICert6 := mkRad2Cert L0213Lo L0213Hi L0213Cq L0213Wq

def L0213W : Fin 6 → PInt := rad2W L0213Cert

theorem L0213W_le : ∀ i, (L0213Cert.wq i).toQ ≤ (L0213W i).toQ := rad2W_le _

theorem L0213W_nonneg : ∀ i, 0 ≤ (L0213Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0213Wq i).toQ := by fin_cases i <;> norm_num [L0213Wq, QR.toQ]
  exact h

theorem L0213Shape : L0213Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0213Hlo : ∀ i, ((L0213Lo i).toQ : ℝ) ≤ ((L0213Cq i).toQ : ℝ) := by
  intro i
  have h : (L0213Lo i).toQ ≤ (L0213Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0213Hhi : ∀ i, ((L0213Cq i).toQ : ℝ) ≤ ((L0213Hi i).toQ : ℝ) := by
  intro i
  have h : (L0213Cq i).toQ ≤ (L0213Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0213Hwlo : ∀ i, ((L0213Cq i).toQ : ℝ) - ((L0213Lo i).toQ : ℝ) ≤ ((L0213Wq i).toQ : ℝ) := by
  intro i
  have h : (L0213Cq i).toQ - (L0213Lo i).toQ ≤ (L0213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0213Hwhi : ∀ i, ((L0213Hi i).toQ : ℝ) - ((L0213Cq i).toQ : ℝ) ≤ ((L0213Wq i).toQ : ℝ) := by
  intro i
  have h : (L0213Hi i).toQ - (L0213Cq i).toQ ≤ (L0213Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0213Ctx : NLCtx L0213Cert :=
  mkCtx L0213Cert L0213Hlo L0213Hhi L0213Hwlo L0213Hwhi

/-- **The packed terminal accepts `L0213`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0213Term : pCheckTerm L0213W L0213Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0213TermPos : ∀ x ∈ L0213Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0213Ctx) L0213W_le L0213W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0213Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0213Shape pshapes_len)
    L0213Shape hpos hfoldPS L0213Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0213Bank {x : Fin 6 → ℝ} (hx : x ∈ L0213Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0213TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0214 -/

def L0214Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0214Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0214Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0214Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0214Cert : NLICert6 := mkRad2Cert L0214Lo L0214Hi L0214Cq L0214Wq

def L0214W : Fin 6 → PInt := rad2W L0214Cert

theorem L0214W_le : ∀ i, (L0214Cert.wq i).toQ ≤ (L0214W i).toQ := rad2W_le _

theorem L0214W_nonneg : ∀ i, 0 ≤ (L0214Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0214Wq i).toQ := by fin_cases i <;> norm_num [L0214Wq, QR.toQ]
  exact h

theorem L0214Shape : L0214Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0214Hlo : ∀ i, ((L0214Lo i).toQ : ℝ) ≤ ((L0214Cq i).toQ : ℝ) := by
  intro i
  have h : (L0214Lo i).toQ ≤ (L0214Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0214Hhi : ∀ i, ((L0214Cq i).toQ : ℝ) ≤ ((L0214Hi i).toQ : ℝ) := by
  intro i
  have h : (L0214Cq i).toQ ≤ (L0214Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0214Hwlo : ∀ i, ((L0214Cq i).toQ : ℝ) - ((L0214Lo i).toQ : ℝ) ≤ ((L0214Wq i).toQ : ℝ) := by
  intro i
  have h : (L0214Cq i).toQ - (L0214Lo i).toQ ≤ (L0214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0214Hwhi : ∀ i, ((L0214Hi i).toQ : ℝ) - ((L0214Cq i).toQ : ℝ) ≤ ((L0214Wq i).toQ : ℝ) := by
  intro i
  have h : (L0214Hi i).toQ - (L0214Cq i).toQ ≤ (L0214Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0214Ctx : NLCtx L0214Cert :=
  mkCtx L0214Cert L0214Hlo L0214Hhi L0214Hwlo L0214Hwhi

/-- **The packed terminal accepts `L0214`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0214Term : pCheckTerm L0214W L0214Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0214TermPos : ∀ x ∈ L0214Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0214Ctx) L0214W_le L0214W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0214Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0214Shape pshapes_len)
    L0214Shape hpos hfoldPS L0214Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0214Bank {x : Fin 6 → ℝ} (hx : x ∈ L0214Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0214TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0215 -/

def L0215Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0215Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0215Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0215Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0215Cert : NLICert6 := mkRad2Cert L0215Lo L0215Hi L0215Cq L0215Wq

def L0215W : Fin 6 → PInt := rad2W L0215Cert

theorem L0215W_le : ∀ i, (L0215Cert.wq i).toQ ≤ (L0215W i).toQ := rad2W_le _

theorem L0215W_nonneg : ∀ i, 0 ≤ (L0215Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0215Wq i).toQ := by fin_cases i <;> norm_num [L0215Wq, QR.toQ]
  exact h

theorem L0215Shape : L0215Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0215Hlo : ∀ i, ((L0215Lo i).toQ : ℝ) ≤ ((L0215Cq i).toQ : ℝ) := by
  intro i
  have h : (L0215Lo i).toQ ≤ (L0215Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0215Hhi : ∀ i, ((L0215Cq i).toQ : ℝ) ≤ ((L0215Hi i).toQ : ℝ) := by
  intro i
  have h : (L0215Cq i).toQ ≤ (L0215Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0215Hwlo : ∀ i, ((L0215Cq i).toQ : ℝ) - ((L0215Lo i).toQ : ℝ) ≤ ((L0215Wq i).toQ : ℝ) := by
  intro i
  have h : (L0215Cq i).toQ - (L0215Lo i).toQ ≤ (L0215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0215Hwhi : ∀ i, ((L0215Hi i).toQ : ℝ) - ((L0215Cq i).toQ : ℝ) ≤ ((L0215Wq i).toQ : ℝ) := by
  intro i
  have h : (L0215Hi i).toQ - (L0215Cq i).toQ ≤ (L0215Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0215Ctx : NLCtx L0215Cert :=
  mkCtx L0215Cert L0215Hlo L0215Hhi L0215Hwlo L0215Hwhi

/-- **The packed terminal accepts `L0215`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0215Term : pCheckTerm L0215W L0215Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0215TermPos : ∀ x ∈ L0215Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0215Ctx) L0215W_le L0215W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0215Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0215Shape pshapes_len)
    L0215Shape hpos hfoldPS L0215Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0215Bank {x : Fin 6 → ℝ} (hx : x ∈ L0215Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0215TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0216 -/

def L0216Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0216Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0216Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0216Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0216Cert : NLICert6 := mkRad2Cert L0216Lo L0216Hi L0216Cq L0216Wq

def L0216W : Fin 6 → PInt := rad2W L0216Cert

theorem L0216W_le : ∀ i, (L0216Cert.wq i).toQ ≤ (L0216W i).toQ := rad2W_le _

theorem L0216W_nonneg : ∀ i, 0 ≤ (L0216Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0216Wq i).toQ := by fin_cases i <;> norm_num [L0216Wq, QR.toQ]
  exact h

theorem L0216Shape : L0216Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0216Hlo : ∀ i, ((L0216Lo i).toQ : ℝ) ≤ ((L0216Cq i).toQ : ℝ) := by
  intro i
  have h : (L0216Lo i).toQ ≤ (L0216Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0216Hhi : ∀ i, ((L0216Cq i).toQ : ℝ) ≤ ((L0216Hi i).toQ : ℝ) := by
  intro i
  have h : (L0216Cq i).toQ ≤ (L0216Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0216Hwlo : ∀ i, ((L0216Cq i).toQ : ℝ) - ((L0216Lo i).toQ : ℝ) ≤ ((L0216Wq i).toQ : ℝ) := by
  intro i
  have h : (L0216Cq i).toQ - (L0216Lo i).toQ ≤ (L0216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0216Hwhi : ∀ i, ((L0216Hi i).toQ : ℝ) - ((L0216Cq i).toQ : ℝ) ≤ ((L0216Wq i).toQ : ℝ) := by
  intro i
  have h : (L0216Hi i).toQ - (L0216Cq i).toQ ≤ (L0216Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0216Ctx : NLCtx L0216Cert :=
  mkCtx L0216Cert L0216Hlo L0216Hhi L0216Hwlo L0216Hwhi

/-- **The packed terminal accepts `L0216`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0216Term : pCheckTerm L0216W L0216Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0216TermPos : ∀ x ∈ L0216Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0216Ctx) L0216W_le L0216W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0216Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0216Shape pshapes_len)
    L0216Shape hpos hfoldPS L0216Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0216Bank {x : Fin 6 → ℝ} (hx : x ∈ L0216Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0216TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0217 -/

def L0217Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0217Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0217Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0217Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0217Cert : NLICert6 := mkRad2Cert L0217Lo L0217Hi L0217Cq L0217Wq

def L0217W : Fin 6 → PInt := rad2W L0217Cert

theorem L0217W_le : ∀ i, (L0217Cert.wq i).toQ ≤ (L0217W i).toQ := rad2W_le _

theorem L0217W_nonneg : ∀ i, 0 ≤ (L0217Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0217Wq i).toQ := by fin_cases i <;> norm_num [L0217Wq, QR.toQ]
  exact h

theorem L0217Shape : L0217Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0217Hlo : ∀ i, ((L0217Lo i).toQ : ℝ) ≤ ((L0217Cq i).toQ : ℝ) := by
  intro i
  have h : (L0217Lo i).toQ ≤ (L0217Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0217Hhi : ∀ i, ((L0217Cq i).toQ : ℝ) ≤ ((L0217Hi i).toQ : ℝ) := by
  intro i
  have h : (L0217Cq i).toQ ≤ (L0217Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0217Hwlo : ∀ i, ((L0217Cq i).toQ : ℝ) - ((L0217Lo i).toQ : ℝ) ≤ ((L0217Wq i).toQ : ℝ) := by
  intro i
  have h : (L0217Cq i).toQ - (L0217Lo i).toQ ≤ (L0217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0217Hwhi : ∀ i, ((L0217Hi i).toQ : ℝ) - ((L0217Cq i).toQ : ℝ) ≤ ((L0217Wq i).toQ : ℝ) := by
  intro i
  have h : (L0217Hi i).toQ - (L0217Cq i).toQ ≤ (L0217Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0217Ctx : NLCtx L0217Cert :=
  mkCtx L0217Cert L0217Hlo L0217Hhi L0217Hwlo L0217Hwhi

/-- **The packed terminal accepts `L0217`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0217Term : pCheckTerm L0217W L0217Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0217TermPos : ∀ x ∈ L0217Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0217Ctx) L0217W_le L0217W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0217Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0217Shape pshapes_len)
    L0217Shape hpos hfoldPS L0217Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0217Bank {x : Fin 6 → ℝ} (hx : x ∈ L0217Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0217TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0218 -/

def L0218Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0218Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0218Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0218Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0218Cert : NLICert6 := mkRad2Cert L0218Lo L0218Hi L0218Cq L0218Wq

def L0218W : Fin 6 → PInt := rad2W L0218Cert

theorem L0218W_le : ∀ i, (L0218Cert.wq i).toQ ≤ (L0218W i).toQ := rad2W_le _

theorem L0218W_nonneg : ∀ i, 0 ≤ (L0218Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0218Wq i).toQ := by fin_cases i <;> norm_num [L0218Wq, QR.toQ]
  exact h

theorem L0218Shape : L0218Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0218Hlo : ∀ i, ((L0218Lo i).toQ : ℝ) ≤ ((L0218Cq i).toQ : ℝ) := by
  intro i
  have h : (L0218Lo i).toQ ≤ (L0218Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0218Hhi : ∀ i, ((L0218Cq i).toQ : ℝ) ≤ ((L0218Hi i).toQ : ℝ) := by
  intro i
  have h : (L0218Cq i).toQ ≤ (L0218Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0218Hwlo : ∀ i, ((L0218Cq i).toQ : ℝ) - ((L0218Lo i).toQ : ℝ) ≤ ((L0218Wq i).toQ : ℝ) := by
  intro i
  have h : (L0218Cq i).toQ - (L0218Lo i).toQ ≤ (L0218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0218Hwhi : ∀ i, ((L0218Hi i).toQ : ℝ) - ((L0218Cq i).toQ : ℝ) ≤ ((L0218Wq i).toQ : ℝ) := by
  intro i
  have h : (L0218Hi i).toQ - (L0218Cq i).toQ ≤ (L0218Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0218Ctx : NLCtx L0218Cert :=
  mkCtx L0218Cert L0218Hlo L0218Hhi L0218Hwlo L0218Hwhi

/-- **The packed terminal accepts `L0218`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0218Term : pCheckTerm L0218W L0218Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0218TermPos : ∀ x ∈ L0218Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0218Ctx) L0218W_le L0218W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0218Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0218Shape pshapes_len)
    L0218Shape hpos hfoldPS L0218Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0218Bank {x : Fin 6 → ℝ} (hx : x ∈ L0218Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0218TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0219 -/

def L0219Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0219Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0219Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0219Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0219Cert : NLICert6 := mkRad2Cert L0219Lo L0219Hi L0219Cq L0219Wq

def L0219W : Fin 6 → PInt := rad2W L0219Cert

theorem L0219W_le : ∀ i, (L0219Cert.wq i).toQ ≤ (L0219W i).toQ := rad2W_le _

theorem L0219W_nonneg : ∀ i, 0 ≤ (L0219Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0219Wq i).toQ := by fin_cases i <;> norm_num [L0219Wq, QR.toQ]
  exact h

theorem L0219Shape : L0219Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0219Hlo : ∀ i, ((L0219Lo i).toQ : ℝ) ≤ ((L0219Cq i).toQ : ℝ) := by
  intro i
  have h : (L0219Lo i).toQ ≤ (L0219Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0219Hhi : ∀ i, ((L0219Cq i).toQ : ℝ) ≤ ((L0219Hi i).toQ : ℝ) := by
  intro i
  have h : (L0219Cq i).toQ ≤ (L0219Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0219Hwlo : ∀ i, ((L0219Cq i).toQ : ℝ) - ((L0219Lo i).toQ : ℝ) ≤ ((L0219Wq i).toQ : ℝ) := by
  intro i
  have h : (L0219Cq i).toQ - (L0219Lo i).toQ ≤ (L0219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0219Hwhi : ∀ i, ((L0219Hi i).toQ : ℝ) - ((L0219Cq i).toQ : ℝ) ≤ ((L0219Wq i).toQ : ℝ) := by
  intro i
  have h : (L0219Hi i).toQ - (L0219Cq i).toQ ≤ (L0219Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0219Ctx : NLCtx L0219Cert :=
  mkCtx L0219Cert L0219Hlo L0219Hhi L0219Hwlo L0219Hwhi

/-- **The packed terminal accepts `L0219`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0219Term : pCheckTerm L0219W L0219Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0219TermPos : ∀ x ∈ L0219Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0219Ctx) L0219W_le L0219W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0219Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0219Shape pshapes_len)
    L0219Shape hpos hfoldPS L0219Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0219Bank {x : Fin 6 → ℝ} (hx : x ∈ L0219Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0219TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0220 -/

def L0220Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0220Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0220Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0220Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0220Cert : NLICert6 := mkRad2Cert L0220Lo L0220Hi L0220Cq L0220Wq

def L0220W : Fin 6 → PInt := rad2W L0220Cert

theorem L0220W_le : ∀ i, (L0220Cert.wq i).toQ ≤ (L0220W i).toQ := rad2W_le _

theorem L0220W_nonneg : ∀ i, 0 ≤ (L0220Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0220Wq i).toQ := by fin_cases i <;> norm_num [L0220Wq, QR.toQ]
  exact h

theorem L0220Shape : L0220Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0220Hlo : ∀ i, ((L0220Lo i).toQ : ℝ) ≤ ((L0220Cq i).toQ : ℝ) := by
  intro i
  have h : (L0220Lo i).toQ ≤ (L0220Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0220Hhi : ∀ i, ((L0220Cq i).toQ : ℝ) ≤ ((L0220Hi i).toQ : ℝ) := by
  intro i
  have h : (L0220Cq i).toQ ≤ (L0220Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0220Hwlo : ∀ i, ((L0220Cq i).toQ : ℝ) - ((L0220Lo i).toQ : ℝ) ≤ ((L0220Wq i).toQ : ℝ) := by
  intro i
  have h : (L0220Cq i).toQ - (L0220Lo i).toQ ≤ (L0220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0220Hwhi : ∀ i, ((L0220Hi i).toQ : ℝ) - ((L0220Cq i).toQ : ℝ) ≤ ((L0220Wq i).toQ : ℝ) := by
  intro i
  have h : (L0220Hi i).toQ - (L0220Cq i).toQ ≤ (L0220Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0220Ctx : NLCtx L0220Cert :=
  mkCtx L0220Cert L0220Hlo L0220Hhi L0220Hwlo L0220Hwhi

/-- **The packed terminal accepts `L0220`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0220Term : pCheckTerm L0220W L0220Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0220TermPos : ∀ x ∈ L0220Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0220Ctx) L0220W_le L0220W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0220Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0220Shape pshapes_len)
    L0220Shape hpos hfoldPS L0220Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0220Bank {x : Fin 6 → ℝ} (hx : x ∈ L0220Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0220TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0221 -/

def L0221Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0221Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0221Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0221Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0221Cert : NLICert6 := mkRad2Cert L0221Lo L0221Hi L0221Cq L0221Wq

def L0221W : Fin 6 → PInt := rad2W L0221Cert

theorem L0221W_le : ∀ i, (L0221Cert.wq i).toQ ≤ (L0221W i).toQ := rad2W_le _

theorem L0221W_nonneg : ∀ i, 0 ≤ (L0221Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0221Wq i).toQ := by fin_cases i <;> norm_num [L0221Wq, QR.toQ]
  exact h

theorem L0221Shape : L0221Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0221Hlo : ∀ i, ((L0221Lo i).toQ : ℝ) ≤ ((L0221Cq i).toQ : ℝ) := by
  intro i
  have h : (L0221Lo i).toQ ≤ (L0221Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0221Hhi : ∀ i, ((L0221Cq i).toQ : ℝ) ≤ ((L0221Hi i).toQ : ℝ) := by
  intro i
  have h : (L0221Cq i).toQ ≤ (L0221Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0221Hwlo : ∀ i, ((L0221Cq i).toQ : ℝ) - ((L0221Lo i).toQ : ℝ) ≤ ((L0221Wq i).toQ : ℝ) := by
  intro i
  have h : (L0221Cq i).toQ - (L0221Lo i).toQ ≤ (L0221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0221Hwhi : ∀ i, ((L0221Hi i).toQ : ℝ) - ((L0221Cq i).toQ : ℝ) ≤ ((L0221Wq i).toQ : ℝ) := by
  intro i
  have h : (L0221Hi i).toQ - (L0221Cq i).toQ ≤ (L0221Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0221Ctx : NLCtx L0221Cert :=
  mkCtx L0221Cert L0221Hlo L0221Hhi L0221Hwlo L0221Hwhi

/-- **The packed terminal accepts `L0221`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0221Term : pCheckTerm L0221W L0221Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0221TermPos : ∀ x ∈ L0221Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0221Ctx) L0221W_le L0221W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0221Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0221Shape pshapes_len)
    L0221Shape hpos hfoldPS L0221Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0221Bank {x : Fin 6 → ℝ} (hx : x ∈ L0221Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0221TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0222 -/

def L0222Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0222Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0222Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0222Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0222Cert : NLICert6 := mkRad2Cert L0222Lo L0222Hi L0222Cq L0222Wq

def L0222W : Fin 6 → PInt := rad2W L0222Cert

theorem L0222W_le : ∀ i, (L0222Cert.wq i).toQ ≤ (L0222W i).toQ := rad2W_le _

theorem L0222W_nonneg : ∀ i, 0 ≤ (L0222Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0222Wq i).toQ := by fin_cases i <;> norm_num [L0222Wq, QR.toQ]
  exact h

theorem L0222Shape : L0222Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0222Hlo : ∀ i, ((L0222Lo i).toQ : ℝ) ≤ ((L0222Cq i).toQ : ℝ) := by
  intro i
  have h : (L0222Lo i).toQ ≤ (L0222Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0222Hhi : ∀ i, ((L0222Cq i).toQ : ℝ) ≤ ((L0222Hi i).toQ : ℝ) := by
  intro i
  have h : (L0222Cq i).toQ ≤ (L0222Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0222Hwlo : ∀ i, ((L0222Cq i).toQ : ℝ) - ((L0222Lo i).toQ : ℝ) ≤ ((L0222Wq i).toQ : ℝ) := by
  intro i
  have h : (L0222Cq i).toQ - (L0222Lo i).toQ ≤ (L0222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0222Hwhi : ∀ i, ((L0222Hi i).toQ : ℝ) - ((L0222Cq i).toQ : ℝ) ≤ ((L0222Wq i).toQ : ℝ) := by
  intro i
  have h : (L0222Hi i).toQ - (L0222Cq i).toQ ≤ (L0222Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0222Ctx : NLCtx L0222Cert :=
  mkCtx L0222Cert L0222Hlo L0222Hhi L0222Hwlo L0222Hwhi

/-- **The packed terminal accepts `L0222`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0222Term : pCheckTerm L0222W L0222Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0222TermPos : ∀ x ∈ L0222Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0222Ctx) L0222W_le L0222W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0222Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0222Shape pshapes_len)
    L0222Shape hpos hfoldPS L0222Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0222Bank {x : Fin 6 → ℝ} (hx : x ∈ L0222Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0222TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0223 -/

def L0223Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0223Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0223Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0223Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0223Cert : NLICert6 := mkRad2Cert L0223Lo L0223Hi L0223Cq L0223Wq

def L0223W : Fin 6 → PInt := rad2W L0223Cert

theorem L0223W_le : ∀ i, (L0223Cert.wq i).toQ ≤ (L0223W i).toQ := rad2W_le _

theorem L0223W_nonneg : ∀ i, 0 ≤ (L0223Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0223Wq i).toQ := by fin_cases i <;> norm_num [L0223Wq, QR.toQ]
  exact h

theorem L0223Shape : L0223Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0223Hlo : ∀ i, ((L0223Lo i).toQ : ℝ) ≤ ((L0223Cq i).toQ : ℝ) := by
  intro i
  have h : (L0223Lo i).toQ ≤ (L0223Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0223Hhi : ∀ i, ((L0223Cq i).toQ : ℝ) ≤ ((L0223Hi i).toQ : ℝ) := by
  intro i
  have h : (L0223Cq i).toQ ≤ (L0223Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0223Hwlo : ∀ i, ((L0223Cq i).toQ : ℝ) - ((L0223Lo i).toQ : ℝ) ≤ ((L0223Wq i).toQ : ℝ) := by
  intro i
  have h : (L0223Cq i).toQ - (L0223Lo i).toQ ≤ (L0223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0223Hwhi : ∀ i, ((L0223Hi i).toQ : ℝ) - ((L0223Cq i).toQ : ℝ) ≤ ((L0223Wq i).toQ : ℝ) := by
  intro i
  have h : (L0223Hi i).toQ - (L0223Cq i).toQ ≤ (L0223Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0223Ctx : NLCtx L0223Cert :=
  mkCtx L0223Cert L0223Hlo L0223Hhi L0223Hwlo L0223Hwhi

/-- **The packed terminal accepts `L0223`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0223Term : pCheckTerm L0223W L0223Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0223TermPos : ∀ x ∈ L0223Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0223Ctx) L0223W_le L0223W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0223Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0223Shape pshapes_len)
    L0223Shape hpos hfoldPS L0223Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0223Bank {x : Fin 6 → ℝ} (hx : x ∈ L0223Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0223TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
