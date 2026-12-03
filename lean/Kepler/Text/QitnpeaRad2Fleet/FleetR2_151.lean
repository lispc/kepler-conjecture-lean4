/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_151 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2416 -/

def L2416Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2416Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2416Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2416Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2416Cert : NLICert6 := mkRad2Cert L2416Lo L2416Hi L2416Cq L2416Wq

def L2416W : Fin 6 → PInt := rad2W L2416Cert

theorem L2416W_le : ∀ i, (L2416Cert.wq i).toQ ≤ (L2416W i).toQ := rad2W_le _

theorem L2416W_nonneg : ∀ i, 0 ≤ (L2416Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2416Wq i).toQ := by fin_cases i <;> norm_num [L2416Wq, QR.toQ]
  exact h

theorem L2416Shape : L2416Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2416Hlo : ∀ i, ((L2416Lo i).toQ : ℝ) ≤ ((L2416Cq i).toQ : ℝ) := by
  intro i
  have h : (L2416Lo i).toQ ≤ (L2416Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2416Hhi : ∀ i, ((L2416Cq i).toQ : ℝ) ≤ ((L2416Hi i).toQ : ℝ) := by
  intro i
  have h : (L2416Cq i).toQ ≤ (L2416Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2416Hwlo : ∀ i, ((L2416Cq i).toQ : ℝ) - ((L2416Lo i).toQ : ℝ) ≤ ((L2416Wq i).toQ : ℝ) := by
  intro i
  have h : (L2416Cq i).toQ - (L2416Lo i).toQ ≤ (L2416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2416Hwhi : ∀ i, ((L2416Hi i).toQ : ℝ) - ((L2416Cq i).toQ : ℝ) ≤ ((L2416Wq i).toQ : ℝ) := by
  intro i
  have h : (L2416Hi i).toQ - (L2416Cq i).toQ ≤ (L2416Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2416Ctx : NLCtx L2416Cert :=
  mkCtx L2416Cert L2416Hlo L2416Hhi L2416Hwlo L2416Hwhi

/-- **The packed terminal accepts `L2416`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2416Term : pCheckTerm L2416W L2416Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2416TermPos : ∀ x ∈ L2416Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2416Ctx) L2416W_le L2416W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2416Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2416Shape pshapes_len)
    L2416Shape hpos hfoldPS L2416Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2416Bank {x : Fin 6 → ℝ} (hx : x ∈ L2416Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2416TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2417 -/

def L2417Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2417Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2417Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2417Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2417Cert : NLICert6 := mkRad2Cert L2417Lo L2417Hi L2417Cq L2417Wq

def L2417W : Fin 6 → PInt := rad2W L2417Cert

theorem L2417W_le : ∀ i, (L2417Cert.wq i).toQ ≤ (L2417W i).toQ := rad2W_le _

theorem L2417W_nonneg : ∀ i, 0 ≤ (L2417Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2417Wq i).toQ := by fin_cases i <;> norm_num [L2417Wq, QR.toQ]
  exact h

theorem L2417Shape : L2417Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2417Hlo : ∀ i, ((L2417Lo i).toQ : ℝ) ≤ ((L2417Cq i).toQ : ℝ) := by
  intro i
  have h : (L2417Lo i).toQ ≤ (L2417Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2417Hhi : ∀ i, ((L2417Cq i).toQ : ℝ) ≤ ((L2417Hi i).toQ : ℝ) := by
  intro i
  have h : (L2417Cq i).toQ ≤ (L2417Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2417Hwlo : ∀ i, ((L2417Cq i).toQ : ℝ) - ((L2417Lo i).toQ : ℝ) ≤ ((L2417Wq i).toQ : ℝ) := by
  intro i
  have h : (L2417Cq i).toQ - (L2417Lo i).toQ ≤ (L2417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2417Hwhi : ∀ i, ((L2417Hi i).toQ : ℝ) - ((L2417Cq i).toQ : ℝ) ≤ ((L2417Wq i).toQ : ℝ) := by
  intro i
  have h : (L2417Hi i).toQ - (L2417Cq i).toQ ≤ (L2417Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2417Ctx : NLCtx L2417Cert :=
  mkCtx L2417Cert L2417Hlo L2417Hhi L2417Hwlo L2417Hwhi

/-- **The packed terminal accepts `L2417`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2417Term : pCheckTerm L2417W L2417Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2417TermPos : ∀ x ∈ L2417Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2417Ctx) L2417W_le L2417W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2417Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2417Shape pshapes_len)
    L2417Shape hpos hfoldPS L2417Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2417Bank {x : Fin 6 → ℝ} (hx : x ∈ L2417Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2417TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2418 -/

def L2418Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2418Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2418Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2418Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2418Cert : NLICert6 := mkRad2Cert L2418Lo L2418Hi L2418Cq L2418Wq

def L2418W : Fin 6 → PInt := rad2W L2418Cert

theorem L2418W_le : ∀ i, (L2418Cert.wq i).toQ ≤ (L2418W i).toQ := rad2W_le _

theorem L2418W_nonneg : ∀ i, 0 ≤ (L2418Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2418Wq i).toQ := by fin_cases i <;> norm_num [L2418Wq, QR.toQ]
  exact h

theorem L2418Shape : L2418Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2418Hlo : ∀ i, ((L2418Lo i).toQ : ℝ) ≤ ((L2418Cq i).toQ : ℝ) := by
  intro i
  have h : (L2418Lo i).toQ ≤ (L2418Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2418Hhi : ∀ i, ((L2418Cq i).toQ : ℝ) ≤ ((L2418Hi i).toQ : ℝ) := by
  intro i
  have h : (L2418Cq i).toQ ≤ (L2418Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2418Hwlo : ∀ i, ((L2418Cq i).toQ : ℝ) - ((L2418Lo i).toQ : ℝ) ≤ ((L2418Wq i).toQ : ℝ) := by
  intro i
  have h : (L2418Cq i).toQ - (L2418Lo i).toQ ≤ (L2418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2418Hwhi : ∀ i, ((L2418Hi i).toQ : ℝ) - ((L2418Cq i).toQ : ℝ) ≤ ((L2418Wq i).toQ : ℝ) := by
  intro i
  have h : (L2418Hi i).toQ - (L2418Cq i).toQ ≤ (L2418Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2418Ctx : NLCtx L2418Cert :=
  mkCtx L2418Cert L2418Hlo L2418Hhi L2418Hwlo L2418Hwhi

/-- **The packed terminal accepts `L2418`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2418Term : pCheckTerm L2418W L2418Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2418TermPos : ∀ x ∈ L2418Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2418Ctx) L2418W_le L2418W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2418Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2418Shape pshapes_len)
    L2418Shape hpos hfoldPS L2418Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2418Bank {x : Fin 6 → ℝ} (hx : x ∈ L2418Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2418TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2419 -/

def L2419Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2419Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2419Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2419Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2419Cert : NLICert6 := mkRad2Cert L2419Lo L2419Hi L2419Cq L2419Wq

def L2419W : Fin 6 → PInt := rad2W L2419Cert

theorem L2419W_le : ∀ i, (L2419Cert.wq i).toQ ≤ (L2419W i).toQ := rad2W_le _

theorem L2419W_nonneg : ∀ i, 0 ≤ (L2419Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2419Wq i).toQ := by fin_cases i <;> norm_num [L2419Wq, QR.toQ]
  exact h

theorem L2419Shape : L2419Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2419Hlo : ∀ i, ((L2419Lo i).toQ : ℝ) ≤ ((L2419Cq i).toQ : ℝ) := by
  intro i
  have h : (L2419Lo i).toQ ≤ (L2419Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2419Hhi : ∀ i, ((L2419Cq i).toQ : ℝ) ≤ ((L2419Hi i).toQ : ℝ) := by
  intro i
  have h : (L2419Cq i).toQ ≤ (L2419Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2419Hwlo : ∀ i, ((L2419Cq i).toQ : ℝ) - ((L2419Lo i).toQ : ℝ) ≤ ((L2419Wq i).toQ : ℝ) := by
  intro i
  have h : (L2419Cq i).toQ - (L2419Lo i).toQ ≤ (L2419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2419Hwhi : ∀ i, ((L2419Hi i).toQ : ℝ) - ((L2419Cq i).toQ : ℝ) ≤ ((L2419Wq i).toQ : ℝ) := by
  intro i
  have h : (L2419Hi i).toQ - (L2419Cq i).toQ ≤ (L2419Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2419Ctx : NLCtx L2419Cert :=
  mkCtx L2419Cert L2419Hlo L2419Hhi L2419Hwlo L2419Hwhi

/-- **The packed terminal accepts `L2419`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2419Term : pCheckTerm L2419W L2419Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2419TermPos : ∀ x ∈ L2419Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2419Ctx) L2419W_le L2419W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2419Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2419Shape pshapes_len)
    L2419Shape hpos hfoldPS L2419Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2419Bank {x : Fin 6 → ℝ} (hx : x ∈ L2419Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2419TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2420 -/

def L2420Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2420Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2420Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2420Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2420Cert : NLICert6 := mkRad2Cert L2420Lo L2420Hi L2420Cq L2420Wq

def L2420W : Fin 6 → PInt := rad2W L2420Cert

theorem L2420W_le : ∀ i, (L2420Cert.wq i).toQ ≤ (L2420W i).toQ := rad2W_le _

theorem L2420W_nonneg : ∀ i, 0 ≤ (L2420Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2420Wq i).toQ := by fin_cases i <;> norm_num [L2420Wq, QR.toQ]
  exact h

theorem L2420Shape : L2420Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2420Hlo : ∀ i, ((L2420Lo i).toQ : ℝ) ≤ ((L2420Cq i).toQ : ℝ) := by
  intro i
  have h : (L2420Lo i).toQ ≤ (L2420Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2420Hhi : ∀ i, ((L2420Cq i).toQ : ℝ) ≤ ((L2420Hi i).toQ : ℝ) := by
  intro i
  have h : (L2420Cq i).toQ ≤ (L2420Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2420Hwlo : ∀ i, ((L2420Cq i).toQ : ℝ) - ((L2420Lo i).toQ : ℝ) ≤ ((L2420Wq i).toQ : ℝ) := by
  intro i
  have h : (L2420Cq i).toQ - (L2420Lo i).toQ ≤ (L2420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2420Hwhi : ∀ i, ((L2420Hi i).toQ : ℝ) - ((L2420Cq i).toQ : ℝ) ≤ ((L2420Wq i).toQ : ℝ) := by
  intro i
  have h : (L2420Hi i).toQ - (L2420Cq i).toQ ≤ (L2420Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2420Ctx : NLCtx L2420Cert :=
  mkCtx L2420Cert L2420Hlo L2420Hhi L2420Hwlo L2420Hwhi

/-- **The packed terminal accepts `L2420`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2420Term : pCheckTerm L2420W L2420Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2420TermPos : ∀ x ∈ L2420Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2420Ctx) L2420W_le L2420W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2420Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2420Shape pshapes_len)
    L2420Shape hpos hfoldPS L2420Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2420Bank {x : Fin 6 → ℝ} (hx : x ∈ L2420Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2420TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2421 -/

def L2421Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2421Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2421Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2421Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2421Cert : NLICert6 := mkRad2Cert L2421Lo L2421Hi L2421Cq L2421Wq

def L2421W : Fin 6 → PInt := rad2W L2421Cert

theorem L2421W_le : ∀ i, (L2421Cert.wq i).toQ ≤ (L2421W i).toQ := rad2W_le _

theorem L2421W_nonneg : ∀ i, 0 ≤ (L2421Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2421Wq i).toQ := by fin_cases i <;> norm_num [L2421Wq, QR.toQ]
  exact h

theorem L2421Shape : L2421Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2421Hlo : ∀ i, ((L2421Lo i).toQ : ℝ) ≤ ((L2421Cq i).toQ : ℝ) := by
  intro i
  have h : (L2421Lo i).toQ ≤ (L2421Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2421Hhi : ∀ i, ((L2421Cq i).toQ : ℝ) ≤ ((L2421Hi i).toQ : ℝ) := by
  intro i
  have h : (L2421Cq i).toQ ≤ (L2421Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2421Hwlo : ∀ i, ((L2421Cq i).toQ : ℝ) - ((L2421Lo i).toQ : ℝ) ≤ ((L2421Wq i).toQ : ℝ) := by
  intro i
  have h : (L2421Cq i).toQ - (L2421Lo i).toQ ≤ (L2421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2421Hwhi : ∀ i, ((L2421Hi i).toQ : ℝ) - ((L2421Cq i).toQ : ℝ) ≤ ((L2421Wq i).toQ : ℝ) := by
  intro i
  have h : (L2421Hi i).toQ - (L2421Cq i).toQ ≤ (L2421Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2421Ctx : NLCtx L2421Cert :=
  mkCtx L2421Cert L2421Hlo L2421Hhi L2421Hwlo L2421Hwhi

/-- **The packed terminal accepts `L2421`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2421Term : pCheckTerm L2421W L2421Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2421TermPos : ∀ x ∈ L2421Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2421Ctx) L2421W_le L2421W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2421Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2421Shape pshapes_len)
    L2421Shape hpos hfoldPS L2421Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2421Bank {x : Fin 6 → ℝ} (hx : x ∈ L2421Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2421TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2422 -/

def L2422Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2422Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2422Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2422Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2422Cert : NLICert6 := mkRad2Cert L2422Lo L2422Hi L2422Cq L2422Wq

def L2422W : Fin 6 → PInt := rad2W L2422Cert

theorem L2422W_le : ∀ i, (L2422Cert.wq i).toQ ≤ (L2422W i).toQ := rad2W_le _

theorem L2422W_nonneg : ∀ i, 0 ≤ (L2422Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2422Wq i).toQ := by fin_cases i <;> norm_num [L2422Wq, QR.toQ]
  exact h

theorem L2422Shape : L2422Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2422Hlo : ∀ i, ((L2422Lo i).toQ : ℝ) ≤ ((L2422Cq i).toQ : ℝ) := by
  intro i
  have h : (L2422Lo i).toQ ≤ (L2422Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2422Hhi : ∀ i, ((L2422Cq i).toQ : ℝ) ≤ ((L2422Hi i).toQ : ℝ) := by
  intro i
  have h : (L2422Cq i).toQ ≤ (L2422Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2422Hwlo : ∀ i, ((L2422Cq i).toQ : ℝ) - ((L2422Lo i).toQ : ℝ) ≤ ((L2422Wq i).toQ : ℝ) := by
  intro i
  have h : (L2422Cq i).toQ - (L2422Lo i).toQ ≤ (L2422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2422Hwhi : ∀ i, ((L2422Hi i).toQ : ℝ) - ((L2422Cq i).toQ : ℝ) ≤ ((L2422Wq i).toQ : ℝ) := by
  intro i
  have h : (L2422Hi i).toQ - (L2422Cq i).toQ ≤ (L2422Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2422Ctx : NLCtx L2422Cert :=
  mkCtx L2422Cert L2422Hlo L2422Hhi L2422Hwlo L2422Hwhi

/-- **The packed terminal accepts `L2422`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2422Term : pCheckTerm L2422W L2422Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2422TermPos : ∀ x ∈ L2422Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2422Ctx) L2422W_le L2422W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2422Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2422Shape pshapes_len)
    L2422Shape hpos hfoldPS L2422Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2422Bank {x : Fin 6 → ℝ} (hx : x ∈ L2422Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2422TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2423 -/

def L2423Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2423Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2423Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2423Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2423Cert : NLICert6 := mkRad2Cert L2423Lo L2423Hi L2423Cq L2423Wq

def L2423W : Fin 6 → PInt := rad2W L2423Cert

theorem L2423W_le : ∀ i, (L2423Cert.wq i).toQ ≤ (L2423W i).toQ := rad2W_le _

theorem L2423W_nonneg : ∀ i, 0 ≤ (L2423Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2423Wq i).toQ := by fin_cases i <;> norm_num [L2423Wq, QR.toQ]
  exact h

theorem L2423Shape : L2423Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2423Hlo : ∀ i, ((L2423Lo i).toQ : ℝ) ≤ ((L2423Cq i).toQ : ℝ) := by
  intro i
  have h : (L2423Lo i).toQ ≤ (L2423Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2423Hhi : ∀ i, ((L2423Cq i).toQ : ℝ) ≤ ((L2423Hi i).toQ : ℝ) := by
  intro i
  have h : (L2423Cq i).toQ ≤ (L2423Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2423Hwlo : ∀ i, ((L2423Cq i).toQ : ℝ) - ((L2423Lo i).toQ : ℝ) ≤ ((L2423Wq i).toQ : ℝ) := by
  intro i
  have h : (L2423Cq i).toQ - (L2423Lo i).toQ ≤ (L2423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2423Hwhi : ∀ i, ((L2423Hi i).toQ : ℝ) - ((L2423Cq i).toQ : ℝ) ≤ ((L2423Wq i).toQ : ℝ) := by
  intro i
  have h : (L2423Hi i).toQ - (L2423Cq i).toQ ≤ (L2423Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2423Ctx : NLCtx L2423Cert :=
  mkCtx L2423Cert L2423Hlo L2423Hhi L2423Hwlo L2423Hwhi

/-- **The packed terminal accepts `L2423`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2423Term : pCheckTerm L2423W L2423Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2423TermPos : ∀ x ∈ L2423Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2423Ctx) L2423W_le L2423W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2423Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2423Shape pshapes_len)
    L2423Shape hpos hfoldPS L2423Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2423Bank {x : Fin 6 → ℝ} (hx : x ∈ L2423Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2423TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2424 -/

def L2424Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2424Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2424Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2424Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2424Cert : NLICert6 := mkRad2Cert L2424Lo L2424Hi L2424Cq L2424Wq

def L2424W : Fin 6 → PInt := rad2W L2424Cert

theorem L2424W_le : ∀ i, (L2424Cert.wq i).toQ ≤ (L2424W i).toQ := rad2W_le _

theorem L2424W_nonneg : ∀ i, 0 ≤ (L2424Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2424Wq i).toQ := by fin_cases i <;> norm_num [L2424Wq, QR.toQ]
  exact h

theorem L2424Shape : L2424Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2424Hlo : ∀ i, ((L2424Lo i).toQ : ℝ) ≤ ((L2424Cq i).toQ : ℝ) := by
  intro i
  have h : (L2424Lo i).toQ ≤ (L2424Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2424Hhi : ∀ i, ((L2424Cq i).toQ : ℝ) ≤ ((L2424Hi i).toQ : ℝ) := by
  intro i
  have h : (L2424Cq i).toQ ≤ (L2424Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2424Hwlo : ∀ i, ((L2424Cq i).toQ : ℝ) - ((L2424Lo i).toQ : ℝ) ≤ ((L2424Wq i).toQ : ℝ) := by
  intro i
  have h : (L2424Cq i).toQ - (L2424Lo i).toQ ≤ (L2424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2424Hwhi : ∀ i, ((L2424Hi i).toQ : ℝ) - ((L2424Cq i).toQ : ℝ) ≤ ((L2424Wq i).toQ : ℝ) := by
  intro i
  have h : (L2424Hi i).toQ - (L2424Cq i).toQ ≤ (L2424Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2424Ctx : NLCtx L2424Cert :=
  mkCtx L2424Cert L2424Hlo L2424Hhi L2424Hwlo L2424Hwhi

/-- **The packed terminal accepts `L2424`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2424Term : pCheckTerm L2424W L2424Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2424TermPos : ∀ x ∈ L2424Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2424Ctx) L2424W_le L2424W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2424Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2424Shape pshapes_len)
    L2424Shape hpos hfoldPS L2424Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2424Bank {x : Fin 6 → ℝ} (hx : x ∈ L2424Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2424TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2425 -/

def L2425Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2425Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2425Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2425Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2425Cert : NLICert6 := mkRad2Cert L2425Lo L2425Hi L2425Cq L2425Wq

def L2425W : Fin 6 → PInt := rad2W L2425Cert

theorem L2425W_le : ∀ i, (L2425Cert.wq i).toQ ≤ (L2425W i).toQ := rad2W_le _

theorem L2425W_nonneg : ∀ i, 0 ≤ (L2425Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2425Wq i).toQ := by fin_cases i <;> norm_num [L2425Wq, QR.toQ]
  exact h

theorem L2425Shape : L2425Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2425Hlo : ∀ i, ((L2425Lo i).toQ : ℝ) ≤ ((L2425Cq i).toQ : ℝ) := by
  intro i
  have h : (L2425Lo i).toQ ≤ (L2425Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2425Hhi : ∀ i, ((L2425Cq i).toQ : ℝ) ≤ ((L2425Hi i).toQ : ℝ) := by
  intro i
  have h : (L2425Cq i).toQ ≤ (L2425Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2425Hwlo : ∀ i, ((L2425Cq i).toQ : ℝ) - ((L2425Lo i).toQ : ℝ) ≤ ((L2425Wq i).toQ : ℝ) := by
  intro i
  have h : (L2425Cq i).toQ - (L2425Lo i).toQ ≤ (L2425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2425Hwhi : ∀ i, ((L2425Hi i).toQ : ℝ) - ((L2425Cq i).toQ : ℝ) ≤ ((L2425Wq i).toQ : ℝ) := by
  intro i
  have h : (L2425Hi i).toQ - (L2425Cq i).toQ ≤ (L2425Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2425Ctx : NLCtx L2425Cert :=
  mkCtx L2425Cert L2425Hlo L2425Hhi L2425Hwlo L2425Hwhi

/-- **The packed terminal accepts `L2425`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2425Term : pCheckTerm L2425W L2425Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2425TermPos : ∀ x ∈ L2425Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2425Ctx) L2425W_le L2425W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2425Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2425Shape pshapes_len)
    L2425Shape hpos hfoldPS L2425Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2425Bank {x : Fin 6 → ℝ} (hx : x ∈ L2425Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2425TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2426 -/

def L2426Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2426Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2426Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2426Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2426Cert : NLICert6 := mkRad2Cert L2426Lo L2426Hi L2426Cq L2426Wq

def L2426W : Fin 6 → PInt := rad2W L2426Cert

theorem L2426W_le : ∀ i, (L2426Cert.wq i).toQ ≤ (L2426W i).toQ := rad2W_le _

theorem L2426W_nonneg : ∀ i, 0 ≤ (L2426Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2426Wq i).toQ := by fin_cases i <;> norm_num [L2426Wq, QR.toQ]
  exact h

theorem L2426Shape : L2426Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2426Hlo : ∀ i, ((L2426Lo i).toQ : ℝ) ≤ ((L2426Cq i).toQ : ℝ) := by
  intro i
  have h : (L2426Lo i).toQ ≤ (L2426Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2426Hhi : ∀ i, ((L2426Cq i).toQ : ℝ) ≤ ((L2426Hi i).toQ : ℝ) := by
  intro i
  have h : (L2426Cq i).toQ ≤ (L2426Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2426Hwlo : ∀ i, ((L2426Cq i).toQ : ℝ) - ((L2426Lo i).toQ : ℝ) ≤ ((L2426Wq i).toQ : ℝ) := by
  intro i
  have h : (L2426Cq i).toQ - (L2426Lo i).toQ ≤ (L2426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2426Hwhi : ∀ i, ((L2426Hi i).toQ : ℝ) - ((L2426Cq i).toQ : ℝ) ≤ ((L2426Wq i).toQ : ℝ) := by
  intro i
  have h : (L2426Hi i).toQ - (L2426Cq i).toQ ≤ (L2426Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2426Ctx : NLCtx L2426Cert :=
  mkCtx L2426Cert L2426Hlo L2426Hhi L2426Hwlo L2426Hwhi

/-- **The packed terminal accepts `L2426`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2426Term : pCheckTerm L2426W L2426Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2426TermPos : ∀ x ∈ L2426Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2426Ctx) L2426W_le L2426W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2426Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2426Shape pshapes_len)
    L2426Shape hpos hfoldPS L2426Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2426Bank {x : Fin 6 → ℝ} (hx : x ∈ L2426Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2426TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2427 -/

def L2427Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2427Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2427Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2427Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2427Cert : NLICert6 := mkRad2Cert L2427Lo L2427Hi L2427Cq L2427Wq

def L2427W : Fin 6 → PInt := rad2W L2427Cert

theorem L2427W_le : ∀ i, (L2427Cert.wq i).toQ ≤ (L2427W i).toQ := rad2W_le _

theorem L2427W_nonneg : ∀ i, 0 ≤ (L2427Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2427Wq i).toQ := by fin_cases i <;> norm_num [L2427Wq, QR.toQ]
  exact h

theorem L2427Shape : L2427Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2427Hlo : ∀ i, ((L2427Lo i).toQ : ℝ) ≤ ((L2427Cq i).toQ : ℝ) := by
  intro i
  have h : (L2427Lo i).toQ ≤ (L2427Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2427Hhi : ∀ i, ((L2427Cq i).toQ : ℝ) ≤ ((L2427Hi i).toQ : ℝ) := by
  intro i
  have h : (L2427Cq i).toQ ≤ (L2427Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2427Hwlo : ∀ i, ((L2427Cq i).toQ : ℝ) - ((L2427Lo i).toQ : ℝ) ≤ ((L2427Wq i).toQ : ℝ) := by
  intro i
  have h : (L2427Cq i).toQ - (L2427Lo i).toQ ≤ (L2427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2427Hwhi : ∀ i, ((L2427Hi i).toQ : ℝ) - ((L2427Cq i).toQ : ℝ) ≤ ((L2427Wq i).toQ : ℝ) := by
  intro i
  have h : (L2427Hi i).toQ - (L2427Cq i).toQ ≤ (L2427Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2427Ctx : NLCtx L2427Cert :=
  mkCtx L2427Cert L2427Hlo L2427Hhi L2427Hwlo L2427Hwhi

/-- **The packed terminal accepts `L2427`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2427Term : pCheckTerm L2427W L2427Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2427TermPos : ∀ x ∈ L2427Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2427Ctx) L2427W_le L2427W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2427Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2427Shape pshapes_len)
    L2427Shape hpos hfoldPS L2427Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2427Bank {x : Fin 6 → ℝ} (hx : x ∈ L2427Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2427TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2428 -/

def L2428Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2428Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2428Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2428Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2428Cert : NLICert6 := mkRad2Cert L2428Lo L2428Hi L2428Cq L2428Wq

def L2428W : Fin 6 → PInt := rad2W L2428Cert

theorem L2428W_le : ∀ i, (L2428Cert.wq i).toQ ≤ (L2428W i).toQ := rad2W_le _

theorem L2428W_nonneg : ∀ i, 0 ≤ (L2428Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2428Wq i).toQ := by fin_cases i <;> norm_num [L2428Wq, QR.toQ]
  exact h

theorem L2428Shape : L2428Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2428Hlo : ∀ i, ((L2428Lo i).toQ : ℝ) ≤ ((L2428Cq i).toQ : ℝ) := by
  intro i
  have h : (L2428Lo i).toQ ≤ (L2428Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2428Hhi : ∀ i, ((L2428Cq i).toQ : ℝ) ≤ ((L2428Hi i).toQ : ℝ) := by
  intro i
  have h : (L2428Cq i).toQ ≤ (L2428Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2428Hwlo : ∀ i, ((L2428Cq i).toQ : ℝ) - ((L2428Lo i).toQ : ℝ) ≤ ((L2428Wq i).toQ : ℝ) := by
  intro i
  have h : (L2428Cq i).toQ - (L2428Lo i).toQ ≤ (L2428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2428Hwhi : ∀ i, ((L2428Hi i).toQ : ℝ) - ((L2428Cq i).toQ : ℝ) ≤ ((L2428Wq i).toQ : ℝ) := by
  intro i
  have h : (L2428Hi i).toQ - (L2428Cq i).toQ ≤ (L2428Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2428Ctx : NLCtx L2428Cert :=
  mkCtx L2428Cert L2428Hlo L2428Hhi L2428Hwlo L2428Hwhi

/-- **The packed terminal accepts `L2428`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2428Term : pCheckTerm L2428W L2428Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2428TermPos : ∀ x ∈ L2428Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2428Ctx) L2428W_le L2428W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2428Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2428Shape pshapes_len)
    L2428Shape hpos hfoldPS L2428Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2428Bank {x : Fin 6 → ℝ} (hx : x ∈ L2428Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2428TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2429 -/

def L2429Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2429Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2429Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2429Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2429Cert : NLICert6 := mkRad2Cert L2429Lo L2429Hi L2429Cq L2429Wq

def L2429W : Fin 6 → PInt := rad2W L2429Cert

theorem L2429W_le : ∀ i, (L2429Cert.wq i).toQ ≤ (L2429W i).toQ := rad2W_le _

theorem L2429W_nonneg : ∀ i, 0 ≤ (L2429Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2429Wq i).toQ := by fin_cases i <;> norm_num [L2429Wq, QR.toQ]
  exact h

theorem L2429Shape : L2429Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2429Hlo : ∀ i, ((L2429Lo i).toQ : ℝ) ≤ ((L2429Cq i).toQ : ℝ) := by
  intro i
  have h : (L2429Lo i).toQ ≤ (L2429Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2429Hhi : ∀ i, ((L2429Cq i).toQ : ℝ) ≤ ((L2429Hi i).toQ : ℝ) := by
  intro i
  have h : (L2429Cq i).toQ ≤ (L2429Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2429Hwlo : ∀ i, ((L2429Cq i).toQ : ℝ) - ((L2429Lo i).toQ : ℝ) ≤ ((L2429Wq i).toQ : ℝ) := by
  intro i
  have h : (L2429Cq i).toQ - (L2429Lo i).toQ ≤ (L2429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2429Hwhi : ∀ i, ((L2429Hi i).toQ : ℝ) - ((L2429Cq i).toQ : ℝ) ≤ ((L2429Wq i).toQ : ℝ) := by
  intro i
  have h : (L2429Hi i).toQ - (L2429Cq i).toQ ≤ (L2429Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2429Ctx : NLCtx L2429Cert :=
  mkCtx L2429Cert L2429Hlo L2429Hhi L2429Hwlo L2429Hwhi

/-- **The packed terminal accepts `L2429`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2429Term : pCheckTerm L2429W L2429Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2429TermPos : ∀ x ∈ L2429Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2429Ctx) L2429W_le L2429W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2429Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2429Shape pshapes_len)
    L2429Shape hpos hfoldPS L2429Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2429Bank {x : Fin 6 → ℝ} (hx : x ∈ L2429Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2429TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2430 -/

def L2430Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(120279 : Int), 49999⟩]
def L2430Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2430Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2430Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2430Cert : NLICert6 := mkRad2Cert L2430Lo L2430Hi L2430Cq L2430Wq

def L2430W : Fin 6 → PInt := rad2W L2430Cert

theorem L2430W_le : ∀ i, (L2430Cert.wq i).toQ ≤ (L2430W i).toQ := rad2W_le _

theorem L2430W_nonneg : ∀ i, 0 ≤ (L2430Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2430Wq i).toQ := by fin_cases i <;> norm_num [L2430Wq, QR.toQ]
  exact h

theorem L2430Shape : L2430Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2430Hlo : ∀ i, ((L2430Lo i).toQ : ℝ) ≤ ((L2430Cq i).toQ : ℝ) := by
  intro i
  have h : (L2430Lo i).toQ ≤ (L2430Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2430Hhi : ∀ i, ((L2430Cq i).toQ : ℝ) ≤ ((L2430Hi i).toQ : ℝ) := by
  intro i
  have h : (L2430Cq i).toQ ≤ (L2430Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2430Hwlo : ∀ i, ((L2430Cq i).toQ : ℝ) - ((L2430Lo i).toQ : ℝ) ≤ ((L2430Wq i).toQ : ℝ) := by
  intro i
  have h : (L2430Cq i).toQ - (L2430Lo i).toQ ≤ (L2430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2430Hwhi : ∀ i, ((L2430Hi i).toQ : ℝ) - ((L2430Cq i).toQ : ℝ) ≤ ((L2430Wq i).toQ : ℝ) := by
  intro i
  have h : (L2430Hi i).toQ - (L2430Cq i).toQ ≤ (L2430Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2430Ctx : NLCtx L2430Cert :=
  mkCtx L2430Cert L2430Hlo L2430Hhi L2430Hwlo L2430Hwhi

/-- **The packed terminal accepts `L2430`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2430Term : pCheckTerm L2430W L2430Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2430TermPos : ∀ x ∈ L2430Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2430Ctx) L2430W_le L2430W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2430Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2430Shape pshapes_len)
    L2430Shape hpos hfoldPS L2430Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2430Bank {x : Fin 6 → ℝ} (hx : x ∈ L2430Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2430TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2431 -/

def L2431Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2431Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2431Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2431Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2431Cert : NLICert6 := mkRad2Cert L2431Lo L2431Hi L2431Cq L2431Wq

def L2431W : Fin 6 → PInt := rad2W L2431Cert

theorem L2431W_le : ∀ i, (L2431Cert.wq i).toQ ≤ (L2431W i).toQ := rad2W_le _

theorem L2431W_nonneg : ∀ i, 0 ≤ (L2431Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2431Wq i).toQ := by fin_cases i <;> norm_num [L2431Wq, QR.toQ]
  exact h

theorem L2431Shape : L2431Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2431Hlo : ∀ i, ((L2431Lo i).toQ : ℝ) ≤ ((L2431Cq i).toQ : ℝ) := by
  intro i
  have h : (L2431Lo i).toQ ≤ (L2431Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2431Hhi : ∀ i, ((L2431Cq i).toQ : ℝ) ≤ ((L2431Hi i).toQ : ℝ) := by
  intro i
  have h : (L2431Cq i).toQ ≤ (L2431Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2431Hwlo : ∀ i, ((L2431Cq i).toQ : ℝ) - ((L2431Lo i).toQ : ℝ) ≤ ((L2431Wq i).toQ : ℝ) := by
  intro i
  have h : (L2431Cq i).toQ - (L2431Lo i).toQ ≤ (L2431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2431Hwhi : ∀ i, ((L2431Hi i).toQ : ℝ) - ((L2431Cq i).toQ : ℝ) ≤ ((L2431Wq i).toQ : ℝ) := by
  intro i
  have h : (L2431Hi i).toQ - (L2431Cq i).toQ ≤ (L2431Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2431Ctx : NLCtx L2431Cert :=
  mkCtx L2431Cert L2431Hlo L2431Hhi L2431Hwlo L2431Hwhi

/-- **The packed terminal accepts `L2431`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2431Term : pCheckTerm L2431W L2431Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2431TermPos : ∀ x ∈ L2431Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2431Ctx) L2431W_le L2431W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2431Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2431Shape pshapes_len)
    L2431Shape hpos hfoldPS L2431Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2431Bank {x : Fin 6 → ℝ} (hx : x ∈ L2431Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2431TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
