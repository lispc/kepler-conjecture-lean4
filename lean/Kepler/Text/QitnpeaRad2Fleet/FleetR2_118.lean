/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_118 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1888 -/

def L1888Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1888Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1888Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1888Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1888Cert : NLICert6 := mkRad2Cert L1888Lo L1888Hi L1888Cq L1888Wq

def L1888W : Fin 6 → PInt := rad2W L1888Cert

theorem L1888W_le : ∀ i, (L1888Cert.wq i).toQ ≤ (L1888W i).toQ := rad2W_le _

theorem L1888W_nonneg : ∀ i, 0 ≤ (L1888Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1888Wq i).toQ := by fin_cases i <;> norm_num [L1888Wq, QR.toQ]
  exact h

theorem L1888Shape : L1888Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1888Hlo : ∀ i, ((L1888Lo i).toQ : ℝ) ≤ ((L1888Cq i).toQ : ℝ) := by
  intro i
  have h : (L1888Lo i).toQ ≤ (L1888Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1888Hhi : ∀ i, ((L1888Cq i).toQ : ℝ) ≤ ((L1888Hi i).toQ : ℝ) := by
  intro i
  have h : (L1888Cq i).toQ ≤ (L1888Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1888Hwlo : ∀ i, ((L1888Cq i).toQ : ℝ) - ((L1888Lo i).toQ : ℝ) ≤ ((L1888Wq i).toQ : ℝ) := by
  intro i
  have h : (L1888Cq i).toQ - (L1888Lo i).toQ ≤ (L1888Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1888Hwhi : ∀ i, ((L1888Hi i).toQ : ℝ) - ((L1888Cq i).toQ : ℝ) ≤ ((L1888Wq i).toQ : ℝ) := by
  intro i
  have h : (L1888Hi i).toQ - (L1888Cq i).toQ ≤ (L1888Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1888Ctx : NLCtx L1888Cert :=
  mkCtx L1888Cert L1888Hlo L1888Hhi L1888Hwlo L1888Hwhi

/-- **The packed terminal accepts `L1888`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1888Term : pCheckTerm L1888W L1888Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1888TermPos : ∀ x ∈ L1888Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1888Ctx) L1888W_le L1888W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1888Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1888Shape pshapes_len)
    L1888Shape hpos hfoldPS L1888Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1888Bank {x : Fin 6 → ℝ} (hx : x ∈ L1888Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1888TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1889 -/

def L1889Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1889Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1889Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1889Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1889Cert : NLICert6 := mkRad2Cert L1889Lo L1889Hi L1889Cq L1889Wq

def L1889W : Fin 6 → PInt := rad2W L1889Cert

theorem L1889W_le : ∀ i, (L1889Cert.wq i).toQ ≤ (L1889W i).toQ := rad2W_le _

theorem L1889W_nonneg : ∀ i, 0 ≤ (L1889Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1889Wq i).toQ := by fin_cases i <;> norm_num [L1889Wq, QR.toQ]
  exact h

theorem L1889Shape : L1889Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1889Hlo : ∀ i, ((L1889Lo i).toQ : ℝ) ≤ ((L1889Cq i).toQ : ℝ) := by
  intro i
  have h : (L1889Lo i).toQ ≤ (L1889Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1889Hhi : ∀ i, ((L1889Cq i).toQ : ℝ) ≤ ((L1889Hi i).toQ : ℝ) := by
  intro i
  have h : (L1889Cq i).toQ ≤ (L1889Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1889Hwlo : ∀ i, ((L1889Cq i).toQ : ℝ) - ((L1889Lo i).toQ : ℝ) ≤ ((L1889Wq i).toQ : ℝ) := by
  intro i
  have h : (L1889Cq i).toQ - (L1889Lo i).toQ ≤ (L1889Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1889Hwhi : ∀ i, ((L1889Hi i).toQ : ℝ) - ((L1889Cq i).toQ : ℝ) ≤ ((L1889Wq i).toQ : ℝ) := by
  intro i
  have h : (L1889Hi i).toQ - (L1889Cq i).toQ ≤ (L1889Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1889Ctx : NLCtx L1889Cert :=
  mkCtx L1889Cert L1889Hlo L1889Hhi L1889Hwlo L1889Hwhi

/-- **The packed terminal accepts `L1889`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1889Term : pCheckTerm L1889W L1889Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1889TermPos : ∀ x ∈ L1889Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1889Ctx) L1889W_le L1889W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1889Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1889Shape pshapes_len)
    L1889Shape hpos hfoldPS L1889Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1889Bank {x : Fin 6 → ℝ} (hx : x ∈ L1889Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1889TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1890 -/

def L1890Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1890Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1890Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1890Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1890Cert : NLICert6 := mkRad2Cert L1890Lo L1890Hi L1890Cq L1890Wq

def L1890W : Fin 6 → PInt := rad2W L1890Cert

theorem L1890W_le : ∀ i, (L1890Cert.wq i).toQ ≤ (L1890W i).toQ := rad2W_le _

theorem L1890W_nonneg : ∀ i, 0 ≤ (L1890Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1890Wq i).toQ := by fin_cases i <;> norm_num [L1890Wq, QR.toQ]
  exact h

theorem L1890Shape : L1890Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1890Hlo : ∀ i, ((L1890Lo i).toQ : ℝ) ≤ ((L1890Cq i).toQ : ℝ) := by
  intro i
  have h : (L1890Lo i).toQ ≤ (L1890Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1890Hhi : ∀ i, ((L1890Cq i).toQ : ℝ) ≤ ((L1890Hi i).toQ : ℝ) := by
  intro i
  have h : (L1890Cq i).toQ ≤ (L1890Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1890Hwlo : ∀ i, ((L1890Cq i).toQ : ℝ) - ((L1890Lo i).toQ : ℝ) ≤ ((L1890Wq i).toQ : ℝ) := by
  intro i
  have h : (L1890Cq i).toQ - (L1890Lo i).toQ ≤ (L1890Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1890Hwhi : ∀ i, ((L1890Hi i).toQ : ℝ) - ((L1890Cq i).toQ : ℝ) ≤ ((L1890Wq i).toQ : ℝ) := by
  intro i
  have h : (L1890Hi i).toQ - (L1890Cq i).toQ ≤ (L1890Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1890Ctx : NLCtx L1890Cert :=
  mkCtx L1890Cert L1890Hlo L1890Hhi L1890Hwlo L1890Hwhi

/-- **The packed terminal accepts `L1890`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1890Term : pCheckTerm L1890W L1890Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1890TermPos : ∀ x ∈ L1890Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1890Ctx) L1890W_le L1890W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1890Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1890Shape pshapes_len)
    L1890Shape hpos hfoldPS L1890Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1890Bank {x : Fin 6 → ℝ} (hx : x ∈ L1890Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1890TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1891 -/

def L1891Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1891Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1891Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1891Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1891Cert : NLICert6 := mkRad2Cert L1891Lo L1891Hi L1891Cq L1891Wq

def L1891W : Fin 6 → PInt := rad2W L1891Cert

theorem L1891W_le : ∀ i, (L1891Cert.wq i).toQ ≤ (L1891W i).toQ := rad2W_le _

theorem L1891W_nonneg : ∀ i, 0 ≤ (L1891Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1891Wq i).toQ := by fin_cases i <;> norm_num [L1891Wq, QR.toQ]
  exact h

theorem L1891Shape : L1891Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1891Hlo : ∀ i, ((L1891Lo i).toQ : ℝ) ≤ ((L1891Cq i).toQ : ℝ) := by
  intro i
  have h : (L1891Lo i).toQ ≤ (L1891Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1891Hhi : ∀ i, ((L1891Cq i).toQ : ℝ) ≤ ((L1891Hi i).toQ : ℝ) := by
  intro i
  have h : (L1891Cq i).toQ ≤ (L1891Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1891Hwlo : ∀ i, ((L1891Cq i).toQ : ℝ) - ((L1891Lo i).toQ : ℝ) ≤ ((L1891Wq i).toQ : ℝ) := by
  intro i
  have h : (L1891Cq i).toQ - (L1891Lo i).toQ ≤ (L1891Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1891Hwhi : ∀ i, ((L1891Hi i).toQ : ℝ) - ((L1891Cq i).toQ : ℝ) ≤ ((L1891Wq i).toQ : ℝ) := by
  intro i
  have h : (L1891Hi i).toQ - (L1891Cq i).toQ ≤ (L1891Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1891Ctx : NLCtx L1891Cert :=
  mkCtx L1891Cert L1891Hlo L1891Hhi L1891Hwlo L1891Hwhi

/-- **The packed terminal accepts `L1891`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1891Term : pCheckTerm L1891W L1891Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1891TermPos : ∀ x ∈ L1891Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1891Ctx) L1891W_le L1891W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1891Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1891Shape pshapes_len)
    L1891Shape hpos hfoldPS L1891Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1891Bank {x : Fin 6 → ℝ} (hx : x ∈ L1891Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1891TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1892 -/

def L1892Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1892Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1892Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1892Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1892Cert : NLICert6 := mkRad2Cert L1892Lo L1892Hi L1892Cq L1892Wq

def L1892W : Fin 6 → PInt := rad2W L1892Cert

theorem L1892W_le : ∀ i, (L1892Cert.wq i).toQ ≤ (L1892W i).toQ := rad2W_le _

theorem L1892W_nonneg : ∀ i, 0 ≤ (L1892Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1892Wq i).toQ := by fin_cases i <;> norm_num [L1892Wq, QR.toQ]
  exact h

theorem L1892Shape : L1892Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1892Hlo : ∀ i, ((L1892Lo i).toQ : ℝ) ≤ ((L1892Cq i).toQ : ℝ) := by
  intro i
  have h : (L1892Lo i).toQ ≤ (L1892Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1892Hhi : ∀ i, ((L1892Cq i).toQ : ℝ) ≤ ((L1892Hi i).toQ : ℝ) := by
  intro i
  have h : (L1892Cq i).toQ ≤ (L1892Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1892Hwlo : ∀ i, ((L1892Cq i).toQ : ℝ) - ((L1892Lo i).toQ : ℝ) ≤ ((L1892Wq i).toQ : ℝ) := by
  intro i
  have h : (L1892Cq i).toQ - (L1892Lo i).toQ ≤ (L1892Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1892Hwhi : ∀ i, ((L1892Hi i).toQ : ℝ) - ((L1892Cq i).toQ : ℝ) ≤ ((L1892Wq i).toQ : ℝ) := by
  intro i
  have h : (L1892Hi i).toQ - (L1892Cq i).toQ ≤ (L1892Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1892Ctx : NLCtx L1892Cert :=
  mkCtx L1892Cert L1892Hlo L1892Hhi L1892Hwlo L1892Hwhi

/-- **The packed terminal accepts `L1892`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1892Term : pCheckTerm L1892W L1892Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1892TermPos : ∀ x ∈ L1892Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1892Ctx) L1892W_le L1892W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1892Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1892Shape pshapes_len)
    L1892Shape hpos hfoldPS L1892Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1892Bank {x : Fin 6 → ℝ} (hx : x ∈ L1892Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1892TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1893 -/

def L1893Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1893Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1893Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1893Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1893Cert : NLICert6 := mkRad2Cert L1893Lo L1893Hi L1893Cq L1893Wq

def L1893W : Fin 6 → PInt := rad2W L1893Cert

theorem L1893W_le : ∀ i, (L1893Cert.wq i).toQ ≤ (L1893W i).toQ := rad2W_le _

theorem L1893W_nonneg : ∀ i, 0 ≤ (L1893Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1893Wq i).toQ := by fin_cases i <;> norm_num [L1893Wq, QR.toQ]
  exact h

theorem L1893Shape : L1893Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1893Hlo : ∀ i, ((L1893Lo i).toQ : ℝ) ≤ ((L1893Cq i).toQ : ℝ) := by
  intro i
  have h : (L1893Lo i).toQ ≤ (L1893Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1893Hhi : ∀ i, ((L1893Cq i).toQ : ℝ) ≤ ((L1893Hi i).toQ : ℝ) := by
  intro i
  have h : (L1893Cq i).toQ ≤ (L1893Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1893Hwlo : ∀ i, ((L1893Cq i).toQ : ℝ) - ((L1893Lo i).toQ : ℝ) ≤ ((L1893Wq i).toQ : ℝ) := by
  intro i
  have h : (L1893Cq i).toQ - (L1893Lo i).toQ ≤ (L1893Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1893Hwhi : ∀ i, ((L1893Hi i).toQ : ℝ) - ((L1893Cq i).toQ : ℝ) ≤ ((L1893Wq i).toQ : ℝ) := by
  intro i
  have h : (L1893Hi i).toQ - (L1893Cq i).toQ ≤ (L1893Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1893Ctx : NLCtx L1893Cert :=
  mkCtx L1893Cert L1893Hlo L1893Hhi L1893Hwlo L1893Hwhi

/-- **The packed terminal accepts `L1893`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1893Term : pCheckTerm L1893W L1893Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1893TermPos : ∀ x ∈ L1893Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1893Ctx) L1893W_le L1893W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1893Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1893Shape pshapes_len)
    L1893Shape hpos hfoldPS L1893Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1893Bank {x : Fin 6 → ℝ} (hx : x ∈ L1893Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1893TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1894 -/

def L1894Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1894Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1894Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1894Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1894Cert : NLICert6 := mkRad2Cert L1894Lo L1894Hi L1894Cq L1894Wq

def L1894W : Fin 6 → PInt := rad2W L1894Cert

theorem L1894W_le : ∀ i, (L1894Cert.wq i).toQ ≤ (L1894W i).toQ := rad2W_le _

theorem L1894W_nonneg : ∀ i, 0 ≤ (L1894Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1894Wq i).toQ := by fin_cases i <;> norm_num [L1894Wq, QR.toQ]
  exact h

theorem L1894Shape : L1894Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1894Hlo : ∀ i, ((L1894Lo i).toQ : ℝ) ≤ ((L1894Cq i).toQ : ℝ) := by
  intro i
  have h : (L1894Lo i).toQ ≤ (L1894Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1894Hhi : ∀ i, ((L1894Cq i).toQ : ℝ) ≤ ((L1894Hi i).toQ : ℝ) := by
  intro i
  have h : (L1894Cq i).toQ ≤ (L1894Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1894Hwlo : ∀ i, ((L1894Cq i).toQ : ℝ) - ((L1894Lo i).toQ : ℝ) ≤ ((L1894Wq i).toQ : ℝ) := by
  intro i
  have h : (L1894Cq i).toQ - (L1894Lo i).toQ ≤ (L1894Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1894Hwhi : ∀ i, ((L1894Hi i).toQ : ℝ) - ((L1894Cq i).toQ : ℝ) ≤ ((L1894Wq i).toQ : ℝ) := by
  intro i
  have h : (L1894Hi i).toQ - (L1894Cq i).toQ ≤ (L1894Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1894Ctx : NLCtx L1894Cert :=
  mkCtx L1894Cert L1894Hlo L1894Hhi L1894Hwlo L1894Hwhi

/-- **The packed terminal accepts `L1894`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1894Term : pCheckTerm L1894W L1894Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1894TermPos : ∀ x ∈ L1894Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1894Ctx) L1894W_le L1894W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1894Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1894Shape pshapes_len)
    L1894Shape hpos hfoldPS L1894Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1894Bank {x : Fin 6 → ℝ} (hx : x ∈ L1894Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1894TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1895 -/

def L1895Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1895Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1895Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1895Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1895Cert : NLICert6 := mkRad2Cert L1895Lo L1895Hi L1895Cq L1895Wq

def L1895W : Fin 6 → PInt := rad2W L1895Cert

theorem L1895W_le : ∀ i, (L1895Cert.wq i).toQ ≤ (L1895W i).toQ := rad2W_le _

theorem L1895W_nonneg : ∀ i, 0 ≤ (L1895Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1895Wq i).toQ := by fin_cases i <;> norm_num [L1895Wq, QR.toQ]
  exact h

theorem L1895Shape : L1895Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1895Hlo : ∀ i, ((L1895Lo i).toQ : ℝ) ≤ ((L1895Cq i).toQ : ℝ) := by
  intro i
  have h : (L1895Lo i).toQ ≤ (L1895Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1895Hhi : ∀ i, ((L1895Cq i).toQ : ℝ) ≤ ((L1895Hi i).toQ : ℝ) := by
  intro i
  have h : (L1895Cq i).toQ ≤ (L1895Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1895Hwlo : ∀ i, ((L1895Cq i).toQ : ℝ) - ((L1895Lo i).toQ : ℝ) ≤ ((L1895Wq i).toQ : ℝ) := by
  intro i
  have h : (L1895Cq i).toQ - (L1895Lo i).toQ ≤ (L1895Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1895Hwhi : ∀ i, ((L1895Hi i).toQ : ℝ) - ((L1895Cq i).toQ : ℝ) ≤ ((L1895Wq i).toQ : ℝ) := by
  intro i
  have h : (L1895Hi i).toQ - (L1895Cq i).toQ ≤ (L1895Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1895Ctx : NLCtx L1895Cert :=
  mkCtx L1895Cert L1895Hlo L1895Hhi L1895Hwlo L1895Hwhi

/-- **The packed terminal accepts `L1895`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1895Term : pCheckTerm L1895W L1895Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1895TermPos : ∀ x ∈ L1895Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1895Ctx) L1895W_le L1895W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1895Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1895Shape pshapes_len)
    L1895Shape hpos hfoldPS L1895Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1895Bank {x : Fin 6 → ℝ} (hx : x ∈ L1895Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1895TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1896 -/

def L1896Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L1896Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1896Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1896Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1896Cert : NLICert6 := mkRad2Cert L1896Lo L1896Hi L1896Cq L1896Wq

def L1896W : Fin 6 → PInt := rad2W L1896Cert

theorem L1896W_le : ∀ i, (L1896Cert.wq i).toQ ≤ (L1896W i).toQ := rad2W_le _

theorem L1896W_nonneg : ∀ i, 0 ≤ (L1896Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1896Wq i).toQ := by fin_cases i <;> norm_num [L1896Wq, QR.toQ]
  exact h

theorem L1896Shape : L1896Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1896Hlo : ∀ i, ((L1896Lo i).toQ : ℝ) ≤ ((L1896Cq i).toQ : ℝ) := by
  intro i
  have h : (L1896Lo i).toQ ≤ (L1896Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1896Hhi : ∀ i, ((L1896Cq i).toQ : ℝ) ≤ ((L1896Hi i).toQ : ℝ) := by
  intro i
  have h : (L1896Cq i).toQ ≤ (L1896Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1896Hwlo : ∀ i, ((L1896Cq i).toQ : ℝ) - ((L1896Lo i).toQ : ℝ) ≤ ((L1896Wq i).toQ : ℝ) := by
  intro i
  have h : (L1896Cq i).toQ - (L1896Lo i).toQ ≤ (L1896Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1896Hwhi : ∀ i, ((L1896Hi i).toQ : ℝ) - ((L1896Cq i).toQ : ℝ) ≤ ((L1896Wq i).toQ : ℝ) := by
  intro i
  have h : (L1896Hi i).toQ - (L1896Cq i).toQ ≤ (L1896Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1896Ctx : NLCtx L1896Cert :=
  mkCtx L1896Cert L1896Hlo L1896Hhi L1896Hwlo L1896Hwhi

/-- **The packed terminal accepts `L1896`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1896Term : pCheckTerm L1896W L1896Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1896TermPos : ∀ x ∈ L1896Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1896Ctx) L1896W_le L1896W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1896Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1896Shape pshapes_len)
    L1896Shape hpos hfoldPS L1896Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1896Bank {x : Fin 6 → ℝ} (hx : x ∈ L1896Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1896TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1897 -/

def L1897Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1897Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1897Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1897Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1897Cert : NLICert6 := mkRad2Cert L1897Lo L1897Hi L1897Cq L1897Wq

def L1897W : Fin 6 → PInt := rad2W L1897Cert

theorem L1897W_le : ∀ i, (L1897Cert.wq i).toQ ≤ (L1897W i).toQ := rad2W_le _

theorem L1897W_nonneg : ∀ i, 0 ≤ (L1897Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1897Wq i).toQ := by fin_cases i <;> norm_num [L1897Wq, QR.toQ]
  exact h

theorem L1897Shape : L1897Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1897Hlo : ∀ i, ((L1897Lo i).toQ : ℝ) ≤ ((L1897Cq i).toQ : ℝ) := by
  intro i
  have h : (L1897Lo i).toQ ≤ (L1897Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1897Hhi : ∀ i, ((L1897Cq i).toQ : ℝ) ≤ ((L1897Hi i).toQ : ℝ) := by
  intro i
  have h : (L1897Cq i).toQ ≤ (L1897Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1897Hwlo : ∀ i, ((L1897Cq i).toQ : ℝ) - ((L1897Lo i).toQ : ℝ) ≤ ((L1897Wq i).toQ : ℝ) := by
  intro i
  have h : (L1897Cq i).toQ - (L1897Lo i).toQ ≤ (L1897Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1897Hwhi : ∀ i, ((L1897Hi i).toQ : ℝ) - ((L1897Cq i).toQ : ℝ) ≤ ((L1897Wq i).toQ : ℝ) := by
  intro i
  have h : (L1897Hi i).toQ - (L1897Cq i).toQ ≤ (L1897Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1897Ctx : NLCtx L1897Cert :=
  mkCtx L1897Cert L1897Hlo L1897Hhi L1897Hwlo L1897Hwhi

/-- **The packed terminal accepts `L1897`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1897Term : pCheckTerm L1897W L1897Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1897TermPos : ∀ x ∈ L1897Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1897Ctx) L1897W_le L1897W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1897Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1897Shape pshapes_len)
    L1897Shape hpos hfoldPS L1897Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1897Bank {x : Fin 6 → ℝ} (hx : x ∈ L1897Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1897TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1898 -/

def L1898Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1898Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1898Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1898Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1898Cert : NLICert6 := mkRad2Cert L1898Lo L1898Hi L1898Cq L1898Wq

def L1898W : Fin 6 → PInt := rad2W L1898Cert

theorem L1898W_le : ∀ i, (L1898Cert.wq i).toQ ≤ (L1898W i).toQ := rad2W_le _

theorem L1898W_nonneg : ∀ i, 0 ≤ (L1898Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1898Wq i).toQ := by fin_cases i <;> norm_num [L1898Wq, QR.toQ]
  exact h

theorem L1898Shape : L1898Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1898Hlo : ∀ i, ((L1898Lo i).toQ : ℝ) ≤ ((L1898Cq i).toQ : ℝ) := by
  intro i
  have h : (L1898Lo i).toQ ≤ (L1898Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1898Hhi : ∀ i, ((L1898Cq i).toQ : ℝ) ≤ ((L1898Hi i).toQ : ℝ) := by
  intro i
  have h : (L1898Cq i).toQ ≤ (L1898Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1898Hwlo : ∀ i, ((L1898Cq i).toQ : ℝ) - ((L1898Lo i).toQ : ℝ) ≤ ((L1898Wq i).toQ : ℝ) := by
  intro i
  have h : (L1898Cq i).toQ - (L1898Lo i).toQ ≤ (L1898Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1898Hwhi : ∀ i, ((L1898Hi i).toQ : ℝ) - ((L1898Cq i).toQ : ℝ) ≤ ((L1898Wq i).toQ : ℝ) := by
  intro i
  have h : (L1898Hi i).toQ - (L1898Cq i).toQ ≤ (L1898Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1898Ctx : NLCtx L1898Cert :=
  mkCtx L1898Cert L1898Hlo L1898Hhi L1898Hwlo L1898Hwhi

/-- **The packed terminal accepts `L1898`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1898Term : pCheckTerm L1898W L1898Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1898TermPos : ∀ x ∈ L1898Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1898Ctx) L1898W_le L1898W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1898Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1898Shape pshapes_len)
    L1898Shape hpos hfoldPS L1898Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1898Bank {x : Fin 6 → ℝ} (hx : x ∈ L1898Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1898TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1899 -/

def L1899Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1899Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1899Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1899Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1899Cert : NLICert6 := mkRad2Cert L1899Lo L1899Hi L1899Cq L1899Wq

def L1899W : Fin 6 → PInt := rad2W L1899Cert

theorem L1899W_le : ∀ i, (L1899Cert.wq i).toQ ≤ (L1899W i).toQ := rad2W_le _

theorem L1899W_nonneg : ∀ i, 0 ≤ (L1899Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1899Wq i).toQ := by fin_cases i <;> norm_num [L1899Wq, QR.toQ]
  exact h

theorem L1899Shape : L1899Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1899Hlo : ∀ i, ((L1899Lo i).toQ : ℝ) ≤ ((L1899Cq i).toQ : ℝ) := by
  intro i
  have h : (L1899Lo i).toQ ≤ (L1899Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1899Hhi : ∀ i, ((L1899Cq i).toQ : ℝ) ≤ ((L1899Hi i).toQ : ℝ) := by
  intro i
  have h : (L1899Cq i).toQ ≤ (L1899Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1899Hwlo : ∀ i, ((L1899Cq i).toQ : ℝ) - ((L1899Lo i).toQ : ℝ) ≤ ((L1899Wq i).toQ : ℝ) := by
  intro i
  have h : (L1899Cq i).toQ - (L1899Lo i).toQ ≤ (L1899Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1899Hwhi : ∀ i, ((L1899Hi i).toQ : ℝ) - ((L1899Cq i).toQ : ℝ) ≤ ((L1899Wq i).toQ : ℝ) := by
  intro i
  have h : (L1899Hi i).toQ - (L1899Cq i).toQ ≤ (L1899Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1899Ctx : NLCtx L1899Cert :=
  mkCtx L1899Cert L1899Hlo L1899Hhi L1899Hwlo L1899Hwhi

/-- **The packed terminal accepts `L1899`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1899Term : pCheckTerm L1899W L1899Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1899TermPos : ∀ x ∈ L1899Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1899Ctx) L1899W_le L1899W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1899Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1899Shape pshapes_len)
    L1899Shape hpos hfoldPS L1899Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1899Bank {x : Fin 6 → ℝ} (hx : x ∈ L1899Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1899TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1900 -/

def L1900Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1900Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1900Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1900Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1900Cert : NLICert6 := mkRad2Cert L1900Lo L1900Hi L1900Cq L1900Wq

def L1900W : Fin 6 → PInt := rad2W L1900Cert

theorem L1900W_le : ∀ i, (L1900Cert.wq i).toQ ≤ (L1900W i).toQ := rad2W_le _

theorem L1900W_nonneg : ∀ i, 0 ≤ (L1900Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1900Wq i).toQ := by fin_cases i <;> norm_num [L1900Wq, QR.toQ]
  exact h

theorem L1900Shape : L1900Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1900Hlo : ∀ i, ((L1900Lo i).toQ : ℝ) ≤ ((L1900Cq i).toQ : ℝ) := by
  intro i
  have h : (L1900Lo i).toQ ≤ (L1900Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1900Hhi : ∀ i, ((L1900Cq i).toQ : ℝ) ≤ ((L1900Hi i).toQ : ℝ) := by
  intro i
  have h : (L1900Cq i).toQ ≤ (L1900Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1900Hwlo : ∀ i, ((L1900Cq i).toQ : ℝ) - ((L1900Lo i).toQ : ℝ) ≤ ((L1900Wq i).toQ : ℝ) := by
  intro i
  have h : (L1900Cq i).toQ - (L1900Lo i).toQ ≤ (L1900Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1900Hwhi : ∀ i, ((L1900Hi i).toQ : ℝ) - ((L1900Cq i).toQ : ℝ) ≤ ((L1900Wq i).toQ : ℝ) := by
  intro i
  have h : (L1900Hi i).toQ - (L1900Cq i).toQ ≤ (L1900Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1900Ctx : NLCtx L1900Cert :=
  mkCtx L1900Cert L1900Hlo L1900Hhi L1900Hwlo L1900Hwhi

/-- **The packed terminal accepts `L1900`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1900Term : pCheckTerm L1900W L1900Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1900TermPos : ∀ x ∈ L1900Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1900Ctx) L1900W_le L1900W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1900Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1900Shape pshapes_len)
    L1900Shape hpos hfoldPS L1900Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1900Bank {x : Fin 6 → ℝ} (hx : x ∈ L1900Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1900TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1901 -/

def L1901Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1901Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1901Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1901Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1901Cert : NLICert6 := mkRad2Cert L1901Lo L1901Hi L1901Cq L1901Wq

def L1901W : Fin 6 → PInt := rad2W L1901Cert

theorem L1901W_le : ∀ i, (L1901Cert.wq i).toQ ≤ (L1901W i).toQ := rad2W_le _

theorem L1901W_nonneg : ∀ i, 0 ≤ (L1901Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1901Wq i).toQ := by fin_cases i <;> norm_num [L1901Wq, QR.toQ]
  exact h

theorem L1901Shape : L1901Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1901Hlo : ∀ i, ((L1901Lo i).toQ : ℝ) ≤ ((L1901Cq i).toQ : ℝ) := by
  intro i
  have h : (L1901Lo i).toQ ≤ (L1901Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1901Hhi : ∀ i, ((L1901Cq i).toQ : ℝ) ≤ ((L1901Hi i).toQ : ℝ) := by
  intro i
  have h : (L1901Cq i).toQ ≤ (L1901Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1901Hwlo : ∀ i, ((L1901Cq i).toQ : ℝ) - ((L1901Lo i).toQ : ℝ) ≤ ((L1901Wq i).toQ : ℝ) := by
  intro i
  have h : (L1901Cq i).toQ - (L1901Lo i).toQ ≤ (L1901Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1901Hwhi : ∀ i, ((L1901Hi i).toQ : ℝ) - ((L1901Cq i).toQ : ℝ) ≤ ((L1901Wq i).toQ : ℝ) := by
  intro i
  have h : (L1901Hi i).toQ - (L1901Cq i).toQ ≤ (L1901Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1901Ctx : NLCtx L1901Cert :=
  mkCtx L1901Cert L1901Hlo L1901Hhi L1901Hwlo L1901Hwhi

/-- **The packed terminal accepts `L1901`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1901Term : pCheckTerm L1901W L1901Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1901TermPos : ∀ x ∈ L1901Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1901Ctx) L1901W_le L1901W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1901Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1901Shape pshapes_len)
    L1901Shape hpos hfoldPS L1901Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1901Bank {x : Fin 6 → ℝ} (hx : x ∈ L1901Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1901TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1902 -/

def L1902Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L1902Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1902Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1902Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1902Cert : NLICert6 := mkRad2Cert L1902Lo L1902Hi L1902Cq L1902Wq

def L1902W : Fin 6 → PInt := rad2W L1902Cert

theorem L1902W_le : ∀ i, (L1902Cert.wq i).toQ ≤ (L1902W i).toQ := rad2W_le _

theorem L1902W_nonneg : ∀ i, 0 ≤ (L1902Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1902Wq i).toQ := by fin_cases i <;> norm_num [L1902Wq, QR.toQ]
  exact h

theorem L1902Shape : L1902Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1902Hlo : ∀ i, ((L1902Lo i).toQ : ℝ) ≤ ((L1902Cq i).toQ : ℝ) := by
  intro i
  have h : (L1902Lo i).toQ ≤ (L1902Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1902Hhi : ∀ i, ((L1902Cq i).toQ : ℝ) ≤ ((L1902Hi i).toQ : ℝ) := by
  intro i
  have h : (L1902Cq i).toQ ≤ (L1902Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1902Hwlo : ∀ i, ((L1902Cq i).toQ : ℝ) - ((L1902Lo i).toQ : ℝ) ≤ ((L1902Wq i).toQ : ℝ) := by
  intro i
  have h : (L1902Cq i).toQ - (L1902Lo i).toQ ≤ (L1902Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1902Hwhi : ∀ i, ((L1902Hi i).toQ : ℝ) - ((L1902Cq i).toQ : ℝ) ≤ ((L1902Wq i).toQ : ℝ) := by
  intro i
  have h : (L1902Hi i).toQ - (L1902Cq i).toQ ≤ (L1902Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1902Ctx : NLCtx L1902Cert :=
  mkCtx L1902Cert L1902Hlo L1902Hhi L1902Hwlo L1902Hwhi

/-- **The packed terminal accepts `L1902`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1902Term : pCheckTerm L1902W L1902Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1902TermPos : ∀ x ∈ L1902Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1902Ctx) L1902W_le L1902W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1902Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1902Shape pshapes_len)
    L1902Shape hpos hfoldPS L1902Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1902Bank {x : Fin 6 → ℝ} (hx : x ∈ L1902Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1902TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1903 -/

def L1903Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1903Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1903Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1903Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1903Cert : NLICert6 := mkRad2Cert L1903Lo L1903Hi L1903Cq L1903Wq

def L1903W : Fin 6 → PInt := rad2W L1903Cert

theorem L1903W_le : ∀ i, (L1903Cert.wq i).toQ ≤ (L1903W i).toQ := rad2W_le _

theorem L1903W_nonneg : ∀ i, 0 ≤ (L1903Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1903Wq i).toQ := by fin_cases i <;> norm_num [L1903Wq, QR.toQ]
  exact h

theorem L1903Shape : L1903Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1903Hlo : ∀ i, ((L1903Lo i).toQ : ℝ) ≤ ((L1903Cq i).toQ : ℝ) := by
  intro i
  have h : (L1903Lo i).toQ ≤ (L1903Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1903Hhi : ∀ i, ((L1903Cq i).toQ : ℝ) ≤ ((L1903Hi i).toQ : ℝ) := by
  intro i
  have h : (L1903Cq i).toQ ≤ (L1903Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1903Hwlo : ∀ i, ((L1903Cq i).toQ : ℝ) - ((L1903Lo i).toQ : ℝ) ≤ ((L1903Wq i).toQ : ℝ) := by
  intro i
  have h : (L1903Cq i).toQ - (L1903Lo i).toQ ≤ (L1903Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1903Hwhi : ∀ i, ((L1903Hi i).toQ : ℝ) - ((L1903Cq i).toQ : ℝ) ≤ ((L1903Wq i).toQ : ℝ) := by
  intro i
  have h : (L1903Hi i).toQ - (L1903Cq i).toQ ≤ (L1903Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1903Ctx : NLCtx L1903Cert :=
  mkCtx L1903Cert L1903Hlo L1903Hhi L1903Hwlo L1903Hwhi

/-- **The packed terminal accepts `L1903`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1903Term : pCheckTerm L1903W L1903Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1903TermPos : ∀ x ∈ L1903Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1903Ctx) L1903W_le L1903W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1903Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1903Shape pshapes_len)
    L1903Shape hpos hfoldPS L1903Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1903Bank {x : Fin 6 → ℝ} (hx : x ∈ L1903Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1903TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
