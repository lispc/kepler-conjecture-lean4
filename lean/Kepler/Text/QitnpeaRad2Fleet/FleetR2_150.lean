/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_150 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2400 -/

def L2400Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2400Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2400Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2400Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2400Cert : NLICert6 := mkRad2Cert L2400Lo L2400Hi L2400Cq L2400Wq

def L2400W : Fin 6 → PInt := rad2W L2400Cert

theorem L2400W_le : ∀ i, (L2400Cert.wq i).toQ ≤ (L2400W i).toQ := rad2W_le _

theorem L2400W_nonneg : ∀ i, 0 ≤ (L2400Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2400Wq i).toQ := by fin_cases i <;> norm_num [L2400Wq, QR.toQ]
  exact h

theorem L2400Shape : L2400Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2400Hlo : ∀ i, ((L2400Lo i).toQ : ℝ) ≤ ((L2400Cq i).toQ : ℝ) := by
  intro i
  have h : (L2400Lo i).toQ ≤ (L2400Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2400Hhi : ∀ i, ((L2400Cq i).toQ : ℝ) ≤ ((L2400Hi i).toQ : ℝ) := by
  intro i
  have h : (L2400Cq i).toQ ≤ (L2400Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2400Hwlo : ∀ i, ((L2400Cq i).toQ : ℝ) - ((L2400Lo i).toQ : ℝ) ≤ ((L2400Wq i).toQ : ℝ) := by
  intro i
  have h : (L2400Cq i).toQ - (L2400Lo i).toQ ≤ (L2400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2400Hwhi : ∀ i, ((L2400Hi i).toQ : ℝ) - ((L2400Cq i).toQ : ℝ) ≤ ((L2400Wq i).toQ : ℝ) := by
  intro i
  have h : (L2400Hi i).toQ - (L2400Cq i).toQ ≤ (L2400Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2400Ctx : NLCtx L2400Cert :=
  mkCtx L2400Cert L2400Hlo L2400Hhi L2400Hwlo L2400Hwhi

/-- **The packed terminal accepts `L2400`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2400Term : pCheckTerm L2400W L2400Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2400TermPos : ∀ x ∈ L2400Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2400Ctx) L2400W_le L2400W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2400Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2400Shape pshapes_len)
    L2400Shape hpos hfoldPS L2400Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2400Bank {x : Fin 6 → ℝ} (hx : x ∈ L2400Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2400TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2401 -/

def L2401Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2401Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2401Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2401Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2401Cert : NLICert6 := mkRad2Cert L2401Lo L2401Hi L2401Cq L2401Wq

def L2401W : Fin 6 → PInt := rad2W L2401Cert

theorem L2401W_le : ∀ i, (L2401Cert.wq i).toQ ≤ (L2401W i).toQ := rad2W_le _

theorem L2401W_nonneg : ∀ i, 0 ≤ (L2401Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2401Wq i).toQ := by fin_cases i <;> norm_num [L2401Wq, QR.toQ]
  exact h

theorem L2401Shape : L2401Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2401Hlo : ∀ i, ((L2401Lo i).toQ : ℝ) ≤ ((L2401Cq i).toQ : ℝ) := by
  intro i
  have h : (L2401Lo i).toQ ≤ (L2401Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2401Hhi : ∀ i, ((L2401Cq i).toQ : ℝ) ≤ ((L2401Hi i).toQ : ℝ) := by
  intro i
  have h : (L2401Cq i).toQ ≤ (L2401Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2401Hwlo : ∀ i, ((L2401Cq i).toQ : ℝ) - ((L2401Lo i).toQ : ℝ) ≤ ((L2401Wq i).toQ : ℝ) := by
  intro i
  have h : (L2401Cq i).toQ - (L2401Lo i).toQ ≤ (L2401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2401Hwhi : ∀ i, ((L2401Hi i).toQ : ℝ) - ((L2401Cq i).toQ : ℝ) ≤ ((L2401Wq i).toQ : ℝ) := by
  intro i
  have h : (L2401Hi i).toQ - (L2401Cq i).toQ ≤ (L2401Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2401Ctx : NLCtx L2401Cert :=
  mkCtx L2401Cert L2401Hlo L2401Hhi L2401Hwlo L2401Hwhi

/-- **The packed terminal accepts `L2401`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2401Term : pCheckTerm L2401W L2401Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2401TermPos : ∀ x ∈ L2401Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2401Ctx) L2401W_le L2401W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2401Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2401Shape pshapes_len)
    L2401Shape hpos hfoldPS L2401Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2401Bank {x : Fin 6 → ℝ} (hx : x ∈ L2401Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2401TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2402 -/

def L2402Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2402Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2402Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2402Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2402Cert : NLICert6 := mkRad2Cert L2402Lo L2402Hi L2402Cq L2402Wq

def L2402W : Fin 6 → PInt := rad2W L2402Cert

theorem L2402W_le : ∀ i, (L2402Cert.wq i).toQ ≤ (L2402W i).toQ := rad2W_le _

theorem L2402W_nonneg : ∀ i, 0 ≤ (L2402Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2402Wq i).toQ := by fin_cases i <;> norm_num [L2402Wq, QR.toQ]
  exact h

theorem L2402Shape : L2402Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2402Hlo : ∀ i, ((L2402Lo i).toQ : ℝ) ≤ ((L2402Cq i).toQ : ℝ) := by
  intro i
  have h : (L2402Lo i).toQ ≤ (L2402Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2402Hhi : ∀ i, ((L2402Cq i).toQ : ℝ) ≤ ((L2402Hi i).toQ : ℝ) := by
  intro i
  have h : (L2402Cq i).toQ ≤ (L2402Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2402Hwlo : ∀ i, ((L2402Cq i).toQ : ℝ) - ((L2402Lo i).toQ : ℝ) ≤ ((L2402Wq i).toQ : ℝ) := by
  intro i
  have h : (L2402Cq i).toQ - (L2402Lo i).toQ ≤ (L2402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2402Hwhi : ∀ i, ((L2402Hi i).toQ : ℝ) - ((L2402Cq i).toQ : ℝ) ≤ ((L2402Wq i).toQ : ℝ) := by
  intro i
  have h : (L2402Hi i).toQ - (L2402Cq i).toQ ≤ (L2402Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2402Ctx : NLCtx L2402Cert :=
  mkCtx L2402Cert L2402Hlo L2402Hhi L2402Hwlo L2402Hwhi

/-- **The packed terminal accepts `L2402`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2402Term : pCheckTerm L2402W L2402Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2402TermPos : ∀ x ∈ L2402Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2402Ctx) L2402W_le L2402W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2402Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2402Shape pshapes_len)
    L2402Shape hpos hfoldPS L2402Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2402Bank {x : Fin 6 → ℝ} (hx : x ∈ L2402Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2402TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2403 -/

def L2403Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2403Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2403Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2403Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2403Cert : NLICert6 := mkRad2Cert L2403Lo L2403Hi L2403Cq L2403Wq

def L2403W : Fin 6 → PInt := rad2W L2403Cert

theorem L2403W_le : ∀ i, (L2403Cert.wq i).toQ ≤ (L2403W i).toQ := rad2W_le _

theorem L2403W_nonneg : ∀ i, 0 ≤ (L2403Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2403Wq i).toQ := by fin_cases i <;> norm_num [L2403Wq, QR.toQ]
  exact h

theorem L2403Shape : L2403Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2403Hlo : ∀ i, ((L2403Lo i).toQ : ℝ) ≤ ((L2403Cq i).toQ : ℝ) := by
  intro i
  have h : (L2403Lo i).toQ ≤ (L2403Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2403Hhi : ∀ i, ((L2403Cq i).toQ : ℝ) ≤ ((L2403Hi i).toQ : ℝ) := by
  intro i
  have h : (L2403Cq i).toQ ≤ (L2403Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2403Hwlo : ∀ i, ((L2403Cq i).toQ : ℝ) - ((L2403Lo i).toQ : ℝ) ≤ ((L2403Wq i).toQ : ℝ) := by
  intro i
  have h : (L2403Cq i).toQ - (L2403Lo i).toQ ≤ (L2403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2403Hwhi : ∀ i, ((L2403Hi i).toQ : ℝ) - ((L2403Cq i).toQ : ℝ) ≤ ((L2403Wq i).toQ : ℝ) := by
  intro i
  have h : (L2403Hi i).toQ - (L2403Cq i).toQ ≤ (L2403Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2403Ctx : NLCtx L2403Cert :=
  mkCtx L2403Cert L2403Hlo L2403Hhi L2403Hwlo L2403Hwhi

/-- **The packed terminal accepts `L2403`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2403Term : pCheckTerm L2403W L2403Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2403TermPos : ∀ x ∈ L2403Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2403Ctx) L2403W_le L2403W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2403Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2403Shape pshapes_len)
    L2403Shape hpos hfoldPS L2403Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2403Bank {x : Fin 6 → ℝ} (hx : x ∈ L2403Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2403TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2404 -/

def L2404Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2404Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2404Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2404Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2404Cert : NLICert6 := mkRad2Cert L2404Lo L2404Hi L2404Cq L2404Wq

def L2404W : Fin 6 → PInt := rad2W L2404Cert

theorem L2404W_le : ∀ i, (L2404Cert.wq i).toQ ≤ (L2404W i).toQ := rad2W_le _

theorem L2404W_nonneg : ∀ i, 0 ≤ (L2404Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2404Wq i).toQ := by fin_cases i <;> norm_num [L2404Wq, QR.toQ]
  exact h

theorem L2404Shape : L2404Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2404Hlo : ∀ i, ((L2404Lo i).toQ : ℝ) ≤ ((L2404Cq i).toQ : ℝ) := by
  intro i
  have h : (L2404Lo i).toQ ≤ (L2404Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2404Hhi : ∀ i, ((L2404Cq i).toQ : ℝ) ≤ ((L2404Hi i).toQ : ℝ) := by
  intro i
  have h : (L2404Cq i).toQ ≤ (L2404Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2404Hwlo : ∀ i, ((L2404Cq i).toQ : ℝ) - ((L2404Lo i).toQ : ℝ) ≤ ((L2404Wq i).toQ : ℝ) := by
  intro i
  have h : (L2404Cq i).toQ - (L2404Lo i).toQ ≤ (L2404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2404Hwhi : ∀ i, ((L2404Hi i).toQ : ℝ) - ((L2404Cq i).toQ : ℝ) ≤ ((L2404Wq i).toQ : ℝ) := by
  intro i
  have h : (L2404Hi i).toQ - (L2404Cq i).toQ ≤ (L2404Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2404Ctx : NLCtx L2404Cert :=
  mkCtx L2404Cert L2404Hlo L2404Hhi L2404Hwlo L2404Hwhi

/-- **The packed terminal accepts `L2404`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2404Term : pCheckTerm L2404W L2404Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2404TermPos : ∀ x ∈ L2404Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2404Ctx) L2404W_le L2404W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2404Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2404Shape pshapes_len)
    L2404Shape hpos hfoldPS L2404Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2404Bank {x : Fin 6 → ℝ} (hx : x ∈ L2404Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2404TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2405 -/

def L2405Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2405Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2405Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2405Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2405Cert : NLICert6 := mkRad2Cert L2405Lo L2405Hi L2405Cq L2405Wq

def L2405W : Fin 6 → PInt := rad2W L2405Cert

theorem L2405W_le : ∀ i, (L2405Cert.wq i).toQ ≤ (L2405W i).toQ := rad2W_le _

theorem L2405W_nonneg : ∀ i, 0 ≤ (L2405Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2405Wq i).toQ := by fin_cases i <;> norm_num [L2405Wq, QR.toQ]
  exact h

theorem L2405Shape : L2405Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2405Hlo : ∀ i, ((L2405Lo i).toQ : ℝ) ≤ ((L2405Cq i).toQ : ℝ) := by
  intro i
  have h : (L2405Lo i).toQ ≤ (L2405Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2405Hhi : ∀ i, ((L2405Cq i).toQ : ℝ) ≤ ((L2405Hi i).toQ : ℝ) := by
  intro i
  have h : (L2405Cq i).toQ ≤ (L2405Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2405Hwlo : ∀ i, ((L2405Cq i).toQ : ℝ) - ((L2405Lo i).toQ : ℝ) ≤ ((L2405Wq i).toQ : ℝ) := by
  intro i
  have h : (L2405Cq i).toQ - (L2405Lo i).toQ ≤ (L2405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2405Hwhi : ∀ i, ((L2405Hi i).toQ : ℝ) - ((L2405Cq i).toQ : ℝ) ≤ ((L2405Wq i).toQ : ℝ) := by
  intro i
  have h : (L2405Hi i).toQ - (L2405Cq i).toQ ≤ (L2405Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2405Ctx : NLCtx L2405Cert :=
  mkCtx L2405Cert L2405Hlo L2405Hhi L2405Hwlo L2405Hwhi

/-- **The packed terminal accepts `L2405`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2405Term : pCheckTerm L2405W L2405Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2405TermPos : ∀ x ∈ L2405Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2405Ctx) L2405W_le L2405W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2405Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2405Shape pshapes_len)
    L2405Shape hpos hfoldPS L2405Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2405Bank {x : Fin 6 → ℝ} (hx : x ∈ L2405Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2405TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2406 -/

def L2406Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2406Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2406Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2406Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2406Cert : NLICert6 := mkRad2Cert L2406Lo L2406Hi L2406Cq L2406Wq

def L2406W : Fin 6 → PInt := rad2W L2406Cert

theorem L2406W_le : ∀ i, (L2406Cert.wq i).toQ ≤ (L2406W i).toQ := rad2W_le _

theorem L2406W_nonneg : ∀ i, 0 ≤ (L2406Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2406Wq i).toQ := by fin_cases i <;> norm_num [L2406Wq, QR.toQ]
  exact h

theorem L2406Shape : L2406Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2406Hlo : ∀ i, ((L2406Lo i).toQ : ℝ) ≤ ((L2406Cq i).toQ : ℝ) := by
  intro i
  have h : (L2406Lo i).toQ ≤ (L2406Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2406Hhi : ∀ i, ((L2406Cq i).toQ : ℝ) ≤ ((L2406Hi i).toQ : ℝ) := by
  intro i
  have h : (L2406Cq i).toQ ≤ (L2406Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2406Hwlo : ∀ i, ((L2406Cq i).toQ : ℝ) - ((L2406Lo i).toQ : ℝ) ≤ ((L2406Wq i).toQ : ℝ) := by
  intro i
  have h : (L2406Cq i).toQ - (L2406Lo i).toQ ≤ (L2406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2406Hwhi : ∀ i, ((L2406Hi i).toQ : ℝ) - ((L2406Cq i).toQ : ℝ) ≤ ((L2406Wq i).toQ : ℝ) := by
  intro i
  have h : (L2406Hi i).toQ - (L2406Cq i).toQ ≤ (L2406Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2406Ctx : NLCtx L2406Cert :=
  mkCtx L2406Cert L2406Hlo L2406Hhi L2406Hwlo L2406Hwhi

/-- **The packed terminal accepts `L2406`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2406Term : pCheckTerm L2406W L2406Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2406TermPos : ∀ x ∈ L2406Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2406Ctx) L2406W_le L2406W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2406Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2406Shape pshapes_len)
    L2406Shape hpos hfoldPS L2406Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2406Bank {x : Fin 6 → ℝ} (hx : x ∈ L2406Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2406TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2407 -/

def L2407Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2407Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2407Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2407Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2407Cert : NLICert6 := mkRad2Cert L2407Lo L2407Hi L2407Cq L2407Wq

def L2407W : Fin 6 → PInt := rad2W L2407Cert

theorem L2407W_le : ∀ i, (L2407Cert.wq i).toQ ≤ (L2407W i).toQ := rad2W_le _

theorem L2407W_nonneg : ∀ i, 0 ≤ (L2407Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2407Wq i).toQ := by fin_cases i <;> norm_num [L2407Wq, QR.toQ]
  exact h

theorem L2407Shape : L2407Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2407Hlo : ∀ i, ((L2407Lo i).toQ : ℝ) ≤ ((L2407Cq i).toQ : ℝ) := by
  intro i
  have h : (L2407Lo i).toQ ≤ (L2407Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2407Hhi : ∀ i, ((L2407Cq i).toQ : ℝ) ≤ ((L2407Hi i).toQ : ℝ) := by
  intro i
  have h : (L2407Cq i).toQ ≤ (L2407Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2407Hwlo : ∀ i, ((L2407Cq i).toQ : ℝ) - ((L2407Lo i).toQ : ℝ) ≤ ((L2407Wq i).toQ : ℝ) := by
  intro i
  have h : (L2407Cq i).toQ - (L2407Lo i).toQ ≤ (L2407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2407Hwhi : ∀ i, ((L2407Hi i).toQ : ℝ) - ((L2407Cq i).toQ : ℝ) ≤ ((L2407Wq i).toQ : ℝ) := by
  intro i
  have h : (L2407Hi i).toQ - (L2407Cq i).toQ ≤ (L2407Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2407Ctx : NLCtx L2407Cert :=
  mkCtx L2407Cert L2407Hlo L2407Hhi L2407Hwlo L2407Hwhi

/-- **The packed terminal accepts `L2407`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2407Term : pCheckTerm L2407W L2407Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2407TermPos : ∀ x ∈ L2407Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2407Ctx) L2407W_le L2407W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2407Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2407Shape pshapes_len)
    L2407Shape hpos hfoldPS L2407Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2407Bank {x : Fin 6 → ℝ} (hx : x ∈ L2407Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2407TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2408 -/

def L2408Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2408Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2408Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2408Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2408Cert : NLICert6 := mkRad2Cert L2408Lo L2408Hi L2408Cq L2408Wq

def L2408W : Fin 6 → PInt := rad2W L2408Cert

theorem L2408W_le : ∀ i, (L2408Cert.wq i).toQ ≤ (L2408W i).toQ := rad2W_le _

theorem L2408W_nonneg : ∀ i, 0 ≤ (L2408Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2408Wq i).toQ := by fin_cases i <;> norm_num [L2408Wq, QR.toQ]
  exact h

theorem L2408Shape : L2408Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2408Hlo : ∀ i, ((L2408Lo i).toQ : ℝ) ≤ ((L2408Cq i).toQ : ℝ) := by
  intro i
  have h : (L2408Lo i).toQ ≤ (L2408Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2408Hhi : ∀ i, ((L2408Cq i).toQ : ℝ) ≤ ((L2408Hi i).toQ : ℝ) := by
  intro i
  have h : (L2408Cq i).toQ ≤ (L2408Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2408Hwlo : ∀ i, ((L2408Cq i).toQ : ℝ) - ((L2408Lo i).toQ : ℝ) ≤ ((L2408Wq i).toQ : ℝ) := by
  intro i
  have h : (L2408Cq i).toQ - (L2408Lo i).toQ ≤ (L2408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2408Hwhi : ∀ i, ((L2408Hi i).toQ : ℝ) - ((L2408Cq i).toQ : ℝ) ≤ ((L2408Wq i).toQ : ℝ) := by
  intro i
  have h : (L2408Hi i).toQ - (L2408Cq i).toQ ≤ (L2408Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2408Ctx : NLCtx L2408Cert :=
  mkCtx L2408Cert L2408Hlo L2408Hhi L2408Hwlo L2408Hwhi

/-- **The packed terminal accepts `L2408`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2408Term : pCheckTerm L2408W L2408Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2408TermPos : ∀ x ∈ L2408Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2408Ctx) L2408W_le L2408W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2408Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2408Shape pshapes_len)
    L2408Shape hpos hfoldPS L2408Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2408Bank {x : Fin 6 → ℝ} (hx : x ∈ L2408Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2408TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2409 -/

def L2409Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2409Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2409Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2409Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2409Cert : NLICert6 := mkRad2Cert L2409Lo L2409Hi L2409Cq L2409Wq

def L2409W : Fin 6 → PInt := rad2W L2409Cert

theorem L2409W_le : ∀ i, (L2409Cert.wq i).toQ ≤ (L2409W i).toQ := rad2W_le _

theorem L2409W_nonneg : ∀ i, 0 ≤ (L2409Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2409Wq i).toQ := by fin_cases i <;> norm_num [L2409Wq, QR.toQ]
  exact h

theorem L2409Shape : L2409Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2409Hlo : ∀ i, ((L2409Lo i).toQ : ℝ) ≤ ((L2409Cq i).toQ : ℝ) := by
  intro i
  have h : (L2409Lo i).toQ ≤ (L2409Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2409Hhi : ∀ i, ((L2409Cq i).toQ : ℝ) ≤ ((L2409Hi i).toQ : ℝ) := by
  intro i
  have h : (L2409Cq i).toQ ≤ (L2409Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2409Hwlo : ∀ i, ((L2409Cq i).toQ : ℝ) - ((L2409Lo i).toQ : ℝ) ≤ ((L2409Wq i).toQ : ℝ) := by
  intro i
  have h : (L2409Cq i).toQ - (L2409Lo i).toQ ≤ (L2409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2409Hwhi : ∀ i, ((L2409Hi i).toQ : ℝ) - ((L2409Cq i).toQ : ℝ) ≤ ((L2409Wq i).toQ : ℝ) := by
  intro i
  have h : (L2409Hi i).toQ - (L2409Cq i).toQ ≤ (L2409Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2409Ctx : NLCtx L2409Cert :=
  mkCtx L2409Cert L2409Hlo L2409Hhi L2409Hwlo L2409Hwhi

/-- **The packed terminal accepts `L2409`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2409Term : pCheckTerm L2409W L2409Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2409TermPos : ∀ x ∈ L2409Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2409Ctx) L2409W_le L2409W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2409Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2409Shape pshapes_len)
    L2409Shape hpos hfoldPS L2409Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2409Bank {x : Fin 6 → ℝ} (hx : x ∈ L2409Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2409TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2410 -/

def L2410Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2410Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2410Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2410Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2410Cert : NLICert6 := mkRad2Cert L2410Lo L2410Hi L2410Cq L2410Wq

def L2410W : Fin 6 → PInt := rad2W L2410Cert

theorem L2410W_le : ∀ i, (L2410Cert.wq i).toQ ≤ (L2410W i).toQ := rad2W_le _

theorem L2410W_nonneg : ∀ i, 0 ≤ (L2410Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2410Wq i).toQ := by fin_cases i <;> norm_num [L2410Wq, QR.toQ]
  exact h

theorem L2410Shape : L2410Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2410Hlo : ∀ i, ((L2410Lo i).toQ : ℝ) ≤ ((L2410Cq i).toQ : ℝ) := by
  intro i
  have h : (L2410Lo i).toQ ≤ (L2410Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2410Hhi : ∀ i, ((L2410Cq i).toQ : ℝ) ≤ ((L2410Hi i).toQ : ℝ) := by
  intro i
  have h : (L2410Cq i).toQ ≤ (L2410Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2410Hwlo : ∀ i, ((L2410Cq i).toQ : ℝ) - ((L2410Lo i).toQ : ℝ) ≤ ((L2410Wq i).toQ : ℝ) := by
  intro i
  have h : (L2410Cq i).toQ - (L2410Lo i).toQ ≤ (L2410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2410Hwhi : ∀ i, ((L2410Hi i).toQ : ℝ) - ((L2410Cq i).toQ : ℝ) ≤ ((L2410Wq i).toQ : ℝ) := by
  intro i
  have h : (L2410Hi i).toQ - (L2410Cq i).toQ ≤ (L2410Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2410Ctx : NLCtx L2410Cert :=
  mkCtx L2410Cert L2410Hlo L2410Hhi L2410Hwlo L2410Hwhi

/-- **The packed terminal accepts `L2410`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2410Term : pCheckTerm L2410W L2410Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2410TermPos : ∀ x ∈ L2410Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2410Ctx) L2410W_le L2410W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2410Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2410Shape pshapes_len)
    L2410Shape hpos hfoldPS L2410Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2410Bank {x : Fin 6 → ℝ} (hx : x ∈ L2410Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2410TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2411 -/

def L2411Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2411Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2411Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2411Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2411Cert : NLICert6 := mkRad2Cert L2411Lo L2411Hi L2411Cq L2411Wq

def L2411W : Fin 6 → PInt := rad2W L2411Cert

theorem L2411W_le : ∀ i, (L2411Cert.wq i).toQ ≤ (L2411W i).toQ := rad2W_le _

theorem L2411W_nonneg : ∀ i, 0 ≤ (L2411Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2411Wq i).toQ := by fin_cases i <;> norm_num [L2411Wq, QR.toQ]
  exact h

theorem L2411Shape : L2411Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2411Hlo : ∀ i, ((L2411Lo i).toQ : ℝ) ≤ ((L2411Cq i).toQ : ℝ) := by
  intro i
  have h : (L2411Lo i).toQ ≤ (L2411Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2411Hhi : ∀ i, ((L2411Cq i).toQ : ℝ) ≤ ((L2411Hi i).toQ : ℝ) := by
  intro i
  have h : (L2411Cq i).toQ ≤ (L2411Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2411Hwlo : ∀ i, ((L2411Cq i).toQ : ℝ) - ((L2411Lo i).toQ : ℝ) ≤ ((L2411Wq i).toQ : ℝ) := by
  intro i
  have h : (L2411Cq i).toQ - (L2411Lo i).toQ ≤ (L2411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2411Hwhi : ∀ i, ((L2411Hi i).toQ : ℝ) - ((L2411Cq i).toQ : ℝ) ≤ ((L2411Wq i).toQ : ℝ) := by
  intro i
  have h : (L2411Hi i).toQ - (L2411Cq i).toQ ≤ (L2411Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2411Ctx : NLCtx L2411Cert :=
  mkCtx L2411Cert L2411Hlo L2411Hhi L2411Hwlo L2411Hwhi

/-- **The packed terminal accepts `L2411`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2411Term : pCheckTerm L2411W L2411Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2411TermPos : ∀ x ∈ L2411Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2411Ctx) L2411W_le L2411W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2411Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2411Shape pshapes_len)
    L2411Shape hpos hfoldPS L2411Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2411Bank {x : Fin 6 → ℝ} (hx : x ∈ L2411Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2411TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2412 -/

def L2412Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2412Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2412Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2412Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2412Cert : NLICert6 := mkRad2Cert L2412Lo L2412Hi L2412Cq L2412Wq

def L2412W : Fin 6 → PInt := rad2W L2412Cert

theorem L2412W_le : ∀ i, (L2412Cert.wq i).toQ ≤ (L2412W i).toQ := rad2W_le _

theorem L2412W_nonneg : ∀ i, 0 ≤ (L2412Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2412Wq i).toQ := by fin_cases i <;> norm_num [L2412Wq, QR.toQ]
  exact h

theorem L2412Shape : L2412Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2412Hlo : ∀ i, ((L2412Lo i).toQ : ℝ) ≤ ((L2412Cq i).toQ : ℝ) := by
  intro i
  have h : (L2412Lo i).toQ ≤ (L2412Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2412Hhi : ∀ i, ((L2412Cq i).toQ : ℝ) ≤ ((L2412Hi i).toQ : ℝ) := by
  intro i
  have h : (L2412Cq i).toQ ≤ (L2412Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2412Hwlo : ∀ i, ((L2412Cq i).toQ : ℝ) - ((L2412Lo i).toQ : ℝ) ≤ ((L2412Wq i).toQ : ℝ) := by
  intro i
  have h : (L2412Cq i).toQ - (L2412Lo i).toQ ≤ (L2412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2412Hwhi : ∀ i, ((L2412Hi i).toQ : ℝ) - ((L2412Cq i).toQ : ℝ) ≤ ((L2412Wq i).toQ : ℝ) := by
  intro i
  have h : (L2412Hi i).toQ - (L2412Cq i).toQ ≤ (L2412Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2412Ctx : NLCtx L2412Cert :=
  mkCtx L2412Cert L2412Hlo L2412Hhi L2412Hwlo L2412Hwhi

/-- **The packed terminal accepts `L2412`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2412Term : pCheckTerm L2412W L2412Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2412TermPos : ∀ x ∈ L2412Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2412Ctx) L2412W_le L2412W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2412Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2412Shape pshapes_len)
    L2412Shape hpos hfoldPS L2412Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2412Bank {x : Fin 6 → ℝ} (hx : x ∈ L2412Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2412TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2413 -/

def L2413Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2413Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2413Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2413Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2413Cert : NLICert6 := mkRad2Cert L2413Lo L2413Hi L2413Cq L2413Wq

def L2413W : Fin 6 → PInt := rad2W L2413Cert

theorem L2413W_le : ∀ i, (L2413Cert.wq i).toQ ≤ (L2413W i).toQ := rad2W_le _

theorem L2413W_nonneg : ∀ i, 0 ≤ (L2413Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2413Wq i).toQ := by fin_cases i <;> norm_num [L2413Wq, QR.toQ]
  exact h

theorem L2413Shape : L2413Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2413Hlo : ∀ i, ((L2413Lo i).toQ : ℝ) ≤ ((L2413Cq i).toQ : ℝ) := by
  intro i
  have h : (L2413Lo i).toQ ≤ (L2413Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2413Hhi : ∀ i, ((L2413Cq i).toQ : ℝ) ≤ ((L2413Hi i).toQ : ℝ) := by
  intro i
  have h : (L2413Cq i).toQ ≤ (L2413Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2413Hwlo : ∀ i, ((L2413Cq i).toQ : ℝ) - ((L2413Lo i).toQ : ℝ) ≤ ((L2413Wq i).toQ : ℝ) := by
  intro i
  have h : (L2413Cq i).toQ - (L2413Lo i).toQ ≤ (L2413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2413Hwhi : ∀ i, ((L2413Hi i).toQ : ℝ) - ((L2413Cq i).toQ : ℝ) ≤ ((L2413Wq i).toQ : ℝ) := by
  intro i
  have h : (L2413Hi i).toQ - (L2413Cq i).toQ ≤ (L2413Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2413Ctx : NLCtx L2413Cert :=
  mkCtx L2413Cert L2413Hlo L2413Hhi L2413Hwlo L2413Hwhi

/-- **The packed terminal accepts `L2413`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2413Term : pCheckTerm L2413W L2413Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2413TermPos : ∀ x ∈ L2413Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2413Ctx) L2413W_le L2413W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2413Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2413Shape pshapes_len)
    L2413Shape hpos hfoldPS L2413Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2413Bank {x : Fin 6 → ℝ} (hx : x ∈ L2413Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2413TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2414 -/

def L2414Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2414Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2414Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2414Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2414Cert : NLICert6 := mkRad2Cert L2414Lo L2414Hi L2414Cq L2414Wq

def L2414W : Fin 6 → PInt := rad2W L2414Cert

theorem L2414W_le : ∀ i, (L2414Cert.wq i).toQ ≤ (L2414W i).toQ := rad2W_le _

theorem L2414W_nonneg : ∀ i, 0 ≤ (L2414Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2414Wq i).toQ := by fin_cases i <;> norm_num [L2414Wq, QR.toQ]
  exact h

theorem L2414Shape : L2414Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2414Hlo : ∀ i, ((L2414Lo i).toQ : ℝ) ≤ ((L2414Cq i).toQ : ℝ) := by
  intro i
  have h : (L2414Lo i).toQ ≤ (L2414Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2414Hhi : ∀ i, ((L2414Cq i).toQ : ℝ) ≤ ((L2414Hi i).toQ : ℝ) := by
  intro i
  have h : (L2414Cq i).toQ ≤ (L2414Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2414Hwlo : ∀ i, ((L2414Cq i).toQ : ℝ) - ((L2414Lo i).toQ : ℝ) ≤ ((L2414Wq i).toQ : ℝ) := by
  intro i
  have h : (L2414Cq i).toQ - (L2414Lo i).toQ ≤ (L2414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2414Hwhi : ∀ i, ((L2414Hi i).toQ : ℝ) - ((L2414Cq i).toQ : ℝ) ≤ ((L2414Wq i).toQ : ℝ) := by
  intro i
  have h : (L2414Hi i).toQ - (L2414Cq i).toQ ≤ (L2414Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2414Ctx : NLCtx L2414Cert :=
  mkCtx L2414Cert L2414Hlo L2414Hhi L2414Hwlo L2414Hwhi

/-- **The packed terminal accepts `L2414`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2414Term : pCheckTerm L2414W L2414Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2414TermPos : ∀ x ∈ L2414Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2414Ctx) L2414W_le L2414W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2414Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2414Shape pshapes_len)
    L2414Shape hpos hfoldPS L2414Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2414Bank {x : Fin 6 → ℝ} (hx : x ∈ L2414Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2414TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2415 -/

def L2415Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2415Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2415Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2415Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2415Cert : NLICert6 := mkRad2Cert L2415Lo L2415Hi L2415Cq L2415Wq

def L2415W : Fin 6 → PInt := rad2W L2415Cert

theorem L2415W_le : ∀ i, (L2415Cert.wq i).toQ ≤ (L2415W i).toQ := rad2W_le _

theorem L2415W_nonneg : ∀ i, 0 ≤ (L2415Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2415Wq i).toQ := by fin_cases i <;> norm_num [L2415Wq, QR.toQ]
  exact h

theorem L2415Shape : L2415Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2415Hlo : ∀ i, ((L2415Lo i).toQ : ℝ) ≤ ((L2415Cq i).toQ : ℝ) := by
  intro i
  have h : (L2415Lo i).toQ ≤ (L2415Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2415Hhi : ∀ i, ((L2415Cq i).toQ : ℝ) ≤ ((L2415Hi i).toQ : ℝ) := by
  intro i
  have h : (L2415Cq i).toQ ≤ (L2415Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2415Hwlo : ∀ i, ((L2415Cq i).toQ : ℝ) - ((L2415Lo i).toQ : ℝ) ≤ ((L2415Wq i).toQ : ℝ) := by
  intro i
  have h : (L2415Cq i).toQ - (L2415Lo i).toQ ≤ (L2415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2415Hwhi : ∀ i, ((L2415Hi i).toQ : ℝ) - ((L2415Cq i).toQ : ℝ) ≤ ((L2415Wq i).toQ : ℝ) := by
  intro i
  have h : (L2415Hi i).toQ - (L2415Cq i).toQ ≤ (L2415Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2415Ctx : NLCtx L2415Cert :=
  mkCtx L2415Cert L2415Hlo L2415Hhi L2415Hwlo L2415Hwhi

/-- **The packed terminal accepts `L2415`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2415Term : pCheckTerm L2415W L2415Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2415TermPos : ∀ x ∈ L2415Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2415Ctx) L2415W_le L2415W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2415Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2415Shape pshapes_len)
    L2415Shape hpos hfoldPS L2415Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2415Bank {x : Fin 6 → ℝ} (hx : x ∈ L2415Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2415TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
