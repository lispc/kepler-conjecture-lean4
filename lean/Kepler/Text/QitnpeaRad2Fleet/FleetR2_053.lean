/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_053 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0848 -/

def L0848Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0848Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0848Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0848Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0848Cert : NLICert6 := mkRad2Cert L0848Lo L0848Hi L0848Cq L0848Wq

def L0848W : Fin 6 → PInt := rad2W L0848Cert

theorem L0848W_le : ∀ i, (L0848Cert.wq i).toQ ≤ (L0848W i).toQ := rad2W_le _

theorem L0848W_nonneg : ∀ i, 0 ≤ (L0848Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0848Wq i).toQ := by fin_cases i <;> norm_num [L0848Wq, QR.toQ]
  exact h

theorem L0848Shape : L0848Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0848Hlo : ∀ i, ((L0848Lo i).toQ : ℝ) ≤ ((L0848Cq i).toQ : ℝ) := by
  intro i
  have h : (L0848Lo i).toQ ≤ (L0848Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0848Hhi : ∀ i, ((L0848Cq i).toQ : ℝ) ≤ ((L0848Hi i).toQ : ℝ) := by
  intro i
  have h : (L0848Cq i).toQ ≤ (L0848Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0848Hwlo : ∀ i, ((L0848Cq i).toQ : ℝ) - ((L0848Lo i).toQ : ℝ) ≤ ((L0848Wq i).toQ : ℝ) := by
  intro i
  have h : (L0848Cq i).toQ - (L0848Lo i).toQ ≤ (L0848Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0848Hwhi : ∀ i, ((L0848Hi i).toQ : ℝ) - ((L0848Cq i).toQ : ℝ) ≤ ((L0848Wq i).toQ : ℝ) := by
  intro i
  have h : (L0848Hi i).toQ - (L0848Cq i).toQ ≤ (L0848Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0848Ctx : NLCtx L0848Cert :=
  mkCtx L0848Cert L0848Hlo L0848Hhi L0848Hwlo L0848Hwhi

/-- **The packed terminal accepts `L0848`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0848Term : pCheckTerm L0848W L0848Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0848TermPos : ∀ x ∈ L0848Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0848Ctx) L0848W_le L0848W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0848Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0848Shape pshapes_len)
    L0848Shape hpos hfoldPS L0848Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0848Bank {x : Fin 6 → ℝ} (hx : x ∈ L0848Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0848TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0849 -/

def L0849Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0849Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0849Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0849Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0849Cert : NLICert6 := mkRad2Cert L0849Lo L0849Hi L0849Cq L0849Wq

def L0849W : Fin 6 → PInt := rad2W L0849Cert

theorem L0849W_le : ∀ i, (L0849Cert.wq i).toQ ≤ (L0849W i).toQ := rad2W_le _

theorem L0849W_nonneg : ∀ i, 0 ≤ (L0849Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0849Wq i).toQ := by fin_cases i <;> norm_num [L0849Wq, QR.toQ]
  exact h

theorem L0849Shape : L0849Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0849Hlo : ∀ i, ((L0849Lo i).toQ : ℝ) ≤ ((L0849Cq i).toQ : ℝ) := by
  intro i
  have h : (L0849Lo i).toQ ≤ (L0849Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0849Hhi : ∀ i, ((L0849Cq i).toQ : ℝ) ≤ ((L0849Hi i).toQ : ℝ) := by
  intro i
  have h : (L0849Cq i).toQ ≤ (L0849Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0849Hwlo : ∀ i, ((L0849Cq i).toQ : ℝ) - ((L0849Lo i).toQ : ℝ) ≤ ((L0849Wq i).toQ : ℝ) := by
  intro i
  have h : (L0849Cq i).toQ - (L0849Lo i).toQ ≤ (L0849Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0849Hwhi : ∀ i, ((L0849Hi i).toQ : ℝ) - ((L0849Cq i).toQ : ℝ) ≤ ((L0849Wq i).toQ : ℝ) := by
  intro i
  have h : (L0849Hi i).toQ - (L0849Cq i).toQ ≤ (L0849Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0849Ctx : NLCtx L0849Cert :=
  mkCtx L0849Cert L0849Hlo L0849Hhi L0849Hwlo L0849Hwhi

/-- **The packed terminal accepts `L0849`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0849Term : pCheckTerm L0849W L0849Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0849TermPos : ∀ x ∈ L0849Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0849Ctx) L0849W_le L0849W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0849Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0849Shape pshapes_len)
    L0849Shape hpos hfoldPS L0849Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0849Bank {x : Fin 6 → ℝ} (hx : x ∈ L0849Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0849TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0850 -/

def L0850Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0850Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0850Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0850Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0850Cert : NLICert6 := mkRad2Cert L0850Lo L0850Hi L0850Cq L0850Wq

def L0850W : Fin 6 → PInt := rad2W L0850Cert

theorem L0850W_le : ∀ i, (L0850Cert.wq i).toQ ≤ (L0850W i).toQ := rad2W_le _

theorem L0850W_nonneg : ∀ i, 0 ≤ (L0850Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0850Wq i).toQ := by fin_cases i <;> norm_num [L0850Wq, QR.toQ]
  exact h

theorem L0850Shape : L0850Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0850Hlo : ∀ i, ((L0850Lo i).toQ : ℝ) ≤ ((L0850Cq i).toQ : ℝ) := by
  intro i
  have h : (L0850Lo i).toQ ≤ (L0850Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0850Hhi : ∀ i, ((L0850Cq i).toQ : ℝ) ≤ ((L0850Hi i).toQ : ℝ) := by
  intro i
  have h : (L0850Cq i).toQ ≤ (L0850Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0850Hwlo : ∀ i, ((L0850Cq i).toQ : ℝ) - ((L0850Lo i).toQ : ℝ) ≤ ((L0850Wq i).toQ : ℝ) := by
  intro i
  have h : (L0850Cq i).toQ - (L0850Lo i).toQ ≤ (L0850Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0850Hwhi : ∀ i, ((L0850Hi i).toQ : ℝ) - ((L0850Cq i).toQ : ℝ) ≤ ((L0850Wq i).toQ : ℝ) := by
  intro i
  have h : (L0850Hi i).toQ - (L0850Cq i).toQ ≤ (L0850Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0850Ctx : NLCtx L0850Cert :=
  mkCtx L0850Cert L0850Hlo L0850Hhi L0850Hwlo L0850Hwhi

/-- **The packed terminal accepts `L0850`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0850Term : pCheckTerm L0850W L0850Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0850TermPos : ∀ x ∈ L0850Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0850Ctx) L0850W_le L0850W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0850Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0850Shape pshapes_len)
    L0850Shape hpos hfoldPS L0850Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0850Bank {x : Fin 6 → ℝ} (hx : x ∈ L0850Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0850TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0851 -/

def L0851Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0851Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0851Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0851Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0851Cert : NLICert6 := mkRad2Cert L0851Lo L0851Hi L0851Cq L0851Wq

def L0851W : Fin 6 → PInt := rad2W L0851Cert

theorem L0851W_le : ∀ i, (L0851Cert.wq i).toQ ≤ (L0851W i).toQ := rad2W_le _

theorem L0851W_nonneg : ∀ i, 0 ≤ (L0851Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0851Wq i).toQ := by fin_cases i <;> norm_num [L0851Wq, QR.toQ]
  exact h

theorem L0851Shape : L0851Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0851Hlo : ∀ i, ((L0851Lo i).toQ : ℝ) ≤ ((L0851Cq i).toQ : ℝ) := by
  intro i
  have h : (L0851Lo i).toQ ≤ (L0851Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0851Hhi : ∀ i, ((L0851Cq i).toQ : ℝ) ≤ ((L0851Hi i).toQ : ℝ) := by
  intro i
  have h : (L0851Cq i).toQ ≤ (L0851Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0851Hwlo : ∀ i, ((L0851Cq i).toQ : ℝ) - ((L0851Lo i).toQ : ℝ) ≤ ((L0851Wq i).toQ : ℝ) := by
  intro i
  have h : (L0851Cq i).toQ - (L0851Lo i).toQ ≤ (L0851Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0851Hwhi : ∀ i, ((L0851Hi i).toQ : ℝ) - ((L0851Cq i).toQ : ℝ) ≤ ((L0851Wq i).toQ : ℝ) := by
  intro i
  have h : (L0851Hi i).toQ - (L0851Cq i).toQ ≤ (L0851Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0851Ctx : NLCtx L0851Cert :=
  mkCtx L0851Cert L0851Hlo L0851Hhi L0851Hwlo L0851Hwhi

/-- **The packed terminal accepts `L0851`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0851Term : pCheckTerm L0851W L0851Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0851TermPos : ∀ x ∈ L0851Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0851Ctx) L0851W_le L0851W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0851Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0851Shape pshapes_len)
    L0851Shape hpos hfoldPS L0851Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0851Bank {x : Fin 6 → ℝ} (hx : x ∈ L0851Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0851TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0852 -/

def L0852Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0852Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0852Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0852Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0852Cert : NLICert6 := mkRad2Cert L0852Lo L0852Hi L0852Cq L0852Wq

def L0852W : Fin 6 → PInt := rad2W L0852Cert

theorem L0852W_le : ∀ i, (L0852Cert.wq i).toQ ≤ (L0852W i).toQ := rad2W_le _

theorem L0852W_nonneg : ∀ i, 0 ≤ (L0852Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0852Wq i).toQ := by fin_cases i <;> norm_num [L0852Wq, QR.toQ]
  exact h

theorem L0852Shape : L0852Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0852Hlo : ∀ i, ((L0852Lo i).toQ : ℝ) ≤ ((L0852Cq i).toQ : ℝ) := by
  intro i
  have h : (L0852Lo i).toQ ≤ (L0852Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0852Hhi : ∀ i, ((L0852Cq i).toQ : ℝ) ≤ ((L0852Hi i).toQ : ℝ) := by
  intro i
  have h : (L0852Cq i).toQ ≤ (L0852Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0852Hwlo : ∀ i, ((L0852Cq i).toQ : ℝ) - ((L0852Lo i).toQ : ℝ) ≤ ((L0852Wq i).toQ : ℝ) := by
  intro i
  have h : (L0852Cq i).toQ - (L0852Lo i).toQ ≤ (L0852Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0852Hwhi : ∀ i, ((L0852Hi i).toQ : ℝ) - ((L0852Cq i).toQ : ℝ) ≤ ((L0852Wq i).toQ : ℝ) := by
  intro i
  have h : (L0852Hi i).toQ - (L0852Cq i).toQ ≤ (L0852Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0852Ctx : NLCtx L0852Cert :=
  mkCtx L0852Cert L0852Hlo L0852Hhi L0852Hwlo L0852Hwhi

/-- **The packed terminal accepts `L0852`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0852Term : pCheckTerm L0852W L0852Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0852TermPos : ∀ x ∈ L0852Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0852Ctx) L0852W_le L0852W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0852Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0852Shape pshapes_len)
    L0852Shape hpos hfoldPS L0852Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0852Bank {x : Fin 6 → ℝ} (hx : x ∈ L0852Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0852TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0853 -/

def L0853Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0853Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0853Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0853Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0853Cert : NLICert6 := mkRad2Cert L0853Lo L0853Hi L0853Cq L0853Wq

def L0853W : Fin 6 → PInt := rad2W L0853Cert

theorem L0853W_le : ∀ i, (L0853Cert.wq i).toQ ≤ (L0853W i).toQ := rad2W_le _

theorem L0853W_nonneg : ∀ i, 0 ≤ (L0853Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0853Wq i).toQ := by fin_cases i <;> norm_num [L0853Wq, QR.toQ]
  exact h

theorem L0853Shape : L0853Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0853Hlo : ∀ i, ((L0853Lo i).toQ : ℝ) ≤ ((L0853Cq i).toQ : ℝ) := by
  intro i
  have h : (L0853Lo i).toQ ≤ (L0853Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0853Hhi : ∀ i, ((L0853Cq i).toQ : ℝ) ≤ ((L0853Hi i).toQ : ℝ) := by
  intro i
  have h : (L0853Cq i).toQ ≤ (L0853Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0853Hwlo : ∀ i, ((L0853Cq i).toQ : ℝ) - ((L0853Lo i).toQ : ℝ) ≤ ((L0853Wq i).toQ : ℝ) := by
  intro i
  have h : (L0853Cq i).toQ - (L0853Lo i).toQ ≤ (L0853Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0853Hwhi : ∀ i, ((L0853Hi i).toQ : ℝ) - ((L0853Cq i).toQ : ℝ) ≤ ((L0853Wq i).toQ : ℝ) := by
  intro i
  have h : (L0853Hi i).toQ - (L0853Cq i).toQ ≤ (L0853Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0853Ctx : NLCtx L0853Cert :=
  mkCtx L0853Cert L0853Hlo L0853Hhi L0853Hwlo L0853Hwhi

/-- **The packed terminal accepts `L0853`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0853Term : pCheckTerm L0853W L0853Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0853TermPos : ∀ x ∈ L0853Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0853Ctx) L0853W_le L0853W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0853Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0853Shape pshapes_len)
    L0853Shape hpos hfoldPS L0853Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0853Bank {x : Fin 6 → ℝ} (hx : x ∈ L0853Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0853TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0854 -/

def L0854Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0854Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0854Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0854Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0854Cert : NLICert6 := mkRad2Cert L0854Lo L0854Hi L0854Cq L0854Wq

def L0854W : Fin 6 → PInt := rad2W L0854Cert

theorem L0854W_le : ∀ i, (L0854Cert.wq i).toQ ≤ (L0854W i).toQ := rad2W_le _

theorem L0854W_nonneg : ∀ i, 0 ≤ (L0854Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0854Wq i).toQ := by fin_cases i <;> norm_num [L0854Wq, QR.toQ]
  exact h

theorem L0854Shape : L0854Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0854Hlo : ∀ i, ((L0854Lo i).toQ : ℝ) ≤ ((L0854Cq i).toQ : ℝ) := by
  intro i
  have h : (L0854Lo i).toQ ≤ (L0854Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0854Hhi : ∀ i, ((L0854Cq i).toQ : ℝ) ≤ ((L0854Hi i).toQ : ℝ) := by
  intro i
  have h : (L0854Cq i).toQ ≤ (L0854Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0854Hwlo : ∀ i, ((L0854Cq i).toQ : ℝ) - ((L0854Lo i).toQ : ℝ) ≤ ((L0854Wq i).toQ : ℝ) := by
  intro i
  have h : (L0854Cq i).toQ - (L0854Lo i).toQ ≤ (L0854Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0854Hwhi : ∀ i, ((L0854Hi i).toQ : ℝ) - ((L0854Cq i).toQ : ℝ) ≤ ((L0854Wq i).toQ : ℝ) := by
  intro i
  have h : (L0854Hi i).toQ - (L0854Cq i).toQ ≤ (L0854Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0854Ctx : NLCtx L0854Cert :=
  mkCtx L0854Cert L0854Hlo L0854Hhi L0854Hwlo L0854Hwhi

/-- **The packed terminal accepts `L0854`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0854Term : pCheckTerm L0854W L0854Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0854TermPos : ∀ x ∈ L0854Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0854Ctx) L0854W_le L0854W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0854Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0854Shape pshapes_len)
    L0854Shape hpos hfoldPS L0854Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0854Bank {x : Fin 6 → ℝ} (hx : x ∈ L0854Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0854TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0855 -/

def L0855Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0855Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0855Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0855Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0855Cert : NLICert6 := mkRad2Cert L0855Lo L0855Hi L0855Cq L0855Wq

def L0855W : Fin 6 → PInt := rad2W L0855Cert

theorem L0855W_le : ∀ i, (L0855Cert.wq i).toQ ≤ (L0855W i).toQ := rad2W_le _

theorem L0855W_nonneg : ∀ i, 0 ≤ (L0855Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0855Wq i).toQ := by fin_cases i <;> norm_num [L0855Wq, QR.toQ]
  exact h

theorem L0855Shape : L0855Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0855Hlo : ∀ i, ((L0855Lo i).toQ : ℝ) ≤ ((L0855Cq i).toQ : ℝ) := by
  intro i
  have h : (L0855Lo i).toQ ≤ (L0855Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0855Hhi : ∀ i, ((L0855Cq i).toQ : ℝ) ≤ ((L0855Hi i).toQ : ℝ) := by
  intro i
  have h : (L0855Cq i).toQ ≤ (L0855Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0855Hwlo : ∀ i, ((L0855Cq i).toQ : ℝ) - ((L0855Lo i).toQ : ℝ) ≤ ((L0855Wq i).toQ : ℝ) := by
  intro i
  have h : (L0855Cq i).toQ - (L0855Lo i).toQ ≤ (L0855Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0855Hwhi : ∀ i, ((L0855Hi i).toQ : ℝ) - ((L0855Cq i).toQ : ℝ) ≤ ((L0855Wq i).toQ : ℝ) := by
  intro i
  have h : (L0855Hi i).toQ - (L0855Cq i).toQ ≤ (L0855Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0855Ctx : NLCtx L0855Cert :=
  mkCtx L0855Cert L0855Hlo L0855Hhi L0855Hwlo L0855Hwhi

/-- **The packed terminal accepts `L0855`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0855Term : pCheckTerm L0855W L0855Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0855TermPos : ∀ x ∈ L0855Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0855Ctx) L0855W_le L0855W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0855Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0855Shape pshapes_len)
    L0855Shape hpos hfoldPS L0855Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0855Bank {x : Fin 6 → ℝ} (hx : x ∈ L0855Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0855TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0856 -/

def L0856Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0856Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0856Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0856Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0856Cert : NLICert6 := mkRad2Cert L0856Lo L0856Hi L0856Cq L0856Wq

def L0856W : Fin 6 → PInt := rad2W L0856Cert

theorem L0856W_le : ∀ i, (L0856Cert.wq i).toQ ≤ (L0856W i).toQ := rad2W_le _

theorem L0856W_nonneg : ∀ i, 0 ≤ (L0856Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0856Wq i).toQ := by fin_cases i <;> norm_num [L0856Wq, QR.toQ]
  exact h

theorem L0856Shape : L0856Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0856Hlo : ∀ i, ((L0856Lo i).toQ : ℝ) ≤ ((L0856Cq i).toQ : ℝ) := by
  intro i
  have h : (L0856Lo i).toQ ≤ (L0856Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0856Hhi : ∀ i, ((L0856Cq i).toQ : ℝ) ≤ ((L0856Hi i).toQ : ℝ) := by
  intro i
  have h : (L0856Cq i).toQ ≤ (L0856Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0856Hwlo : ∀ i, ((L0856Cq i).toQ : ℝ) - ((L0856Lo i).toQ : ℝ) ≤ ((L0856Wq i).toQ : ℝ) := by
  intro i
  have h : (L0856Cq i).toQ - (L0856Lo i).toQ ≤ (L0856Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0856Hwhi : ∀ i, ((L0856Hi i).toQ : ℝ) - ((L0856Cq i).toQ : ℝ) ≤ ((L0856Wq i).toQ : ℝ) := by
  intro i
  have h : (L0856Hi i).toQ - (L0856Cq i).toQ ≤ (L0856Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0856Ctx : NLCtx L0856Cert :=
  mkCtx L0856Cert L0856Hlo L0856Hhi L0856Hwlo L0856Hwhi

/-- **The packed terminal accepts `L0856`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0856Term : pCheckTerm L0856W L0856Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0856TermPos : ∀ x ∈ L0856Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0856Ctx) L0856W_le L0856W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0856Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0856Shape pshapes_len)
    L0856Shape hpos hfoldPS L0856Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0856Bank {x : Fin 6 → ℝ} (hx : x ∈ L0856Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0856TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0857 -/

def L0857Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0857Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0857Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0857Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0857Cert : NLICert6 := mkRad2Cert L0857Lo L0857Hi L0857Cq L0857Wq

def L0857W : Fin 6 → PInt := rad2W L0857Cert

theorem L0857W_le : ∀ i, (L0857Cert.wq i).toQ ≤ (L0857W i).toQ := rad2W_le _

theorem L0857W_nonneg : ∀ i, 0 ≤ (L0857Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0857Wq i).toQ := by fin_cases i <;> norm_num [L0857Wq, QR.toQ]
  exact h

theorem L0857Shape : L0857Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0857Hlo : ∀ i, ((L0857Lo i).toQ : ℝ) ≤ ((L0857Cq i).toQ : ℝ) := by
  intro i
  have h : (L0857Lo i).toQ ≤ (L0857Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0857Hhi : ∀ i, ((L0857Cq i).toQ : ℝ) ≤ ((L0857Hi i).toQ : ℝ) := by
  intro i
  have h : (L0857Cq i).toQ ≤ (L0857Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0857Hwlo : ∀ i, ((L0857Cq i).toQ : ℝ) - ((L0857Lo i).toQ : ℝ) ≤ ((L0857Wq i).toQ : ℝ) := by
  intro i
  have h : (L0857Cq i).toQ - (L0857Lo i).toQ ≤ (L0857Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0857Hwhi : ∀ i, ((L0857Hi i).toQ : ℝ) - ((L0857Cq i).toQ : ℝ) ≤ ((L0857Wq i).toQ : ℝ) := by
  intro i
  have h : (L0857Hi i).toQ - (L0857Cq i).toQ ≤ (L0857Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0857Ctx : NLCtx L0857Cert :=
  mkCtx L0857Cert L0857Hlo L0857Hhi L0857Hwlo L0857Hwhi

/-- **The packed terminal accepts `L0857`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0857Term : pCheckTerm L0857W L0857Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0857TermPos : ∀ x ∈ L0857Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0857Ctx) L0857W_le L0857W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0857Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0857Shape pshapes_len)
    L0857Shape hpos hfoldPS L0857Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0857Bank {x : Fin 6 → ℝ} (hx : x ∈ L0857Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0857TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0858 -/

def L0858Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0858Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0858Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0858Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0858Cert : NLICert6 := mkRad2Cert L0858Lo L0858Hi L0858Cq L0858Wq

def L0858W : Fin 6 → PInt := rad2W L0858Cert

theorem L0858W_le : ∀ i, (L0858Cert.wq i).toQ ≤ (L0858W i).toQ := rad2W_le _

theorem L0858W_nonneg : ∀ i, 0 ≤ (L0858Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0858Wq i).toQ := by fin_cases i <;> norm_num [L0858Wq, QR.toQ]
  exact h

theorem L0858Shape : L0858Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0858Hlo : ∀ i, ((L0858Lo i).toQ : ℝ) ≤ ((L0858Cq i).toQ : ℝ) := by
  intro i
  have h : (L0858Lo i).toQ ≤ (L0858Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0858Hhi : ∀ i, ((L0858Cq i).toQ : ℝ) ≤ ((L0858Hi i).toQ : ℝ) := by
  intro i
  have h : (L0858Cq i).toQ ≤ (L0858Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0858Hwlo : ∀ i, ((L0858Cq i).toQ : ℝ) - ((L0858Lo i).toQ : ℝ) ≤ ((L0858Wq i).toQ : ℝ) := by
  intro i
  have h : (L0858Cq i).toQ - (L0858Lo i).toQ ≤ (L0858Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0858Hwhi : ∀ i, ((L0858Hi i).toQ : ℝ) - ((L0858Cq i).toQ : ℝ) ≤ ((L0858Wq i).toQ : ℝ) := by
  intro i
  have h : (L0858Hi i).toQ - (L0858Cq i).toQ ≤ (L0858Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0858Ctx : NLCtx L0858Cert :=
  mkCtx L0858Cert L0858Hlo L0858Hhi L0858Hwlo L0858Hwhi

/-- **The packed terminal accepts `L0858`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0858Term : pCheckTerm L0858W L0858Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0858TermPos : ∀ x ∈ L0858Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0858Ctx) L0858W_le L0858W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0858Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0858Shape pshapes_len)
    L0858Shape hpos hfoldPS L0858Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0858Bank {x : Fin 6 → ℝ} (hx : x ∈ L0858Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0858TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0859 -/

def L0859Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0859Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0859Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0859Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0859Cert : NLICert6 := mkRad2Cert L0859Lo L0859Hi L0859Cq L0859Wq

def L0859W : Fin 6 → PInt := rad2W L0859Cert

theorem L0859W_le : ∀ i, (L0859Cert.wq i).toQ ≤ (L0859W i).toQ := rad2W_le _

theorem L0859W_nonneg : ∀ i, 0 ≤ (L0859Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0859Wq i).toQ := by fin_cases i <;> norm_num [L0859Wq, QR.toQ]
  exact h

theorem L0859Shape : L0859Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0859Hlo : ∀ i, ((L0859Lo i).toQ : ℝ) ≤ ((L0859Cq i).toQ : ℝ) := by
  intro i
  have h : (L0859Lo i).toQ ≤ (L0859Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0859Hhi : ∀ i, ((L0859Cq i).toQ : ℝ) ≤ ((L0859Hi i).toQ : ℝ) := by
  intro i
  have h : (L0859Cq i).toQ ≤ (L0859Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0859Hwlo : ∀ i, ((L0859Cq i).toQ : ℝ) - ((L0859Lo i).toQ : ℝ) ≤ ((L0859Wq i).toQ : ℝ) := by
  intro i
  have h : (L0859Cq i).toQ - (L0859Lo i).toQ ≤ (L0859Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0859Hwhi : ∀ i, ((L0859Hi i).toQ : ℝ) - ((L0859Cq i).toQ : ℝ) ≤ ((L0859Wq i).toQ : ℝ) := by
  intro i
  have h : (L0859Hi i).toQ - (L0859Cq i).toQ ≤ (L0859Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0859Ctx : NLCtx L0859Cert :=
  mkCtx L0859Cert L0859Hlo L0859Hhi L0859Hwlo L0859Hwhi

/-- **The packed terminal accepts `L0859`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0859Term : pCheckTerm L0859W L0859Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0859TermPos : ∀ x ∈ L0859Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0859Ctx) L0859W_le L0859W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0859Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0859Shape pshapes_len)
    L0859Shape hpos hfoldPS L0859Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0859Bank {x : Fin 6 → ℝ} (hx : x ∈ L0859Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0859TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0860 -/

def L0860Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0860Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0860Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0860Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0860Cert : NLICert6 := mkRad2Cert L0860Lo L0860Hi L0860Cq L0860Wq

def L0860W : Fin 6 → PInt := rad2W L0860Cert

theorem L0860W_le : ∀ i, (L0860Cert.wq i).toQ ≤ (L0860W i).toQ := rad2W_le _

theorem L0860W_nonneg : ∀ i, 0 ≤ (L0860Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0860Wq i).toQ := by fin_cases i <;> norm_num [L0860Wq, QR.toQ]
  exact h

theorem L0860Shape : L0860Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0860Hlo : ∀ i, ((L0860Lo i).toQ : ℝ) ≤ ((L0860Cq i).toQ : ℝ) := by
  intro i
  have h : (L0860Lo i).toQ ≤ (L0860Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0860Hhi : ∀ i, ((L0860Cq i).toQ : ℝ) ≤ ((L0860Hi i).toQ : ℝ) := by
  intro i
  have h : (L0860Cq i).toQ ≤ (L0860Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0860Hwlo : ∀ i, ((L0860Cq i).toQ : ℝ) - ((L0860Lo i).toQ : ℝ) ≤ ((L0860Wq i).toQ : ℝ) := by
  intro i
  have h : (L0860Cq i).toQ - (L0860Lo i).toQ ≤ (L0860Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0860Hwhi : ∀ i, ((L0860Hi i).toQ : ℝ) - ((L0860Cq i).toQ : ℝ) ≤ ((L0860Wq i).toQ : ℝ) := by
  intro i
  have h : (L0860Hi i).toQ - (L0860Cq i).toQ ≤ (L0860Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0860Ctx : NLCtx L0860Cert :=
  mkCtx L0860Cert L0860Hlo L0860Hhi L0860Hwlo L0860Hwhi

/-- **The packed terminal accepts `L0860`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0860Term : pCheckTerm L0860W L0860Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0860TermPos : ∀ x ∈ L0860Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0860Ctx) L0860W_le L0860W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0860Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0860Shape pshapes_len)
    L0860Shape hpos hfoldPS L0860Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0860Bank {x : Fin 6 → ℝ} (hx : x ∈ L0860Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0860TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0861 -/

def L0861Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0861Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0861Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0861Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0861Cert : NLICert6 := mkRad2Cert L0861Lo L0861Hi L0861Cq L0861Wq

def L0861W : Fin 6 → PInt := rad2W L0861Cert

theorem L0861W_le : ∀ i, (L0861Cert.wq i).toQ ≤ (L0861W i).toQ := rad2W_le _

theorem L0861W_nonneg : ∀ i, 0 ≤ (L0861Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0861Wq i).toQ := by fin_cases i <;> norm_num [L0861Wq, QR.toQ]
  exact h

theorem L0861Shape : L0861Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0861Hlo : ∀ i, ((L0861Lo i).toQ : ℝ) ≤ ((L0861Cq i).toQ : ℝ) := by
  intro i
  have h : (L0861Lo i).toQ ≤ (L0861Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0861Hhi : ∀ i, ((L0861Cq i).toQ : ℝ) ≤ ((L0861Hi i).toQ : ℝ) := by
  intro i
  have h : (L0861Cq i).toQ ≤ (L0861Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0861Hwlo : ∀ i, ((L0861Cq i).toQ : ℝ) - ((L0861Lo i).toQ : ℝ) ≤ ((L0861Wq i).toQ : ℝ) := by
  intro i
  have h : (L0861Cq i).toQ - (L0861Lo i).toQ ≤ (L0861Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0861Hwhi : ∀ i, ((L0861Hi i).toQ : ℝ) - ((L0861Cq i).toQ : ℝ) ≤ ((L0861Wq i).toQ : ℝ) := by
  intro i
  have h : (L0861Hi i).toQ - (L0861Cq i).toQ ≤ (L0861Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0861Ctx : NLCtx L0861Cert :=
  mkCtx L0861Cert L0861Hlo L0861Hhi L0861Hwlo L0861Hwhi

/-- **The packed terminal accepts `L0861`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0861Term : pCheckTerm L0861W L0861Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0861TermPos : ∀ x ∈ L0861Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0861Ctx) L0861W_le L0861W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0861Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0861Shape pshapes_len)
    L0861Shape hpos hfoldPS L0861Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0861Bank {x : Fin 6 → ℝ} (hx : x ∈ L0861Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0861TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0862 -/

def L0862Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0862Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0862Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0862Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0862Cert : NLICert6 := mkRad2Cert L0862Lo L0862Hi L0862Cq L0862Wq

def L0862W : Fin 6 → PInt := rad2W L0862Cert

theorem L0862W_le : ∀ i, (L0862Cert.wq i).toQ ≤ (L0862W i).toQ := rad2W_le _

theorem L0862W_nonneg : ∀ i, 0 ≤ (L0862Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0862Wq i).toQ := by fin_cases i <;> norm_num [L0862Wq, QR.toQ]
  exact h

theorem L0862Shape : L0862Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0862Hlo : ∀ i, ((L0862Lo i).toQ : ℝ) ≤ ((L0862Cq i).toQ : ℝ) := by
  intro i
  have h : (L0862Lo i).toQ ≤ (L0862Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0862Hhi : ∀ i, ((L0862Cq i).toQ : ℝ) ≤ ((L0862Hi i).toQ : ℝ) := by
  intro i
  have h : (L0862Cq i).toQ ≤ (L0862Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0862Hwlo : ∀ i, ((L0862Cq i).toQ : ℝ) - ((L0862Lo i).toQ : ℝ) ≤ ((L0862Wq i).toQ : ℝ) := by
  intro i
  have h : (L0862Cq i).toQ - (L0862Lo i).toQ ≤ (L0862Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0862Hwhi : ∀ i, ((L0862Hi i).toQ : ℝ) - ((L0862Cq i).toQ : ℝ) ≤ ((L0862Wq i).toQ : ℝ) := by
  intro i
  have h : (L0862Hi i).toQ - (L0862Cq i).toQ ≤ (L0862Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0862Ctx : NLCtx L0862Cert :=
  mkCtx L0862Cert L0862Hlo L0862Hhi L0862Hwlo L0862Hwhi

/-- **The packed terminal accepts `L0862`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0862Term : pCheckTerm L0862W L0862Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0862TermPos : ∀ x ∈ L0862Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0862Ctx) L0862W_le L0862W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0862Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0862Shape pshapes_len)
    L0862Shape hpos hfoldPS L0862Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0862Bank {x : Fin 6 → ℝ} (hx : x ∈ L0862Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0862TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0863 -/

def L0863Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0863Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0863Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0863Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0863Cert : NLICert6 := mkRad2Cert L0863Lo L0863Hi L0863Cq L0863Wq

def L0863W : Fin 6 → PInt := rad2W L0863Cert

theorem L0863W_le : ∀ i, (L0863Cert.wq i).toQ ≤ (L0863W i).toQ := rad2W_le _

theorem L0863W_nonneg : ∀ i, 0 ≤ (L0863Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0863Wq i).toQ := by fin_cases i <;> norm_num [L0863Wq, QR.toQ]
  exact h

theorem L0863Shape : L0863Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0863Hlo : ∀ i, ((L0863Lo i).toQ : ℝ) ≤ ((L0863Cq i).toQ : ℝ) := by
  intro i
  have h : (L0863Lo i).toQ ≤ (L0863Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0863Hhi : ∀ i, ((L0863Cq i).toQ : ℝ) ≤ ((L0863Hi i).toQ : ℝ) := by
  intro i
  have h : (L0863Cq i).toQ ≤ (L0863Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0863Hwlo : ∀ i, ((L0863Cq i).toQ : ℝ) - ((L0863Lo i).toQ : ℝ) ≤ ((L0863Wq i).toQ : ℝ) := by
  intro i
  have h : (L0863Cq i).toQ - (L0863Lo i).toQ ≤ (L0863Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0863Hwhi : ∀ i, ((L0863Hi i).toQ : ℝ) - ((L0863Cq i).toQ : ℝ) ≤ ((L0863Wq i).toQ : ℝ) := by
  intro i
  have h : (L0863Hi i).toQ - (L0863Cq i).toQ ≤ (L0863Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0863Ctx : NLCtx L0863Cert :=
  mkCtx L0863Cert L0863Hlo L0863Hhi L0863Hwlo L0863Hwhi

/-- **The packed terminal accepts `L0863`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0863Term : pCheckTerm L0863W L0863Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0863TermPos : ∀ x ∈ L0863Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0863Ctx) L0863W_le L0863W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0863Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0863Shape pshapes_len)
    L0863Shape hpos hfoldPS L0863Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0863Bank {x : Fin 6 → ℝ} (hx : x ∈ L0863Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0863TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
