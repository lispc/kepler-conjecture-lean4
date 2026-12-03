/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_178 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2848 -/

def L2848Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2848Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2848Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2848Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2848Cert : NLICert6 := mkRad2Cert L2848Lo L2848Hi L2848Cq L2848Wq

def L2848W : Fin 6 → PInt := rad2W L2848Cert

theorem L2848W_le : ∀ i, (L2848Cert.wq i).toQ ≤ (L2848W i).toQ := rad2W_le _

theorem L2848W_nonneg : ∀ i, 0 ≤ (L2848Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2848Wq i).toQ := by fin_cases i <;> norm_num [L2848Wq, QR.toQ]
  exact h

theorem L2848Shape : L2848Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2848Hlo : ∀ i, ((L2848Lo i).toQ : ℝ) ≤ ((L2848Cq i).toQ : ℝ) := by
  intro i
  have h : (L2848Lo i).toQ ≤ (L2848Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2848Hhi : ∀ i, ((L2848Cq i).toQ : ℝ) ≤ ((L2848Hi i).toQ : ℝ) := by
  intro i
  have h : (L2848Cq i).toQ ≤ (L2848Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2848Hwlo : ∀ i, ((L2848Cq i).toQ : ℝ) - ((L2848Lo i).toQ : ℝ) ≤ ((L2848Wq i).toQ : ℝ) := by
  intro i
  have h : (L2848Cq i).toQ - (L2848Lo i).toQ ≤ (L2848Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2848Hwhi : ∀ i, ((L2848Hi i).toQ : ℝ) - ((L2848Cq i).toQ : ℝ) ≤ ((L2848Wq i).toQ : ℝ) := by
  intro i
  have h : (L2848Hi i).toQ - (L2848Cq i).toQ ≤ (L2848Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2848Ctx : NLCtx L2848Cert :=
  mkCtx L2848Cert L2848Hlo L2848Hhi L2848Hwlo L2848Hwhi

/-- **The packed terminal accepts `L2848`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2848Term : pCheckTerm L2848W L2848Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2848TermPos : ∀ x ∈ L2848Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2848Ctx) L2848W_le L2848W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2848Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2848Shape pshapes_len)
    L2848Shape hpos hfoldPS L2848Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2848Bank {x : Fin 6 → ℝ} (hx : x ∈ L2848Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2848TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2849 -/

def L2849Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2849Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2849Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2849Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2849Cert : NLICert6 := mkRad2Cert L2849Lo L2849Hi L2849Cq L2849Wq

def L2849W : Fin 6 → PInt := rad2W L2849Cert

theorem L2849W_le : ∀ i, (L2849Cert.wq i).toQ ≤ (L2849W i).toQ := rad2W_le _

theorem L2849W_nonneg : ∀ i, 0 ≤ (L2849Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2849Wq i).toQ := by fin_cases i <;> norm_num [L2849Wq, QR.toQ]
  exact h

theorem L2849Shape : L2849Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2849Hlo : ∀ i, ((L2849Lo i).toQ : ℝ) ≤ ((L2849Cq i).toQ : ℝ) := by
  intro i
  have h : (L2849Lo i).toQ ≤ (L2849Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2849Hhi : ∀ i, ((L2849Cq i).toQ : ℝ) ≤ ((L2849Hi i).toQ : ℝ) := by
  intro i
  have h : (L2849Cq i).toQ ≤ (L2849Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2849Hwlo : ∀ i, ((L2849Cq i).toQ : ℝ) - ((L2849Lo i).toQ : ℝ) ≤ ((L2849Wq i).toQ : ℝ) := by
  intro i
  have h : (L2849Cq i).toQ - (L2849Lo i).toQ ≤ (L2849Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2849Hwhi : ∀ i, ((L2849Hi i).toQ : ℝ) - ((L2849Cq i).toQ : ℝ) ≤ ((L2849Wq i).toQ : ℝ) := by
  intro i
  have h : (L2849Hi i).toQ - (L2849Cq i).toQ ≤ (L2849Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2849Ctx : NLCtx L2849Cert :=
  mkCtx L2849Cert L2849Hlo L2849Hhi L2849Hwlo L2849Hwhi

/-- **The packed terminal accepts `L2849`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2849Term : pCheckTerm L2849W L2849Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2849TermPos : ∀ x ∈ L2849Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2849Ctx) L2849W_le L2849W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2849Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2849Shape pshapes_len)
    L2849Shape hpos hfoldPS L2849Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2849Bank {x : Fin 6 → ℝ} (hx : x ∈ L2849Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2849TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2850 -/

def L2850Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2850Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2850Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2850Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2850Cert : NLICert6 := mkRad2Cert L2850Lo L2850Hi L2850Cq L2850Wq

def L2850W : Fin 6 → PInt := rad2W L2850Cert

theorem L2850W_le : ∀ i, (L2850Cert.wq i).toQ ≤ (L2850W i).toQ := rad2W_le _

theorem L2850W_nonneg : ∀ i, 0 ≤ (L2850Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2850Wq i).toQ := by fin_cases i <;> norm_num [L2850Wq, QR.toQ]
  exact h

theorem L2850Shape : L2850Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2850Hlo : ∀ i, ((L2850Lo i).toQ : ℝ) ≤ ((L2850Cq i).toQ : ℝ) := by
  intro i
  have h : (L2850Lo i).toQ ≤ (L2850Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2850Hhi : ∀ i, ((L2850Cq i).toQ : ℝ) ≤ ((L2850Hi i).toQ : ℝ) := by
  intro i
  have h : (L2850Cq i).toQ ≤ (L2850Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2850Hwlo : ∀ i, ((L2850Cq i).toQ : ℝ) - ((L2850Lo i).toQ : ℝ) ≤ ((L2850Wq i).toQ : ℝ) := by
  intro i
  have h : (L2850Cq i).toQ - (L2850Lo i).toQ ≤ (L2850Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2850Hwhi : ∀ i, ((L2850Hi i).toQ : ℝ) - ((L2850Cq i).toQ : ℝ) ≤ ((L2850Wq i).toQ : ℝ) := by
  intro i
  have h : (L2850Hi i).toQ - (L2850Cq i).toQ ≤ (L2850Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2850Ctx : NLCtx L2850Cert :=
  mkCtx L2850Cert L2850Hlo L2850Hhi L2850Hwlo L2850Hwhi

/-- **The packed terminal accepts `L2850`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2850Term : pCheckTerm L2850W L2850Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2850TermPos : ∀ x ∈ L2850Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2850Ctx) L2850W_le L2850W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2850Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2850Shape pshapes_len)
    L2850Shape hpos hfoldPS L2850Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2850Bank {x : Fin 6 → ℝ} (hx : x ∈ L2850Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2850TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2851 -/

def L2851Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2851Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2851Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2851Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2851Cert : NLICert6 := mkRad2Cert L2851Lo L2851Hi L2851Cq L2851Wq

def L2851W : Fin 6 → PInt := rad2W L2851Cert

theorem L2851W_le : ∀ i, (L2851Cert.wq i).toQ ≤ (L2851W i).toQ := rad2W_le _

theorem L2851W_nonneg : ∀ i, 0 ≤ (L2851Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2851Wq i).toQ := by fin_cases i <;> norm_num [L2851Wq, QR.toQ]
  exact h

theorem L2851Shape : L2851Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2851Hlo : ∀ i, ((L2851Lo i).toQ : ℝ) ≤ ((L2851Cq i).toQ : ℝ) := by
  intro i
  have h : (L2851Lo i).toQ ≤ (L2851Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2851Hhi : ∀ i, ((L2851Cq i).toQ : ℝ) ≤ ((L2851Hi i).toQ : ℝ) := by
  intro i
  have h : (L2851Cq i).toQ ≤ (L2851Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2851Hwlo : ∀ i, ((L2851Cq i).toQ : ℝ) - ((L2851Lo i).toQ : ℝ) ≤ ((L2851Wq i).toQ : ℝ) := by
  intro i
  have h : (L2851Cq i).toQ - (L2851Lo i).toQ ≤ (L2851Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2851Hwhi : ∀ i, ((L2851Hi i).toQ : ℝ) - ((L2851Cq i).toQ : ℝ) ≤ ((L2851Wq i).toQ : ℝ) := by
  intro i
  have h : (L2851Hi i).toQ - (L2851Cq i).toQ ≤ (L2851Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2851Ctx : NLCtx L2851Cert :=
  mkCtx L2851Cert L2851Hlo L2851Hhi L2851Hwlo L2851Hwhi

/-- **The packed terminal accepts `L2851`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2851Term : pCheckTerm L2851W L2851Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2851TermPos : ∀ x ∈ L2851Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2851Ctx) L2851W_le L2851W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2851Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2851Shape pshapes_len)
    L2851Shape hpos hfoldPS L2851Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2851Bank {x : Fin 6 → ℝ} (hx : x ∈ L2851Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2851TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2852 -/

def L2852Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2852Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2852Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2852Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2852Cert : NLICert6 := mkRad2Cert L2852Lo L2852Hi L2852Cq L2852Wq

def L2852W : Fin 6 → PInt := rad2W L2852Cert

theorem L2852W_le : ∀ i, (L2852Cert.wq i).toQ ≤ (L2852W i).toQ := rad2W_le _

theorem L2852W_nonneg : ∀ i, 0 ≤ (L2852Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2852Wq i).toQ := by fin_cases i <;> norm_num [L2852Wq, QR.toQ]
  exact h

theorem L2852Shape : L2852Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2852Hlo : ∀ i, ((L2852Lo i).toQ : ℝ) ≤ ((L2852Cq i).toQ : ℝ) := by
  intro i
  have h : (L2852Lo i).toQ ≤ (L2852Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2852Hhi : ∀ i, ((L2852Cq i).toQ : ℝ) ≤ ((L2852Hi i).toQ : ℝ) := by
  intro i
  have h : (L2852Cq i).toQ ≤ (L2852Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2852Hwlo : ∀ i, ((L2852Cq i).toQ : ℝ) - ((L2852Lo i).toQ : ℝ) ≤ ((L2852Wq i).toQ : ℝ) := by
  intro i
  have h : (L2852Cq i).toQ - (L2852Lo i).toQ ≤ (L2852Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2852Hwhi : ∀ i, ((L2852Hi i).toQ : ℝ) - ((L2852Cq i).toQ : ℝ) ≤ ((L2852Wq i).toQ : ℝ) := by
  intro i
  have h : (L2852Hi i).toQ - (L2852Cq i).toQ ≤ (L2852Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2852Ctx : NLCtx L2852Cert :=
  mkCtx L2852Cert L2852Hlo L2852Hhi L2852Hwlo L2852Hwhi

/-- **The packed terminal accepts `L2852`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2852Term : pCheckTerm L2852W L2852Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2852TermPos : ∀ x ∈ L2852Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2852Ctx) L2852W_le L2852W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2852Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2852Shape pshapes_len)
    L2852Shape hpos hfoldPS L2852Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2852Bank {x : Fin 6 → ℝ} (hx : x ∈ L2852Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2852TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2853 -/

def L2853Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2853Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2853Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2853Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2853Cert : NLICert6 := mkRad2Cert L2853Lo L2853Hi L2853Cq L2853Wq

def L2853W : Fin 6 → PInt := rad2W L2853Cert

theorem L2853W_le : ∀ i, (L2853Cert.wq i).toQ ≤ (L2853W i).toQ := rad2W_le _

theorem L2853W_nonneg : ∀ i, 0 ≤ (L2853Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2853Wq i).toQ := by fin_cases i <;> norm_num [L2853Wq, QR.toQ]
  exact h

theorem L2853Shape : L2853Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2853Hlo : ∀ i, ((L2853Lo i).toQ : ℝ) ≤ ((L2853Cq i).toQ : ℝ) := by
  intro i
  have h : (L2853Lo i).toQ ≤ (L2853Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2853Hhi : ∀ i, ((L2853Cq i).toQ : ℝ) ≤ ((L2853Hi i).toQ : ℝ) := by
  intro i
  have h : (L2853Cq i).toQ ≤ (L2853Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2853Hwlo : ∀ i, ((L2853Cq i).toQ : ℝ) - ((L2853Lo i).toQ : ℝ) ≤ ((L2853Wq i).toQ : ℝ) := by
  intro i
  have h : (L2853Cq i).toQ - (L2853Lo i).toQ ≤ (L2853Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2853Hwhi : ∀ i, ((L2853Hi i).toQ : ℝ) - ((L2853Cq i).toQ : ℝ) ≤ ((L2853Wq i).toQ : ℝ) := by
  intro i
  have h : (L2853Hi i).toQ - (L2853Cq i).toQ ≤ (L2853Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2853Ctx : NLCtx L2853Cert :=
  mkCtx L2853Cert L2853Hlo L2853Hhi L2853Hwlo L2853Hwhi

/-- **The packed terminal accepts `L2853`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2853Term : pCheckTerm L2853W L2853Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2853TermPos : ∀ x ∈ L2853Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2853Ctx) L2853W_le L2853W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2853Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2853Shape pshapes_len)
    L2853Shape hpos hfoldPS L2853Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2853Bank {x : Fin 6 → ℝ} (hx : x ∈ L2853Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2853TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2854 -/

def L2854Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2854Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2854Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩]
def L2854Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2854Cert : NLICert6 := mkRad2Cert L2854Lo L2854Hi L2854Cq L2854Wq

def L2854W : Fin 6 → PInt := rad2W L2854Cert

theorem L2854W_le : ∀ i, (L2854Cert.wq i).toQ ≤ (L2854W i).toQ := rad2W_le _

theorem L2854W_nonneg : ∀ i, 0 ≤ (L2854Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2854Wq i).toQ := by fin_cases i <;> norm_num [L2854Wq, QR.toQ]
  exact h

theorem L2854Shape : L2854Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2854Hlo : ∀ i, ((L2854Lo i).toQ : ℝ) ≤ ((L2854Cq i).toQ : ℝ) := by
  intro i
  have h : (L2854Lo i).toQ ≤ (L2854Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2854Hhi : ∀ i, ((L2854Cq i).toQ : ℝ) ≤ ((L2854Hi i).toQ : ℝ) := by
  intro i
  have h : (L2854Cq i).toQ ≤ (L2854Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2854Hwlo : ∀ i, ((L2854Cq i).toQ : ℝ) - ((L2854Lo i).toQ : ℝ) ≤ ((L2854Wq i).toQ : ℝ) := by
  intro i
  have h : (L2854Cq i).toQ - (L2854Lo i).toQ ≤ (L2854Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2854Hwhi : ∀ i, ((L2854Hi i).toQ : ℝ) - ((L2854Cq i).toQ : ℝ) ≤ ((L2854Wq i).toQ : ℝ) := by
  intro i
  have h : (L2854Hi i).toQ - (L2854Cq i).toQ ≤ (L2854Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2854Ctx : NLCtx L2854Cert :=
  mkCtx L2854Cert L2854Hlo L2854Hhi L2854Hwlo L2854Hwhi

/-- **The packed terminal accepts `L2854`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2854Term : pCheckTerm L2854W L2854Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2854TermPos : ∀ x ∈ L2854Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2854Ctx) L2854W_le L2854W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2854Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2854Shape pshapes_len)
    L2854Shape hpos hfoldPS L2854Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2854Bank {x : Fin 6 → ℝ} (hx : x ∈ L2854Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2854TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2855 -/

def L2855Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2855Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2855Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2855Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2855Cert : NLICert6 := mkRad2Cert L2855Lo L2855Hi L2855Cq L2855Wq

def L2855W : Fin 6 → PInt := rad2W L2855Cert

theorem L2855W_le : ∀ i, (L2855Cert.wq i).toQ ≤ (L2855W i).toQ := rad2W_le _

theorem L2855W_nonneg : ∀ i, 0 ≤ (L2855Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2855Wq i).toQ := by fin_cases i <;> norm_num [L2855Wq, QR.toQ]
  exact h

theorem L2855Shape : L2855Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2855Hlo : ∀ i, ((L2855Lo i).toQ : ℝ) ≤ ((L2855Cq i).toQ : ℝ) := by
  intro i
  have h : (L2855Lo i).toQ ≤ (L2855Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2855Hhi : ∀ i, ((L2855Cq i).toQ : ℝ) ≤ ((L2855Hi i).toQ : ℝ) := by
  intro i
  have h : (L2855Cq i).toQ ≤ (L2855Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2855Hwlo : ∀ i, ((L2855Cq i).toQ : ℝ) - ((L2855Lo i).toQ : ℝ) ≤ ((L2855Wq i).toQ : ℝ) := by
  intro i
  have h : (L2855Cq i).toQ - (L2855Lo i).toQ ≤ (L2855Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2855Hwhi : ∀ i, ((L2855Hi i).toQ : ℝ) - ((L2855Cq i).toQ : ℝ) ≤ ((L2855Wq i).toQ : ℝ) := by
  intro i
  have h : (L2855Hi i).toQ - (L2855Cq i).toQ ≤ (L2855Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2855Ctx : NLCtx L2855Cert :=
  mkCtx L2855Cert L2855Hlo L2855Hhi L2855Hwlo L2855Hwhi

/-- **The packed terminal accepts `L2855`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2855Term : pCheckTerm L2855W L2855Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2855TermPos : ∀ x ∈ L2855Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2855Ctx) L2855W_le L2855W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2855Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2855Shape pshapes_len)
    L2855Shape hpos hfoldPS L2855Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2855Bank {x : Fin 6 → ℝ} (hx : x ∈ L2855Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2855TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2856 -/

def L2856Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2856Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2856Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2856Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2856Cert : NLICert6 := mkRad2Cert L2856Lo L2856Hi L2856Cq L2856Wq

def L2856W : Fin 6 → PInt := rad2W L2856Cert

theorem L2856W_le : ∀ i, (L2856Cert.wq i).toQ ≤ (L2856W i).toQ := rad2W_le _

theorem L2856W_nonneg : ∀ i, 0 ≤ (L2856Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2856Wq i).toQ := by fin_cases i <;> norm_num [L2856Wq, QR.toQ]
  exact h

theorem L2856Shape : L2856Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2856Hlo : ∀ i, ((L2856Lo i).toQ : ℝ) ≤ ((L2856Cq i).toQ : ℝ) := by
  intro i
  have h : (L2856Lo i).toQ ≤ (L2856Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2856Hhi : ∀ i, ((L2856Cq i).toQ : ℝ) ≤ ((L2856Hi i).toQ : ℝ) := by
  intro i
  have h : (L2856Cq i).toQ ≤ (L2856Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2856Hwlo : ∀ i, ((L2856Cq i).toQ : ℝ) - ((L2856Lo i).toQ : ℝ) ≤ ((L2856Wq i).toQ : ℝ) := by
  intro i
  have h : (L2856Cq i).toQ - (L2856Lo i).toQ ≤ (L2856Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2856Hwhi : ∀ i, ((L2856Hi i).toQ : ℝ) - ((L2856Cq i).toQ : ℝ) ≤ ((L2856Wq i).toQ : ℝ) := by
  intro i
  have h : (L2856Hi i).toQ - (L2856Cq i).toQ ≤ (L2856Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2856Ctx : NLCtx L2856Cert :=
  mkCtx L2856Cert L2856Hlo L2856Hhi L2856Hwlo L2856Hwhi

/-- **The packed terminal accepts `L2856`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2856Term : pCheckTerm L2856W L2856Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2856TermPos : ∀ x ∈ L2856Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2856Ctx) L2856W_le L2856W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2856Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2856Shape pshapes_len)
    L2856Shape hpos hfoldPS L2856Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2856Bank {x : Fin 6 → ℝ} (hx : x ∈ L2856Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2856TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2857 -/

def L2857Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2857Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2857Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2857Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2857Cert : NLICert6 := mkRad2Cert L2857Lo L2857Hi L2857Cq L2857Wq

def L2857W : Fin 6 → PInt := rad2W L2857Cert

theorem L2857W_le : ∀ i, (L2857Cert.wq i).toQ ≤ (L2857W i).toQ := rad2W_le _

theorem L2857W_nonneg : ∀ i, 0 ≤ (L2857Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2857Wq i).toQ := by fin_cases i <;> norm_num [L2857Wq, QR.toQ]
  exact h

theorem L2857Shape : L2857Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2857Hlo : ∀ i, ((L2857Lo i).toQ : ℝ) ≤ ((L2857Cq i).toQ : ℝ) := by
  intro i
  have h : (L2857Lo i).toQ ≤ (L2857Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2857Hhi : ∀ i, ((L2857Cq i).toQ : ℝ) ≤ ((L2857Hi i).toQ : ℝ) := by
  intro i
  have h : (L2857Cq i).toQ ≤ (L2857Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2857Hwlo : ∀ i, ((L2857Cq i).toQ : ℝ) - ((L2857Lo i).toQ : ℝ) ≤ ((L2857Wq i).toQ : ℝ) := by
  intro i
  have h : (L2857Cq i).toQ - (L2857Lo i).toQ ≤ (L2857Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2857Hwhi : ∀ i, ((L2857Hi i).toQ : ℝ) - ((L2857Cq i).toQ : ℝ) ≤ ((L2857Wq i).toQ : ℝ) := by
  intro i
  have h : (L2857Hi i).toQ - (L2857Cq i).toQ ≤ (L2857Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2857Ctx : NLCtx L2857Cert :=
  mkCtx L2857Cert L2857Hlo L2857Hhi L2857Hwlo L2857Hwhi

/-- **The packed terminal accepts `L2857`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2857Term : pCheckTerm L2857W L2857Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2857TermPos : ∀ x ∈ L2857Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2857Ctx) L2857W_le L2857W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2857Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2857Shape pshapes_len)
    L2857Shape hpos hfoldPS L2857Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2857Bank {x : Fin 6 → ℝ} (hx : x ∈ L2857Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2857TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2858 -/

def L2858Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2858Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2858Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2858Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2858Cert : NLICert6 := mkRad2Cert L2858Lo L2858Hi L2858Cq L2858Wq

def L2858W : Fin 6 → PInt := rad2W L2858Cert

theorem L2858W_le : ∀ i, (L2858Cert.wq i).toQ ≤ (L2858W i).toQ := rad2W_le _

theorem L2858W_nonneg : ∀ i, 0 ≤ (L2858Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2858Wq i).toQ := by fin_cases i <;> norm_num [L2858Wq, QR.toQ]
  exact h

theorem L2858Shape : L2858Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2858Hlo : ∀ i, ((L2858Lo i).toQ : ℝ) ≤ ((L2858Cq i).toQ : ℝ) := by
  intro i
  have h : (L2858Lo i).toQ ≤ (L2858Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2858Hhi : ∀ i, ((L2858Cq i).toQ : ℝ) ≤ ((L2858Hi i).toQ : ℝ) := by
  intro i
  have h : (L2858Cq i).toQ ≤ (L2858Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2858Hwlo : ∀ i, ((L2858Cq i).toQ : ℝ) - ((L2858Lo i).toQ : ℝ) ≤ ((L2858Wq i).toQ : ℝ) := by
  intro i
  have h : (L2858Cq i).toQ - (L2858Lo i).toQ ≤ (L2858Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2858Hwhi : ∀ i, ((L2858Hi i).toQ : ℝ) - ((L2858Cq i).toQ : ℝ) ≤ ((L2858Wq i).toQ : ℝ) := by
  intro i
  have h : (L2858Hi i).toQ - (L2858Cq i).toQ ≤ (L2858Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2858Ctx : NLCtx L2858Cert :=
  mkCtx L2858Cert L2858Hlo L2858Hhi L2858Hwlo L2858Hwhi

/-- **The packed terminal accepts `L2858`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2858Term : pCheckTerm L2858W L2858Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2858TermPos : ∀ x ∈ L2858Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2858Ctx) L2858W_le L2858W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2858Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2858Shape pshapes_len)
    L2858Shape hpos hfoldPS L2858Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2858Bank {x : Fin 6 → ℝ} (hx : x ∈ L2858Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2858TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2859 -/

def L2859Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2859Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2859Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2859Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2859Cert : NLICert6 := mkRad2Cert L2859Lo L2859Hi L2859Cq L2859Wq

def L2859W : Fin 6 → PInt := rad2W L2859Cert

theorem L2859W_le : ∀ i, (L2859Cert.wq i).toQ ≤ (L2859W i).toQ := rad2W_le _

theorem L2859W_nonneg : ∀ i, 0 ≤ (L2859Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2859Wq i).toQ := by fin_cases i <;> norm_num [L2859Wq, QR.toQ]
  exact h

theorem L2859Shape : L2859Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2859Hlo : ∀ i, ((L2859Lo i).toQ : ℝ) ≤ ((L2859Cq i).toQ : ℝ) := by
  intro i
  have h : (L2859Lo i).toQ ≤ (L2859Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2859Hhi : ∀ i, ((L2859Cq i).toQ : ℝ) ≤ ((L2859Hi i).toQ : ℝ) := by
  intro i
  have h : (L2859Cq i).toQ ≤ (L2859Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2859Hwlo : ∀ i, ((L2859Cq i).toQ : ℝ) - ((L2859Lo i).toQ : ℝ) ≤ ((L2859Wq i).toQ : ℝ) := by
  intro i
  have h : (L2859Cq i).toQ - (L2859Lo i).toQ ≤ (L2859Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2859Hwhi : ∀ i, ((L2859Hi i).toQ : ℝ) - ((L2859Cq i).toQ : ℝ) ≤ ((L2859Wq i).toQ : ℝ) := by
  intro i
  have h : (L2859Hi i).toQ - (L2859Cq i).toQ ≤ (L2859Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2859Ctx : NLCtx L2859Cert :=
  mkCtx L2859Cert L2859Hlo L2859Hhi L2859Hwlo L2859Hwhi

/-- **The packed terminal accepts `L2859`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2859Term : pCheckTerm L2859W L2859Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2859TermPos : ∀ x ∈ L2859Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2859Ctx) L2859W_le L2859W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2859Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2859Shape pshapes_len)
    L2859Shape hpos hfoldPS L2859Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2859Bank {x : Fin 6 → ℝ} (hx : x ∈ L2859Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2859TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2860 -/

def L2860Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2860Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2860Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2860Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2860Cert : NLICert6 := mkRad2Cert L2860Lo L2860Hi L2860Cq L2860Wq

def L2860W : Fin 6 → PInt := rad2W L2860Cert

theorem L2860W_le : ∀ i, (L2860Cert.wq i).toQ ≤ (L2860W i).toQ := rad2W_le _

theorem L2860W_nonneg : ∀ i, 0 ≤ (L2860Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2860Wq i).toQ := by fin_cases i <;> norm_num [L2860Wq, QR.toQ]
  exact h

theorem L2860Shape : L2860Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2860Hlo : ∀ i, ((L2860Lo i).toQ : ℝ) ≤ ((L2860Cq i).toQ : ℝ) := by
  intro i
  have h : (L2860Lo i).toQ ≤ (L2860Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2860Hhi : ∀ i, ((L2860Cq i).toQ : ℝ) ≤ ((L2860Hi i).toQ : ℝ) := by
  intro i
  have h : (L2860Cq i).toQ ≤ (L2860Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2860Hwlo : ∀ i, ((L2860Cq i).toQ : ℝ) - ((L2860Lo i).toQ : ℝ) ≤ ((L2860Wq i).toQ : ℝ) := by
  intro i
  have h : (L2860Cq i).toQ - (L2860Lo i).toQ ≤ (L2860Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2860Hwhi : ∀ i, ((L2860Hi i).toQ : ℝ) - ((L2860Cq i).toQ : ℝ) ≤ ((L2860Wq i).toQ : ℝ) := by
  intro i
  have h : (L2860Hi i).toQ - (L2860Cq i).toQ ≤ (L2860Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2860Ctx : NLCtx L2860Cert :=
  mkCtx L2860Cert L2860Hlo L2860Hhi L2860Hwlo L2860Hwhi

/-- **The packed terminal accepts `L2860`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2860Term : pCheckTerm L2860W L2860Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2860TermPos : ∀ x ∈ L2860Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2860Ctx) L2860W_le L2860W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2860Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2860Shape pshapes_len)
    L2860Shape hpos hfoldPS L2860Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2860Bank {x : Fin 6 → ℝ} (hx : x ∈ L2860Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2860TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2861 -/

def L2861Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2861Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2861Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2861Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2861Cert : NLICert6 := mkRad2Cert L2861Lo L2861Hi L2861Cq L2861Wq

def L2861W : Fin 6 → PInt := rad2W L2861Cert

theorem L2861W_le : ∀ i, (L2861Cert.wq i).toQ ≤ (L2861W i).toQ := rad2W_le _

theorem L2861W_nonneg : ∀ i, 0 ≤ (L2861Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2861Wq i).toQ := by fin_cases i <;> norm_num [L2861Wq, QR.toQ]
  exact h

theorem L2861Shape : L2861Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2861Hlo : ∀ i, ((L2861Lo i).toQ : ℝ) ≤ ((L2861Cq i).toQ : ℝ) := by
  intro i
  have h : (L2861Lo i).toQ ≤ (L2861Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2861Hhi : ∀ i, ((L2861Cq i).toQ : ℝ) ≤ ((L2861Hi i).toQ : ℝ) := by
  intro i
  have h : (L2861Cq i).toQ ≤ (L2861Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2861Hwlo : ∀ i, ((L2861Cq i).toQ : ℝ) - ((L2861Lo i).toQ : ℝ) ≤ ((L2861Wq i).toQ : ℝ) := by
  intro i
  have h : (L2861Cq i).toQ - (L2861Lo i).toQ ≤ (L2861Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2861Hwhi : ∀ i, ((L2861Hi i).toQ : ℝ) - ((L2861Cq i).toQ : ℝ) ≤ ((L2861Wq i).toQ : ℝ) := by
  intro i
  have h : (L2861Hi i).toQ - (L2861Cq i).toQ ≤ (L2861Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2861Ctx : NLCtx L2861Cert :=
  mkCtx L2861Cert L2861Hlo L2861Hhi L2861Hwlo L2861Hwhi

/-- **The packed terminal accepts `L2861`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2861Term : pCheckTerm L2861W L2861Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2861TermPos : ∀ x ∈ L2861Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2861Ctx) L2861W_le L2861W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2861Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2861Shape pshapes_len)
    L2861Shape hpos hfoldPS L2861Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2861Bank {x : Fin 6 → ℝ} (hx : x ∈ L2861Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2861TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2862 -/

def L2862Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2862Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2862Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2862Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2862Cert : NLICert6 := mkRad2Cert L2862Lo L2862Hi L2862Cq L2862Wq

def L2862W : Fin 6 → PInt := rad2W L2862Cert

theorem L2862W_le : ∀ i, (L2862Cert.wq i).toQ ≤ (L2862W i).toQ := rad2W_le _

theorem L2862W_nonneg : ∀ i, 0 ≤ (L2862Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2862Wq i).toQ := by fin_cases i <;> norm_num [L2862Wq, QR.toQ]
  exact h

theorem L2862Shape : L2862Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2862Hlo : ∀ i, ((L2862Lo i).toQ : ℝ) ≤ ((L2862Cq i).toQ : ℝ) := by
  intro i
  have h : (L2862Lo i).toQ ≤ (L2862Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2862Hhi : ∀ i, ((L2862Cq i).toQ : ℝ) ≤ ((L2862Hi i).toQ : ℝ) := by
  intro i
  have h : (L2862Cq i).toQ ≤ (L2862Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2862Hwlo : ∀ i, ((L2862Cq i).toQ : ℝ) - ((L2862Lo i).toQ : ℝ) ≤ ((L2862Wq i).toQ : ℝ) := by
  intro i
  have h : (L2862Cq i).toQ - (L2862Lo i).toQ ≤ (L2862Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2862Hwhi : ∀ i, ((L2862Hi i).toQ : ℝ) - ((L2862Cq i).toQ : ℝ) ≤ ((L2862Wq i).toQ : ℝ) := by
  intro i
  have h : (L2862Hi i).toQ - (L2862Cq i).toQ ≤ (L2862Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2862Ctx : NLCtx L2862Cert :=
  mkCtx L2862Cert L2862Hlo L2862Hhi L2862Hwlo L2862Hwhi

/-- **The packed terminal accepts `L2862`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2862Term : pCheckTerm L2862W L2862Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2862TermPos : ∀ x ∈ L2862Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2862Ctx) L2862W_le L2862W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2862Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2862Shape pshapes_len)
    L2862Shape hpos hfoldPS L2862Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2862Bank {x : Fin 6 → ℝ} (hx : x ∈ L2862Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2862TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2863 -/

def L2863Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2863Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2863Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩]
def L2863Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2863Cert : NLICert6 := mkRad2Cert L2863Lo L2863Hi L2863Cq L2863Wq

def L2863W : Fin 6 → PInt := rad2W L2863Cert

theorem L2863W_le : ∀ i, (L2863Cert.wq i).toQ ≤ (L2863W i).toQ := rad2W_le _

theorem L2863W_nonneg : ∀ i, 0 ≤ (L2863Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2863Wq i).toQ := by fin_cases i <;> norm_num [L2863Wq, QR.toQ]
  exact h

theorem L2863Shape : L2863Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2863Hlo : ∀ i, ((L2863Lo i).toQ : ℝ) ≤ ((L2863Cq i).toQ : ℝ) := by
  intro i
  have h : (L2863Lo i).toQ ≤ (L2863Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2863Hhi : ∀ i, ((L2863Cq i).toQ : ℝ) ≤ ((L2863Hi i).toQ : ℝ) := by
  intro i
  have h : (L2863Cq i).toQ ≤ (L2863Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2863Hwlo : ∀ i, ((L2863Cq i).toQ : ℝ) - ((L2863Lo i).toQ : ℝ) ≤ ((L2863Wq i).toQ : ℝ) := by
  intro i
  have h : (L2863Cq i).toQ - (L2863Lo i).toQ ≤ (L2863Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2863Hwhi : ∀ i, ((L2863Hi i).toQ : ℝ) - ((L2863Cq i).toQ : ℝ) ≤ ((L2863Wq i).toQ : ℝ) := by
  intro i
  have h : (L2863Hi i).toQ - (L2863Cq i).toQ ≤ (L2863Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2863Ctx : NLCtx L2863Cert :=
  mkCtx L2863Cert L2863Hlo L2863Hhi L2863Hwlo L2863Hwhi

/-- **The packed terminal accepts `L2863`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2863Term : pCheckTerm L2863W L2863Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2863TermPos : ∀ x ∈ L2863Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2863Ctx) L2863W_le L2863W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2863Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2863Shape pshapes_len)
    L2863Shape hpos hfoldPS L2863Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2863Bank {x : Fin 6 → ℝ} (hx : x ∈ L2863Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2863TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
