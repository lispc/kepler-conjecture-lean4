/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_143 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2288 -/

def L2288Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2288Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2288Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L2288Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2288Cert : NLICert6 := mkRad2Cert L2288Lo L2288Hi L2288Cq L2288Wq

def L2288W : Fin 6 → PInt := rad2W L2288Cert

theorem L2288W_le : ∀ i, (L2288Cert.wq i).toQ ≤ (L2288W i).toQ := rad2W_le _

theorem L2288W_nonneg : ∀ i, 0 ≤ (L2288Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2288Wq i).toQ := by fin_cases i <;> norm_num [L2288Wq, QR.toQ]
  exact h

theorem L2288Shape : L2288Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2288Hlo : ∀ i, ((L2288Lo i).toQ : ℝ) ≤ ((L2288Cq i).toQ : ℝ) := by
  intro i
  have h : (L2288Lo i).toQ ≤ (L2288Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2288Hhi : ∀ i, ((L2288Cq i).toQ : ℝ) ≤ ((L2288Hi i).toQ : ℝ) := by
  intro i
  have h : (L2288Cq i).toQ ≤ (L2288Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2288Hwlo : ∀ i, ((L2288Cq i).toQ : ℝ) - ((L2288Lo i).toQ : ℝ) ≤ ((L2288Wq i).toQ : ℝ) := by
  intro i
  have h : (L2288Cq i).toQ - (L2288Lo i).toQ ≤ (L2288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2288Hwhi : ∀ i, ((L2288Hi i).toQ : ℝ) - ((L2288Cq i).toQ : ℝ) ≤ ((L2288Wq i).toQ : ℝ) := by
  intro i
  have h : (L2288Hi i).toQ - (L2288Cq i).toQ ≤ (L2288Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2288Ctx : NLCtx L2288Cert :=
  mkCtx L2288Cert L2288Hlo L2288Hhi L2288Hwlo L2288Hwhi

/-- **The packed terminal accepts `L2288`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2288Term : pCheckTerm L2288W L2288Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2288TermPos : ∀ x ∈ L2288Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2288Ctx) L2288W_le L2288W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2288Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2288Shape pshapes_len)
    L2288Shape hpos hfoldPS L2288Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2288Bank {x : Fin 6 → ℝ} (hx : x ∈ L2288Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2288TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2289 -/

def L2289Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2289Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2289Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L2289Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2289Cert : NLICert6 := mkRad2Cert L2289Lo L2289Hi L2289Cq L2289Wq

def L2289W : Fin 6 → PInt := rad2W L2289Cert

theorem L2289W_le : ∀ i, (L2289Cert.wq i).toQ ≤ (L2289W i).toQ := rad2W_le _

theorem L2289W_nonneg : ∀ i, 0 ≤ (L2289Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2289Wq i).toQ := by fin_cases i <;> norm_num [L2289Wq, QR.toQ]
  exact h

theorem L2289Shape : L2289Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2289Hlo : ∀ i, ((L2289Lo i).toQ : ℝ) ≤ ((L2289Cq i).toQ : ℝ) := by
  intro i
  have h : (L2289Lo i).toQ ≤ (L2289Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2289Hhi : ∀ i, ((L2289Cq i).toQ : ℝ) ≤ ((L2289Hi i).toQ : ℝ) := by
  intro i
  have h : (L2289Cq i).toQ ≤ (L2289Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2289Hwlo : ∀ i, ((L2289Cq i).toQ : ℝ) - ((L2289Lo i).toQ : ℝ) ≤ ((L2289Wq i).toQ : ℝ) := by
  intro i
  have h : (L2289Cq i).toQ - (L2289Lo i).toQ ≤ (L2289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2289Hwhi : ∀ i, ((L2289Hi i).toQ : ℝ) - ((L2289Cq i).toQ : ℝ) ≤ ((L2289Wq i).toQ : ℝ) := by
  intro i
  have h : (L2289Hi i).toQ - (L2289Cq i).toQ ≤ (L2289Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2289Ctx : NLCtx L2289Cert :=
  mkCtx L2289Cert L2289Hlo L2289Hhi L2289Hwlo L2289Hwhi

/-- **The packed terminal accepts `L2289`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2289Term : pCheckTerm L2289W L2289Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2289TermPos : ∀ x ∈ L2289Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2289Ctx) L2289W_le L2289W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2289Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2289Shape pshapes_len)
    L2289Shape hpos hfoldPS L2289Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2289Bank {x : Fin 6 → ℝ} (hx : x ∈ L2289Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2289TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2290 -/

def L2290Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2290Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2290Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L2290Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2290Cert : NLICert6 := mkRad2Cert L2290Lo L2290Hi L2290Cq L2290Wq

def L2290W : Fin 6 → PInt := rad2W L2290Cert

theorem L2290W_le : ∀ i, (L2290Cert.wq i).toQ ≤ (L2290W i).toQ := rad2W_le _

theorem L2290W_nonneg : ∀ i, 0 ≤ (L2290Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2290Wq i).toQ := by fin_cases i <;> norm_num [L2290Wq, QR.toQ]
  exact h

theorem L2290Shape : L2290Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2290Hlo : ∀ i, ((L2290Lo i).toQ : ℝ) ≤ ((L2290Cq i).toQ : ℝ) := by
  intro i
  have h : (L2290Lo i).toQ ≤ (L2290Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2290Hhi : ∀ i, ((L2290Cq i).toQ : ℝ) ≤ ((L2290Hi i).toQ : ℝ) := by
  intro i
  have h : (L2290Cq i).toQ ≤ (L2290Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2290Hwlo : ∀ i, ((L2290Cq i).toQ : ℝ) - ((L2290Lo i).toQ : ℝ) ≤ ((L2290Wq i).toQ : ℝ) := by
  intro i
  have h : (L2290Cq i).toQ - (L2290Lo i).toQ ≤ (L2290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2290Hwhi : ∀ i, ((L2290Hi i).toQ : ℝ) - ((L2290Cq i).toQ : ℝ) ≤ ((L2290Wq i).toQ : ℝ) := by
  intro i
  have h : (L2290Hi i).toQ - (L2290Cq i).toQ ≤ (L2290Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2290Ctx : NLCtx L2290Cert :=
  mkCtx L2290Cert L2290Hlo L2290Hhi L2290Hwlo L2290Hwhi

/-- **The packed terminal accepts `L2290`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2290Term : pCheckTerm L2290W L2290Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2290TermPos : ∀ x ∈ L2290Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2290Ctx) L2290W_le L2290W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2290Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2290Shape pshapes_len)
    L2290Shape hpos hfoldPS L2290Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2290Bank {x : Fin 6 → ℝ} (hx : x ∈ L2290Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2290TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2291 -/

def L2291Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2291Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2291Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L2291Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2291Cert : NLICert6 := mkRad2Cert L2291Lo L2291Hi L2291Cq L2291Wq

def L2291W : Fin 6 → PInt := rad2W L2291Cert

theorem L2291W_le : ∀ i, (L2291Cert.wq i).toQ ≤ (L2291W i).toQ := rad2W_le _

theorem L2291W_nonneg : ∀ i, 0 ≤ (L2291Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2291Wq i).toQ := by fin_cases i <;> norm_num [L2291Wq, QR.toQ]
  exact h

theorem L2291Shape : L2291Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2291Hlo : ∀ i, ((L2291Lo i).toQ : ℝ) ≤ ((L2291Cq i).toQ : ℝ) := by
  intro i
  have h : (L2291Lo i).toQ ≤ (L2291Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2291Hhi : ∀ i, ((L2291Cq i).toQ : ℝ) ≤ ((L2291Hi i).toQ : ℝ) := by
  intro i
  have h : (L2291Cq i).toQ ≤ (L2291Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2291Hwlo : ∀ i, ((L2291Cq i).toQ : ℝ) - ((L2291Lo i).toQ : ℝ) ≤ ((L2291Wq i).toQ : ℝ) := by
  intro i
  have h : (L2291Cq i).toQ - (L2291Lo i).toQ ≤ (L2291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2291Hwhi : ∀ i, ((L2291Hi i).toQ : ℝ) - ((L2291Cq i).toQ : ℝ) ≤ ((L2291Wq i).toQ : ℝ) := by
  intro i
  have h : (L2291Hi i).toQ - (L2291Cq i).toQ ≤ (L2291Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2291Ctx : NLCtx L2291Cert :=
  mkCtx L2291Cert L2291Hlo L2291Hhi L2291Hwlo L2291Hwhi

/-- **The packed terminal accepts `L2291`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2291Term : pCheckTerm L2291W L2291Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2291TermPos : ∀ x ∈ L2291Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2291Ctx) L2291W_le L2291W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2291Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2291Shape pshapes_len)
    L2291Shape hpos hfoldPS L2291Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2291Bank {x : Fin 6 → ℝ} (hx : x ∈ L2291Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2291TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2292 -/

def L2292Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2292Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2292Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2292Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2292Cert : NLICert6 := mkRad2Cert L2292Lo L2292Hi L2292Cq L2292Wq

def L2292W : Fin 6 → PInt := rad2W L2292Cert

theorem L2292W_le : ∀ i, (L2292Cert.wq i).toQ ≤ (L2292W i).toQ := rad2W_le _

theorem L2292W_nonneg : ∀ i, 0 ≤ (L2292Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2292Wq i).toQ := by fin_cases i <;> norm_num [L2292Wq, QR.toQ]
  exact h

theorem L2292Shape : L2292Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2292Hlo : ∀ i, ((L2292Lo i).toQ : ℝ) ≤ ((L2292Cq i).toQ : ℝ) := by
  intro i
  have h : (L2292Lo i).toQ ≤ (L2292Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2292Hhi : ∀ i, ((L2292Cq i).toQ : ℝ) ≤ ((L2292Hi i).toQ : ℝ) := by
  intro i
  have h : (L2292Cq i).toQ ≤ (L2292Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2292Hwlo : ∀ i, ((L2292Cq i).toQ : ℝ) - ((L2292Lo i).toQ : ℝ) ≤ ((L2292Wq i).toQ : ℝ) := by
  intro i
  have h : (L2292Cq i).toQ - (L2292Lo i).toQ ≤ (L2292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2292Hwhi : ∀ i, ((L2292Hi i).toQ : ℝ) - ((L2292Cq i).toQ : ℝ) ≤ ((L2292Wq i).toQ : ℝ) := by
  intro i
  have h : (L2292Hi i).toQ - (L2292Cq i).toQ ≤ (L2292Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2292Ctx : NLCtx L2292Cert :=
  mkCtx L2292Cert L2292Hlo L2292Hhi L2292Hwlo L2292Hwhi

/-- **The packed terminal accepts `L2292`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2292Term : pCheckTerm L2292W L2292Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2292TermPos : ∀ x ∈ L2292Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2292Ctx) L2292W_le L2292W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2292Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2292Shape pshapes_len)
    L2292Shape hpos hfoldPS L2292Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2292Bank {x : Fin 6 → ℝ} (hx : x ∈ L2292Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2292TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2293 -/

def L2293Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2293Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2293Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2293Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2293Cert : NLICert6 := mkRad2Cert L2293Lo L2293Hi L2293Cq L2293Wq

def L2293W : Fin 6 → PInt := rad2W L2293Cert

theorem L2293W_le : ∀ i, (L2293Cert.wq i).toQ ≤ (L2293W i).toQ := rad2W_le _

theorem L2293W_nonneg : ∀ i, 0 ≤ (L2293Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2293Wq i).toQ := by fin_cases i <;> norm_num [L2293Wq, QR.toQ]
  exact h

theorem L2293Shape : L2293Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2293Hlo : ∀ i, ((L2293Lo i).toQ : ℝ) ≤ ((L2293Cq i).toQ : ℝ) := by
  intro i
  have h : (L2293Lo i).toQ ≤ (L2293Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2293Hhi : ∀ i, ((L2293Cq i).toQ : ℝ) ≤ ((L2293Hi i).toQ : ℝ) := by
  intro i
  have h : (L2293Cq i).toQ ≤ (L2293Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2293Hwlo : ∀ i, ((L2293Cq i).toQ : ℝ) - ((L2293Lo i).toQ : ℝ) ≤ ((L2293Wq i).toQ : ℝ) := by
  intro i
  have h : (L2293Cq i).toQ - (L2293Lo i).toQ ≤ (L2293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2293Hwhi : ∀ i, ((L2293Hi i).toQ : ℝ) - ((L2293Cq i).toQ : ℝ) ≤ ((L2293Wq i).toQ : ℝ) := by
  intro i
  have h : (L2293Hi i).toQ - (L2293Cq i).toQ ≤ (L2293Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2293Ctx : NLCtx L2293Cert :=
  mkCtx L2293Cert L2293Hlo L2293Hhi L2293Hwlo L2293Hwhi

/-- **The packed terminal accepts `L2293`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2293Term : pCheckTerm L2293W L2293Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2293TermPos : ∀ x ∈ L2293Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2293Ctx) L2293W_le L2293W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2293Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2293Shape pshapes_len)
    L2293Shape hpos hfoldPS L2293Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2293Bank {x : Fin 6 → ℝ} (hx : x ∈ L2293Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2293TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2294 -/

def L2294Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2294Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2294Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2294Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2294Cert : NLICert6 := mkRad2Cert L2294Lo L2294Hi L2294Cq L2294Wq

def L2294W : Fin 6 → PInt := rad2W L2294Cert

theorem L2294W_le : ∀ i, (L2294Cert.wq i).toQ ≤ (L2294W i).toQ := rad2W_le _

theorem L2294W_nonneg : ∀ i, 0 ≤ (L2294Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2294Wq i).toQ := by fin_cases i <;> norm_num [L2294Wq, QR.toQ]
  exact h

theorem L2294Shape : L2294Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2294Hlo : ∀ i, ((L2294Lo i).toQ : ℝ) ≤ ((L2294Cq i).toQ : ℝ) := by
  intro i
  have h : (L2294Lo i).toQ ≤ (L2294Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2294Hhi : ∀ i, ((L2294Cq i).toQ : ℝ) ≤ ((L2294Hi i).toQ : ℝ) := by
  intro i
  have h : (L2294Cq i).toQ ≤ (L2294Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2294Hwlo : ∀ i, ((L2294Cq i).toQ : ℝ) - ((L2294Lo i).toQ : ℝ) ≤ ((L2294Wq i).toQ : ℝ) := by
  intro i
  have h : (L2294Cq i).toQ - (L2294Lo i).toQ ≤ (L2294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2294Hwhi : ∀ i, ((L2294Hi i).toQ : ℝ) - ((L2294Cq i).toQ : ℝ) ≤ ((L2294Wq i).toQ : ℝ) := by
  intro i
  have h : (L2294Hi i).toQ - (L2294Cq i).toQ ≤ (L2294Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2294Ctx : NLCtx L2294Cert :=
  mkCtx L2294Cert L2294Hlo L2294Hhi L2294Hwlo L2294Hwhi

/-- **The packed terminal accepts `L2294`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2294Term : pCheckTerm L2294W L2294Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2294TermPos : ∀ x ∈ L2294Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2294Ctx) L2294W_le L2294W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2294Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2294Shape pshapes_len)
    L2294Shape hpos hfoldPS L2294Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2294Bank {x : Fin 6 → ℝ} (hx : x ∈ L2294Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2294TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2295 -/

def L2295Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2295Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2295Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2295Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2295Cert : NLICert6 := mkRad2Cert L2295Lo L2295Hi L2295Cq L2295Wq

def L2295W : Fin 6 → PInt := rad2W L2295Cert

theorem L2295W_le : ∀ i, (L2295Cert.wq i).toQ ≤ (L2295W i).toQ := rad2W_le _

theorem L2295W_nonneg : ∀ i, 0 ≤ (L2295Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2295Wq i).toQ := by fin_cases i <;> norm_num [L2295Wq, QR.toQ]
  exact h

theorem L2295Shape : L2295Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2295Hlo : ∀ i, ((L2295Lo i).toQ : ℝ) ≤ ((L2295Cq i).toQ : ℝ) := by
  intro i
  have h : (L2295Lo i).toQ ≤ (L2295Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2295Hhi : ∀ i, ((L2295Cq i).toQ : ℝ) ≤ ((L2295Hi i).toQ : ℝ) := by
  intro i
  have h : (L2295Cq i).toQ ≤ (L2295Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2295Hwlo : ∀ i, ((L2295Cq i).toQ : ℝ) - ((L2295Lo i).toQ : ℝ) ≤ ((L2295Wq i).toQ : ℝ) := by
  intro i
  have h : (L2295Cq i).toQ - (L2295Lo i).toQ ≤ (L2295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2295Hwhi : ∀ i, ((L2295Hi i).toQ : ℝ) - ((L2295Cq i).toQ : ℝ) ≤ ((L2295Wq i).toQ : ℝ) := by
  intro i
  have h : (L2295Hi i).toQ - (L2295Cq i).toQ ≤ (L2295Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2295Ctx : NLCtx L2295Cert :=
  mkCtx L2295Cert L2295Hlo L2295Hhi L2295Hwlo L2295Hwhi

/-- **The packed terminal accepts `L2295`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2295Term : pCheckTerm L2295W L2295Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2295TermPos : ∀ x ∈ L2295Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2295Ctx) L2295W_le L2295W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2295Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2295Shape pshapes_len)
    L2295Shape hpos hfoldPS L2295Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2295Bank {x : Fin 6 → ℝ} (hx : x ∈ L2295Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2295TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2296 -/

def L2296Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2296Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2296Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L2296Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2296Cert : NLICert6 := mkRad2Cert L2296Lo L2296Hi L2296Cq L2296Wq

def L2296W : Fin 6 → PInt := rad2W L2296Cert

theorem L2296W_le : ∀ i, (L2296Cert.wq i).toQ ≤ (L2296W i).toQ := rad2W_le _

theorem L2296W_nonneg : ∀ i, 0 ≤ (L2296Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2296Wq i).toQ := by fin_cases i <;> norm_num [L2296Wq, QR.toQ]
  exact h

theorem L2296Shape : L2296Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2296Hlo : ∀ i, ((L2296Lo i).toQ : ℝ) ≤ ((L2296Cq i).toQ : ℝ) := by
  intro i
  have h : (L2296Lo i).toQ ≤ (L2296Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2296Hhi : ∀ i, ((L2296Cq i).toQ : ℝ) ≤ ((L2296Hi i).toQ : ℝ) := by
  intro i
  have h : (L2296Cq i).toQ ≤ (L2296Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2296Hwlo : ∀ i, ((L2296Cq i).toQ : ℝ) - ((L2296Lo i).toQ : ℝ) ≤ ((L2296Wq i).toQ : ℝ) := by
  intro i
  have h : (L2296Cq i).toQ - (L2296Lo i).toQ ≤ (L2296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2296Hwhi : ∀ i, ((L2296Hi i).toQ : ℝ) - ((L2296Cq i).toQ : ℝ) ≤ ((L2296Wq i).toQ : ℝ) := by
  intro i
  have h : (L2296Hi i).toQ - (L2296Cq i).toQ ≤ (L2296Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2296Ctx : NLCtx L2296Cert :=
  mkCtx L2296Cert L2296Hlo L2296Hhi L2296Hwlo L2296Hwhi

/-- **The packed terminal accepts `L2296`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2296Term : pCheckTerm L2296W L2296Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2296TermPos : ∀ x ∈ L2296Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2296Ctx) L2296W_le L2296W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2296Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2296Shape pshapes_len)
    L2296Shape hpos hfoldPS L2296Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2296Bank {x : Fin 6 → ℝ} (hx : x ∈ L2296Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2296TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2297 -/

def L2297Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2297Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2297Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L2297Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2297Cert : NLICert6 := mkRad2Cert L2297Lo L2297Hi L2297Cq L2297Wq

def L2297W : Fin 6 → PInt := rad2W L2297Cert

theorem L2297W_le : ∀ i, (L2297Cert.wq i).toQ ≤ (L2297W i).toQ := rad2W_le _

theorem L2297W_nonneg : ∀ i, 0 ≤ (L2297Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2297Wq i).toQ := by fin_cases i <;> norm_num [L2297Wq, QR.toQ]
  exact h

theorem L2297Shape : L2297Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2297Hlo : ∀ i, ((L2297Lo i).toQ : ℝ) ≤ ((L2297Cq i).toQ : ℝ) := by
  intro i
  have h : (L2297Lo i).toQ ≤ (L2297Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2297Hhi : ∀ i, ((L2297Cq i).toQ : ℝ) ≤ ((L2297Hi i).toQ : ℝ) := by
  intro i
  have h : (L2297Cq i).toQ ≤ (L2297Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2297Hwlo : ∀ i, ((L2297Cq i).toQ : ℝ) - ((L2297Lo i).toQ : ℝ) ≤ ((L2297Wq i).toQ : ℝ) := by
  intro i
  have h : (L2297Cq i).toQ - (L2297Lo i).toQ ≤ (L2297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2297Hwhi : ∀ i, ((L2297Hi i).toQ : ℝ) - ((L2297Cq i).toQ : ℝ) ≤ ((L2297Wq i).toQ : ℝ) := by
  intro i
  have h : (L2297Hi i).toQ - (L2297Cq i).toQ ≤ (L2297Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2297Ctx : NLCtx L2297Cert :=
  mkCtx L2297Cert L2297Hlo L2297Hhi L2297Hwlo L2297Hwhi

/-- **The packed terminal accepts `L2297`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2297Term : pCheckTerm L2297W L2297Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2297TermPos : ∀ x ∈ L2297Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2297Ctx) L2297W_le L2297W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2297Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2297Shape pshapes_len)
    L2297Shape hpos hfoldPS L2297Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2297Bank {x : Fin 6 → ℝ} (hx : x ∈ L2297Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2297TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2298 -/

def L2298Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2298Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2298Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2298Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2298Cert : NLICert6 := mkRad2Cert L2298Lo L2298Hi L2298Cq L2298Wq

def L2298W : Fin 6 → PInt := rad2W L2298Cert

theorem L2298W_le : ∀ i, (L2298Cert.wq i).toQ ≤ (L2298W i).toQ := rad2W_le _

theorem L2298W_nonneg : ∀ i, 0 ≤ (L2298Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2298Wq i).toQ := by fin_cases i <;> norm_num [L2298Wq, QR.toQ]
  exact h

theorem L2298Shape : L2298Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2298Hlo : ∀ i, ((L2298Lo i).toQ : ℝ) ≤ ((L2298Cq i).toQ : ℝ) := by
  intro i
  have h : (L2298Lo i).toQ ≤ (L2298Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2298Hhi : ∀ i, ((L2298Cq i).toQ : ℝ) ≤ ((L2298Hi i).toQ : ℝ) := by
  intro i
  have h : (L2298Cq i).toQ ≤ (L2298Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2298Hwlo : ∀ i, ((L2298Cq i).toQ : ℝ) - ((L2298Lo i).toQ : ℝ) ≤ ((L2298Wq i).toQ : ℝ) := by
  intro i
  have h : (L2298Cq i).toQ - (L2298Lo i).toQ ≤ (L2298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2298Hwhi : ∀ i, ((L2298Hi i).toQ : ℝ) - ((L2298Cq i).toQ : ℝ) ≤ ((L2298Wq i).toQ : ℝ) := by
  intro i
  have h : (L2298Hi i).toQ - (L2298Cq i).toQ ≤ (L2298Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2298Ctx : NLCtx L2298Cert :=
  mkCtx L2298Cert L2298Hlo L2298Hhi L2298Hwlo L2298Hwhi

/-- **The packed terminal accepts `L2298`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2298Term : pCheckTerm L2298W L2298Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2298TermPos : ∀ x ∈ L2298Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2298Ctx) L2298W_le L2298W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2298Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2298Shape pshapes_len)
    L2298Shape hpos hfoldPS L2298Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2298Bank {x : Fin 6 → ℝ} (hx : x ∈ L2298Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2298TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2299 -/

def L2299Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2299Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2299Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2299Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2299Cert : NLICert6 := mkRad2Cert L2299Lo L2299Hi L2299Cq L2299Wq

def L2299W : Fin 6 → PInt := rad2W L2299Cert

theorem L2299W_le : ∀ i, (L2299Cert.wq i).toQ ≤ (L2299W i).toQ := rad2W_le _

theorem L2299W_nonneg : ∀ i, 0 ≤ (L2299Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2299Wq i).toQ := by fin_cases i <;> norm_num [L2299Wq, QR.toQ]
  exact h

theorem L2299Shape : L2299Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2299Hlo : ∀ i, ((L2299Lo i).toQ : ℝ) ≤ ((L2299Cq i).toQ : ℝ) := by
  intro i
  have h : (L2299Lo i).toQ ≤ (L2299Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2299Hhi : ∀ i, ((L2299Cq i).toQ : ℝ) ≤ ((L2299Hi i).toQ : ℝ) := by
  intro i
  have h : (L2299Cq i).toQ ≤ (L2299Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2299Hwlo : ∀ i, ((L2299Cq i).toQ : ℝ) - ((L2299Lo i).toQ : ℝ) ≤ ((L2299Wq i).toQ : ℝ) := by
  intro i
  have h : (L2299Cq i).toQ - (L2299Lo i).toQ ≤ (L2299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2299Hwhi : ∀ i, ((L2299Hi i).toQ : ℝ) - ((L2299Cq i).toQ : ℝ) ≤ ((L2299Wq i).toQ : ℝ) := by
  intro i
  have h : (L2299Hi i).toQ - (L2299Cq i).toQ ≤ (L2299Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2299Ctx : NLCtx L2299Cert :=
  mkCtx L2299Cert L2299Hlo L2299Hhi L2299Hwlo L2299Hwhi

/-- **The packed terminal accepts `L2299`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2299Term : pCheckTerm L2299W L2299Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2299TermPos : ∀ x ∈ L2299Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2299Ctx) L2299W_le L2299W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2299Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2299Shape pshapes_len)
    L2299Shape hpos hfoldPS L2299Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2299Bank {x : Fin 6 → ℝ} (hx : x ∈ L2299Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2299TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2300 -/

def L2300Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2300Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2300Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L2300Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2300Cert : NLICert6 := mkRad2Cert L2300Lo L2300Hi L2300Cq L2300Wq

def L2300W : Fin 6 → PInt := rad2W L2300Cert

theorem L2300W_le : ∀ i, (L2300Cert.wq i).toQ ≤ (L2300W i).toQ := rad2W_le _

theorem L2300W_nonneg : ∀ i, 0 ≤ (L2300Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2300Wq i).toQ := by fin_cases i <;> norm_num [L2300Wq, QR.toQ]
  exact h

theorem L2300Shape : L2300Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2300Hlo : ∀ i, ((L2300Lo i).toQ : ℝ) ≤ ((L2300Cq i).toQ : ℝ) := by
  intro i
  have h : (L2300Lo i).toQ ≤ (L2300Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2300Hhi : ∀ i, ((L2300Cq i).toQ : ℝ) ≤ ((L2300Hi i).toQ : ℝ) := by
  intro i
  have h : (L2300Cq i).toQ ≤ (L2300Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2300Hwlo : ∀ i, ((L2300Cq i).toQ : ℝ) - ((L2300Lo i).toQ : ℝ) ≤ ((L2300Wq i).toQ : ℝ) := by
  intro i
  have h : (L2300Cq i).toQ - (L2300Lo i).toQ ≤ (L2300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2300Hwhi : ∀ i, ((L2300Hi i).toQ : ℝ) - ((L2300Cq i).toQ : ℝ) ≤ ((L2300Wq i).toQ : ℝ) := by
  intro i
  have h : (L2300Hi i).toQ - (L2300Cq i).toQ ≤ (L2300Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2300Ctx : NLCtx L2300Cert :=
  mkCtx L2300Cert L2300Hlo L2300Hhi L2300Hwlo L2300Hwhi

/-- **The packed terminal accepts `L2300`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2300Term : pCheckTerm L2300W L2300Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2300TermPos : ∀ x ∈ L2300Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2300Ctx) L2300W_le L2300W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2300Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2300Shape pshapes_len)
    L2300Shape hpos hfoldPS L2300Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2300Bank {x : Fin 6 → ℝ} (hx : x ∈ L2300Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2300TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2301 -/

def L2301Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2301Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2301Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L2301Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2301Cert : NLICert6 := mkRad2Cert L2301Lo L2301Hi L2301Cq L2301Wq

def L2301W : Fin 6 → PInt := rad2W L2301Cert

theorem L2301W_le : ∀ i, (L2301Cert.wq i).toQ ≤ (L2301W i).toQ := rad2W_le _

theorem L2301W_nonneg : ∀ i, 0 ≤ (L2301Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2301Wq i).toQ := by fin_cases i <;> norm_num [L2301Wq, QR.toQ]
  exact h

theorem L2301Shape : L2301Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2301Hlo : ∀ i, ((L2301Lo i).toQ : ℝ) ≤ ((L2301Cq i).toQ : ℝ) := by
  intro i
  have h : (L2301Lo i).toQ ≤ (L2301Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2301Hhi : ∀ i, ((L2301Cq i).toQ : ℝ) ≤ ((L2301Hi i).toQ : ℝ) := by
  intro i
  have h : (L2301Cq i).toQ ≤ (L2301Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2301Hwlo : ∀ i, ((L2301Cq i).toQ : ℝ) - ((L2301Lo i).toQ : ℝ) ≤ ((L2301Wq i).toQ : ℝ) := by
  intro i
  have h : (L2301Cq i).toQ - (L2301Lo i).toQ ≤ (L2301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2301Hwhi : ∀ i, ((L2301Hi i).toQ : ℝ) - ((L2301Cq i).toQ : ℝ) ≤ ((L2301Wq i).toQ : ℝ) := by
  intro i
  have h : (L2301Hi i).toQ - (L2301Cq i).toQ ≤ (L2301Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2301Ctx : NLCtx L2301Cert :=
  mkCtx L2301Cert L2301Hlo L2301Hhi L2301Hwlo L2301Hwhi

/-- **The packed terminal accepts `L2301`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2301Term : pCheckTerm L2301W L2301Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2301TermPos : ∀ x ∈ L2301Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2301Ctx) L2301W_le L2301W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2301Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2301Shape pshapes_len)
    L2301Shape hpos hfoldPS L2301Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2301Bank {x : Fin 6 → ℝ} (hx : x ∈ L2301Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2301TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2302 -/

def L2302Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2302Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L2302Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(42897 : Int), 19999⟩]
def L2302Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2302Cert : NLICert6 := mkRad2Cert L2302Lo L2302Hi L2302Cq L2302Wq

def L2302W : Fin 6 → PInt := rad2W L2302Cert

theorem L2302W_le : ∀ i, (L2302Cert.wq i).toQ ≤ (L2302W i).toQ := rad2W_le _

theorem L2302W_nonneg : ∀ i, 0 ≤ (L2302Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2302Wq i).toQ := by fin_cases i <;> norm_num [L2302Wq, QR.toQ]
  exact h

theorem L2302Shape : L2302Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2302Hlo : ∀ i, ((L2302Lo i).toQ : ℝ) ≤ ((L2302Cq i).toQ : ℝ) := by
  intro i
  have h : (L2302Lo i).toQ ≤ (L2302Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2302Hhi : ∀ i, ((L2302Cq i).toQ : ℝ) ≤ ((L2302Hi i).toQ : ℝ) := by
  intro i
  have h : (L2302Cq i).toQ ≤ (L2302Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2302Hwlo : ∀ i, ((L2302Cq i).toQ : ℝ) - ((L2302Lo i).toQ : ℝ) ≤ ((L2302Wq i).toQ : ℝ) := by
  intro i
  have h : (L2302Cq i).toQ - (L2302Lo i).toQ ≤ (L2302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2302Hwhi : ∀ i, ((L2302Hi i).toQ : ℝ) - ((L2302Cq i).toQ : ℝ) ≤ ((L2302Wq i).toQ : ℝ) := by
  intro i
  have h : (L2302Hi i).toQ - (L2302Cq i).toQ ≤ (L2302Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2302Ctx : NLCtx L2302Cert :=
  mkCtx L2302Cert L2302Hlo L2302Hhi L2302Hwlo L2302Hwhi

/-- **The packed terminal accepts `L2302`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2302Term : pCheckTerm L2302W L2302Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2302TermPos : ∀ x ∈ L2302Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2302Ctx) L2302W_le L2302W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2302Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2302Shape pshapes_len)
    L2302Shape hpos hfoldPS L2302Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2302Bank {x : Fin 6 → ℝ} (hx : x ∈ L2302Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2302TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2303 -/

def L2303Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2303Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L2303Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(220279 : Int), 99999⟩]
def L2303Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2303Cert : NLICert6 := mkRad2Cert L2303Lo L2303Hi L2303Cq L2303Wq

def L2303W : Fin 6 → PInt := rad2W L2303Cert

theorem L2303W_le : ∀ i, (L2303Cert.wq i).toQ ≤ (L2303W i).toQ := rad2W_le _

theorem L2303W_nonneg : ∀ i, 0 ≤ (L2303Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2303Wq i).toQ := by fin_cases i <;> norm_num [L2303Wq, QR.toQ]
  exact h

theorem L2303Shape : L2303Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2303Hlo : ∀ i, ((L2303Lo i).toQ : ℝ) ≤ ((L2303Cq i).toQ : ℝ) := by
  intro i
  have h : (L2303Lo i).toQ ≤ (L2303Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2303Hhi : ∀ i, ((L2303Cq i).toQ : ℝ) ≤ ((L2303Hi i).toQ : ℝ) := by
  intro i
  have h : (L2303Cq i).toQ ≤ (L2303Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2303Hwlo : ∀ i, ((L2303Cq i).toQ : ℝ) - ((L2303Lo i).toQ : ℝ) ≤ ((L2303Wq i).toQ : ℝ) := by
  intro i
  have h : (L2303Cq i).toQ - (L2303Lo i).toQ ≤ (L2303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2303Hwhi : ∀ i, ((L2303Hi i).toQ : ℝ) - ((L2303Cq i).toQ : ℝ) ≤ ((L2303Wq i).toQ : ℝ) := by
  intro i
  have h : (L2303Hi i).toQ - (L2303Cq i).toQ ≤ (L2303Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2303Ctx : NLCtx L2303Cert :=
  mkCtx L2303Cert L2303Hlo L2303Hhi L2303Hwlo L2303Hwhi

/-- **The packed terminal accepts `L2303`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2303Term : pCheckTerm L2303W L2303Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2303TermPos : ∀ x ∈ L2303Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2303Ctx) L2303W_le L2303W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2303Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2303Shape pshapes_len)
    L2303Shape hpos hfoldPS L2303Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2303Bank {x : Fin 6 → ℝ} (hx : x ∈ L2303Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2303TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
