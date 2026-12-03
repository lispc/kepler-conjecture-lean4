/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_146 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2336 -/

def L2336Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2336Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2336Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2336Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2336Cert : NLICert6 := mkRad2Cert L2336Lo L2336Hi L2336Cq L2336Wq

def L2336W : Fin 6 → PInt := rad2W L2336Cert

theorem L2336W_le : ∀ i, (L2336Cert.wq i).toQ ≤ (L2336W i).toQ := rad2W_le _

theorem L2336W_nonneg : ∀ i, 0 ≤ (L2336Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2336Wq i).toQ := by fin_cases i <;> norm_num [L2336Wq, QR.toQ]
  exact h

theorem L2336Shape : L2336Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2336Hlo : ∀ i, ((L2336Lo i).toQ : ℝ) ≤ ((L2336Cq i).toQ : ℝ) := by
  intro i
  have h : (L2336Lo i).toQ ≤ (L2336Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2336Hhi : ∀ i, ((L2336Cq i).toQ : ℝ) ≤ ((L2336Hi i).toQ : ℝ) := by
  intro i
  have h : (L2336Cq i).toQ ≤ (L2336Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2336Hwlo : ∀ i, ((L2336Cq i).toQ : ℝ) - ((L2336Lo i).toQ : ℝ) ≤ ((L2336Wq i).toQ : ℝ) := by
  intro i
  have h : (L2336Cq i).toQ - (L2336Lo i).toQ ≤ (L2336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2336Hwhi : ∀ i, ((L2336Hi i).toQ : ℝ) - ((L2336Cq i).toQ : ℝ) ≤ ((L2336Wq i).toQ : ℝ) := by
  intro i
  have h : (L2336Hi i).toQ - (L2336Cq i).toQ ≤ (L2336Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2336Ctx : NLCtx L2336Cert :=
  mkCtx L2336Cert L2336Hlo L2336Hhi L2336Hwlo L2336Hwhi

/-- **The packed terminal accepts `L2336`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2336Term : pCheckTerm L2336W L2336Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2336TermPos : ∀ x ∈ L2336Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2336Ctx) L2336W_le L2336W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2336Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2336Shape pshapes_len)
    L2336Shape hpos hfoldPS L2336Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2336Bank {x : Fin 6 → ℝ} (hx : x ∈ L2336Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2336TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2337 -/

def L2337Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2337Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2337Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2337Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2337Cert : NLICert6 := mkRad2Cert L2337Lo L2337Hi L2337Cq L2337Wq

def L2337W : Fin 6 → PInt := rad2W L2337Cert

theorem L2337W_le : ∀ i, (L2337Cert.wq i).toQ ≤ (L2337W i).toQ := rad2W_le _

theorem L2337W_nonneg : ∀ i, 0 ≤ (L2337Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2337Wq i).toQ := by fin_cases i <;> norm_num [L2337Wq, QR.toQ]
  exact h

theorem L2337Shape : L2337Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2337Hlo : ∀ i, ((L2337Lo i).toQ : ℝ) ≤ ((L2337Cq i).toQ : ℝ) := by
  intro i
  have h : (L2337Lo i).toQ ≤ (L2337Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2337Hhi : ∀ i, ((L2337Cq i).toQ : ℝ) ≤ ((L2337Hi i).toQ : ℝ) := by
  intro i
  have h : (L2337Cq i).toQ ≤ (L2337Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2337Hwlo : ∀ i, ((L2337Cq i).toQ : ℝ) - ((L2337Lo i).toQ : ℝ) ≤ ((L2337Wq i).toQ : ℝ) := by
  intro i
  have h : (L2337Cq i).toQ - (L2337Lo i).toQ ≤ (L2337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2337Hwhi : ∀ i, ((L2337Hi i).toQ : ℝ) - ((L2337Cq i).toQ : ℝ) ≤ ((L2337Wq i).toQ : ℝ) := by
  intro i
  have h : (L2337Hi i).toQ - (L2337Cq i).toQ ≤ (L2337Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2337Ctx : NLCtx L2337Cert :=
  mkCtx L2337Cert L2337Hlo L2337Hhi L2337Hwlo L2337Hwhi

/-- **The packed terminal accepts `L2337`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2337Term : pCheckTerm L2337W L2337Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2337TermPos : ∀ x ∈ L2337Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2337Ctx) L2337W_le L2337W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2337Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2337Shape pshapes_len)
    L2337Shape hpos hfoldPS L2337Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2337Bank {x : Fin 6 → ℝ} (hx : x ∈ L2337Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2337TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2338 -/

def L2338Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2338Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2338Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2338Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2338Cert : NLICert6 := mkRad2Cert L2338Lo L2338Hi L2338Cq L2338Wq

def L2338W : Fin 6 → PInt := rad2W L2338Cert

theorem L2338W_le : ∀ i, (L2338Cert.wq i).toQ ≤ (L2338W i).toQ := rad2W_le _

theorem L2338W_nonneg : ∀ i, 0 ≤ (L2338Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2338Wq i).toQ := by fin_cases i <;> norm_num [L2338Wq, QR.toQ]
  exact h

theorem L2338Shape : L2338Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2338Hlo : ∀ i, ((L2338Lo i).toQ : ℝ) ≤ ((L2338Cq i).toQ : ℝ) := by
  intro i
  have h : (L2338Lo i).toQ ≤ (L2338Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2338Hhi : ∀ i, ((L2338Cq i).toQ : ℝ) ≤ ((L2338Hi i).toQ : ℝ) := by
  intro i
  have h : (L2338Cq i).toQ ≤ (L2338Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2338Hwlo : ∀ i, ((L2338Cq i).toQ : ℝ) - ((L2338Lo i).toQ : ℝ) ≤ ((L2338Wq i).toQ : ℝ) := by
  intro i
  have h : (L2338Cq i).toQ - (L2338Lo i).toQ ≤ (L2338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2338Hwhi : ∀ i, ((L2338Hi i).toQ : ℝ) - ((L2338Cq i).toQ : ℝ) ≤ ((L2338Wq i).toQ : ℝ) := by
  intro i
  have h : (L2338Hi i).toQ - (L2338Cq i).toQ ≤ (L2338Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2338Ctx : NLCtx L2338Cert :=
  mkCtx L2338Cert L2338Hlo L2338Hhi L2338Hwlo L2338Hwhi

/-- **The packed terminal accepts `L2338`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2338Term : pCheckTerm L2338W L2338Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2338TermPos : ∀ x ∈ L2338Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2338Ctx) L2338W_le L2338W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2338Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2338Shape pshapes_len)
    L2338Shape hpos hfoldPS L2338Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2338Bank {x : Fin 6 → ℝ} (hx : x ∈ L2338Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2338TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2339 -/

def L2339Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2339Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2339Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2339Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2339Cert : NLICert6 := mkRad2Cert L2339Lo L2339Hi L2339Cq L2339Wq

def L2339W : Fin 6 → PInt := rad2W L2339Cert

theorem L2339W_le : ∀ i, (L2339Cert.wq i).toQ ≤ (L2339W i).toQ := rad2W_le _

theorem L2339W_nonneg : ∀ i, 0 ≤ (L2339Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2339Wq i).toQ := by fin_cases i <;> norm_num [L2339Wq, QR.toQ]
  exact h

theorem L2339Shape : L2339Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2339Hlo : ∀ i, ((L2339Lo i).toQ : ℝ) ≤ ((L2339Cq i).toQ : ℝ) := by
  intro i
  have h : (L2339Lo i).toQ ≤ (L2339Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2339Hhi : ∀ i, ((L2339Cq i).toQ : ℝ) ≤ ((L2339Hi i).toQ : ℝ) := by
  intro i
  have h : (L2339Cq i).toQ ≤ (L2339Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2339Hwlo : ∀ i, ((L2339Cq i).toQ : ℝ) - ((L2339Lo i).toQ : ℝ) ≤ ((L2339Wq i).toQ : ℝ) := by
  intro i
  have h : (L2339Cq i).toQ - (L2339Lo i).toQ ≤ (L2339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2339Hwhi : ∀ i, ((L2339Hi i).toQ : ℝ) - ((L2339Cq i).toQ : ℝ) ≤ ((L2339Wq i).toQ : ℝ) := by
  intro i
  have h : (L2339Hi i).toQ - (L2339Cq i).toQ ≤ (L2339Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2339Ctx : NLCtx L2339Cert :=
  mkCtx L2339Cert L2339Hlo L2339Hhi L2339Hwlo L2339Hwhi

/-- **The packed terminal accepts `L2339`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2339Term : pCheckTerm L2339W L2339Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2339TermPos : ∀ x ∈ L2339Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2339Ctx) L2339W_le L2339W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2339Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2339Shape pshapes_len)
    L2339Shape hpos hfoldPS L2339Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2339Bank {x : Fin 6 → ℝ} (hx : x ∈ L2339Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2339TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2340 -/

def L2340Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2340Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2340Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2340Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2340Cert : NLICert6 := mkRad2Cert L2340Lo L2340Hi L2340Cq L2340Wq

def L2340W : Fin 6 → PInt := rad2W L2340Cert

theorem L2340W_le : ∀ i, (L2340Cert.wq i).toQ ≤ (L2340W i).toQ := rad2W_le _

theorem L2340W_nonneg : ∀ i, 0 ≤ (L2340Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2340Wq i).toQ := by fin_cases i <;> norm_num [L2340Wq, QR.toQ]
  exact h

theorem L2340Shape : L2340Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2340Hlo : ∀ i, ((L2340Lo i).toQ : ℝ) ≤ ((L2340Cq i).toQ : ℝ) := by
  intro i
  have h : (L2340Lo i).toQ ≤ (L2340Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2340Hhi : ∀ i, ((L2340Cq i).toQ : ℝ) ≤ ((L2340Hi i).toQ : ℝ) := by
  intro i
  have h : (L2340Cq i).toQ ≤ (L2340Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2340Hwlo : ∀ i, ((L2340Cq i).toQ : ℝ) - ((L2340Lo i).toQ : ℝ) ≤ ((L2340Wq i).toQ : ℝ) := by
  intro i
  have h : (L2340Cq i).toQ - (L2340Lo i).toQ ≤ (L2340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2340Hwhi : ∀ i, ((L2340Hi i).toQ : ℝ) - ((L2340Cq i).toQ : ℝ) ≤ ((L2340Wq i).toQ : ℝ) := by
  intro i
  have h : (L2340Hi i).toQ - (L2340Cq i).toQ ≤ (L2340Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2340Ctx : NLCtx L2340Cert :=
  mkCtx L2340Cert L2340Hlo L2340Hhi L2340Hwlo L2340Hwhi

/-- **The packed terminal accepts `L2340`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2340Term : pCheckTerm L2340W L2340Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2340TermPos : ∀ x ∈ L2340Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2340Ctx) L2340W_le L2340W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2340Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2340Shape pshapes_len)
    L2340Shape hpos hfoldPS L2340Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2340Bank {x : Fin 6 → ℝ} (hx : x ∈ L2340Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2340TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2341 -/

def L2341Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2341Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2341Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2341Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2341Cert : NLICert6 := mkRad2Cert L2341Lo L2341Hi L2341Cq L2341Wq

def L2341W : Fin 6 → PInt := rad2W L2341Cert

theorem L2341W_le : ∀ i, (L2341Cert.wq i).toQ ≤ (L2341W i).toQ := rad2W_le _

theorem L2341W_nonneg : ∀ i, 0 ≤ (L2341Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2341Wq i).toQ := by fin_cases i <;> norm_num [L2341Wq, QR.toQ]
  exact h

theorem L2341Shape : L2341Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2341Hlo : ∀ i, ((L2341Lo i).toQ : ℝ) ≤ ((L2341Cq i).toQ : ℝ) := by
  intro i
  have h : (L2341Lo i).toQ ≤ (L2341Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2341Hhi : ∀ i, ((L2341Cq i).toQ : ℝ) ≤ ((L2341Hi i).toQ : ℝ) := by
  intro i
  have h : (L2341Cq i).toQ ≤ (L2341Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2341Hwlo : ∀ i, ((L2341Cq i).toQ : ℝ) - ((L2341Lo i).toQ : ℝ) ≤ ((L2341Wq i).toQ : ℝ) := by
  intro i
  have h : (L2341Cq i).toQ - (L2341Lo i).toQ ≤ (L2341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2341Hwhi : ∀ i, ((L2341Hi i).toQ : ℝ) - ((L2341Cq i).toQ : ℝ) ≤ ((L2341Wq i).toQ : ℝ) := by
  intro i
  have h : (L2341Hi i).toQ - (L2341Cq i).toQ ≤ (L2341Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2341Ctx : NLCtx L2341Cert :=
  mkCtx L2341Cert L2341Hlo L2341Hhi L2341Hwlo L2341Hwhi

/-- **The packed terminal accepts `L2341`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2341Term : pCheckTerm L2341W L2341Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2341TermPos : ∀ x ∈ L2341Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2341Ctx) L2341W_le L2341W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2341Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2341Shape pshapes_len)
    L2341Shape hpos hfoldPS L2341Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2341Bank {x : Fin 6 → ℝ} (hx : x ∈ L2341Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2341TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2342 -/

def L2342Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2342Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2342Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2342Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2342Cert : NLICert6 := mkRad2Cert L2342Lo L2342Hi L2342Cq L2342Wq

def L2342W : Fin 6 → PInt := rad2W L2342Cert

theorem L2342W_le : ∀ i, (L2342Cert.wq i).toQ ≤ (L2342W i).toQ := rad2W_le _

theorem L2342W_nonneg : ∀ i, 0 ≤ (L2342Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2342Wq i).toQ := by fin_cases i <;> norm_num [L2342Wq, QR.toQ]
  exact h

theorem L2342Shape : L2342Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2342Hlo : ∀ i, ((L2342Lo i).toQ : ℝ) ≤ ((L2342Cq i).toQ : ℝ) := by
  intro i
  have h : (L2342Lo i).toQ ≤ (L2342Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2342Hhi : ∀ i, ((L2342Cq i).toQ : ℝ) ≤ ((L2342Hi i).toQ : ℝ) := by
  intro i
  have h : (L2342Cq i).toQ ≤ (L2342Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2342Hwlo : ∀ i, ((L2342Cq i).toQ : ℝ) - ((L2342Lo i).toQ : ℝ) ≤ ((L2342Wq i).toQ : ℝ) := by
  intro i
  have h : (L2342Cq i).toQ - (L2342Lo i).toQ ≤ (L2342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2342Hwhi : ∀ i, ((L2342Hi i).toQ : ℝ) - ((L2342Cq i).toQ : ℝ) ≤ ((L2342Wq i).toQ : ℝ) := by
  intro i
  have h : (L2342Hi i).toQ - (L2342Cq i).toQ ≤ (L2342Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2342Ctx : NLCtx L2342Cert :=
  mkCtx L2342Cert L2342Hlo L2342Hhi L2342Hwlo L2342Hwhi

/-- **The packed terminal accepts `L2342`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2342Term : pCheckTerm L2342W L2342Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2342TermPos : ∀ x ∈ L2342Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2342Ctx) L2342W_le L2342W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2342Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2342Shape pshapes_len)
    L2342Shape hpos hfoldPS L2342Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2342Bank {x : Fin 6 → ℝ} (hx : x ∈ L2342Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2342TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2343 -/

def L2343Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2343Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2343Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2343Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2343Cert : NLICert6 := mkRad2Cert L2343Lo L2343Hi L2343Cq L2343Wq

def L2343W : Fin 6 → PInt := rad2W L2343Cert

theorem L2343W_le : ∀ i, (L2343Cert.wq i).toQ ≤ (L2343W i).toQ := rad2W_le _

theorem L2343W_nonneg : ∀ i, 0 ≤ (L2343Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2343Wq i).toQ := by fin_cases i <;> norm_num [L2343Wq, QR.toQ]
  exact h

theorem L2343Shape : L2343Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2343Hlo : ∀ i, ((L2343Lo i).toQ : ℝ) ≤ ((L2343Cq i).toQ : ℝ) := by
  intro i
  have h : (L2343Lo i).toQ ≤ (L2343Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2343Hhi : ∀ i, ((L2343Cq i).toQ : ℝ) ≤ ((L2343Hi i).toQ : ℝ) := by
  intro i
  have h : (L2343Cq i).toQ ≤ (L2343Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2343Hwlo : ∀ i, ((L2343Cq i).toQ : ℝ) - ((L2343Lo i).toQ : ℝ) ≤ ((L2343Wq i).toQ : ℝ) := by
  intro i
  have h : (L2343Cq i).toQ - (L2343Lo i).toQ ≤ (L2343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2343Hwhi : ∀ i, ((L2343Hi i).toQ : ℝ) - ((L2343Cq i).toQ : ℝ) ≤ ((L2343Wq i).toQ : ℝ) := by
  intro i
  have h : (L2343Hi i).toQ - (L2343Cq i).toQ ≤ (L2343Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2343Ctx : NLCtx L2343Cert :=
  mkCtx L2343Cert L2343Hlo L2343Hhi L2343Hwlo L2343Hwhi

/-- **The packed terminal accepts `L2343`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2343Term : pCheckTerm L2343W L2343Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2343TermPos : ∀ x ∈ L2343Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2343Ctx) L2343W_le L2343W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2343Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2343Shape pshapes_len)
    L2343Shape hpos hfoldPS L2343Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2343Bank {x : Fin 6 → ℝ} (hx : x ∈ L2343Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2343TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2344 -/

def L2344Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2344Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2344Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2344Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2344Cert : NLICert6 := mkRad2Cert L2344Lo L2344Hi L2344Cq L2344Wq

def L2344W : Fin 6 → PInt := rad2W L2344Cert

theorem L2344W_le : ∀ i, (L2344Cert.wq i).toQ ≤ (L2344W i).toQ := rad2W_le _

theorem L2344W_nonneg : ∀ i, 0 ≤ (L2344Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2344Wq i).toQ := by fin_cases i <;> norm_num [L2344Wq, QR.toQ]
  exact h

theorem L2344Shape : L2344Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2344Hlo : ∀ i, ((L2344Lo i).toQ : ℝ) ≤ ((L2344Cq i).toQ : ℝ) := by
  intro i
  have h : (L2344Lo i).toQ ≤ (L2344Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2344Hhi : ∀ i, ((L2344Cq i).toQ : ℝ) ≤ ((L2344Hi i).toQ : ℝ) := by
  intro i
  have h : (L2344Cq i).toQ ≤ (L2344Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2344Hwlo : ∀ i, ((L2344Cq i).toQ : ℝ) - ((L2344Lo i).toQ : ℝ) ≤ ((L2344Wq i).toQ : ℝ) := by
  intro i
  have h : (L2344Cq i).toQ - (L2344Lo i).toQ ≤ (L2344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2344Hwhi : ∀ i, ((L2344Hi i).toQ : ℝ) - ((L2344Cq i).toQ : ℝ) ≤ ((L2344Wq i).toQ : ℝ) := by
  intro i
  have h : (L2344Hi i).toQ - (L2344Cq i).toQ ≤ (L2344Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2344Ctx : NLCtx L2344Cert :=
  mkCtx L2344Cert L2344Hlo L2344Hhi L2344Hwlo L2344Hwhi

/-- **The packed terminal accepts `L2344`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2344Term : pCheckTerm L2344W L2344Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2344TermPos : ∀ x ∈ L2344Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2344Ctx) L2344W_le L2344W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2344Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2344Shape pshapes_len)
    L2344Shape hpos hfoldPS L2344Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2344Bank {x : Fin 6 → ℝ} (hx : x ∈ L2344Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2344TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2345 -/

def L2345Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2345Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2345Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2345Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2345Cert : NLICert6 := mkRad2Cert L2345Lo L2345Hi L2345Cq L2345Wq

def L2345W : Fin 6 → PInt := rad2W L2345Cert

theorem L2345W_le : ∀ i, (L2345Cert.wq i).toQ ≤ (L2345W i).toQ := rad2W_le _

theorem L2345W_nonneg : ∀ i, 0 ≤ (L2345Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2345Wq i).toQ := by fin_cases i <;> norm_num [L2345Wq, QR.toQ]
  exact h

theorem L2345Shape : L2345Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2345Hlo : ∀ i, ((L2345Lo i).toQ : ℝ) ≤ ((L2345Cq i).toQ : ℝ) := by
  intro i
  have h : (L2345Lo i).toQ ≤ (L2345Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2345Hhi : ∀ i, ((L2345Cq i).toQ : ℝ) ≤ ((L2345Hi i).toQ : ℝ) := by
  intro i
  have h : (L2345Cq i).toQ ≤ (L2345Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2345Hwlo : ∀ i, ((L2345Cq i).toQ : ℝ) - ((L2345Lo i).toQ : ℝ) ≤ ((L2345Wq i).toQ : ℝ) := by
  intro i
  have h : (L2345Cq i).toQ - (L2345Lo i).toQ ≤ (L2345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2345Hwhi : ∀ i, ((L2345Hi i).toQ : ℝ) - ((L2345Cq i).toQ : ℝ) ≤ ((L2345Wq i).toQ : ℝ) := by
  intro i
  have h : (L2345Hi i).toQ - (L2345Cq i).toQ ≤ (L2345Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2345Ctx : NLCtx L2345Cert :=
  mkCtx L2345Cert L2345Hlo L2345Hhi L2345Hwlo L2345Hwhi

/-- **The packed terminal accepts `L2345`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2345Term : pCheckTerm L2345W L2345Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2345TermPos : ∀ x ∈ L2345Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2345Ctx) L2345W_le L2345W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2345Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2345Shape pshapes_len)
    L2345Shape hpos hfoldPS L2345Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2345Bank {x : Fin 6 → ℝ} (hx : x ∈ L2345Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2345TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2346 -/

def L2346Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2346Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2346Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2346Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2346Cert : NLICert6 := mkRad2Cert L2346Lo L2346Hi L2346Cq L2346Wq

def L2346W : Fin 6 → PInt := rad2W L2346Cert

theorem L2346W_le : ∀ i, (L2346Cert.wq i).toQ ≤ (L2346W i).toQ := rad2W_le _

theorem L2346W_nonneg : ∀ i, 0 ≤ (L2346Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2346Wq i).toQ := by fin_cases i <;> norm_num [L2346Wq, QR.toQ]
  exact h

theorem L2346Shape : L2346Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2346Hlo : ∀ i, ((L2346Lo i).toQ : ℝ) ≤ ((L2346Cq i).toQ : ℝ) := by
  intro i
  have h : (L2346Lo i).toQ ≤ (L2346Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2346Hhi : ∀ i, ((L2346Cq i).toQ : ℝ) ≤ ((L2346Hi i).toQ : ℝ) := by
  intro i
  have h : (L2346Cq i).toQ ≤ (L2346Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2346Hwlo : ∀ i, ((L2346Cq i).toQ : ℝ) - ((L2346Lo i).toQ : ℝ) ≤ ((L2346Wq i).toQ : ℝ) := by
  intro i
  have h : (L2346Cq i).toQ - (L2346Lo i).toQ ≤ (L2346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2346Hwhi : ∀ i, ((L2346Hi i).toQ : ℝ) - ((L2346Cq i).toQ : ℝ) ≤ ((L2346Wq i).toQ : ℝ) := by
  intro i
  have h : (L2346Hi i).toQ - (L2346Cq i).toQ ≤ (L2346Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2346Ctx : NLCtx L2346Cert :=
  mkCtx L2346Cert L2346Hlo L2346Hhi L2346Hwlo L2346Hwhi

/-- **The packed terminal accepts `L2346`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2346Term : pCheckTerm L2346W L2346Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2346TermPos : ∀ x ∈ L2346Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2346Ctx) L2346W_le L2346W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2346Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2346Shape pshapes_len)
    L2346Shape hpos hfoldPS L2346Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2346Bank {x : Fin 6 → ℝ} (hx : x ∈ L2346Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2346TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2347 -/

def L2347Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2347Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2347Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2347Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2347Cert : NLICert6 := mkRad2Cert L2347Lo L2347Hi L2347Cq L2347Wq

def L2347W : Fin 6 → PInt := rad2W L2347Cert

theorem L2347W_le : ∀ i, (L2347Cert.wq i).toQ ≤ (L2347W i).toQ := rad2W_le _

theorem L2347W_nonneg : ∀ i, 0 ≤ (L2347Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2347Wq i).toQ := by fin_cases i <;> norm_num [L2347Wq, QR.toQ]
  exact h

theorem L2347Shape : L2347Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2347Hlo : ∀ i, ((L2347Lo i).toQ : ℝ) ≤ ((L2347Cq i).toQ : ℝ) := by
  intro i
  have h : (L2347Lo i).toQ ≤ (L2347Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2347Hhi : ∀ i, ((L2347Cq i).toQ : ℝ) ≤ ((L2347Hi i).toQ : ℝ) := by
  intro i
  have h : (L2347Cq i).toQ ≤ (L2347Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2347Hwlo : ∀ i, ((L2347Cq i).toQ : ℝ) - ((L2347Lo i).toQ : ℝ) ≤ ((L2347Wq i).toQ : ℝ) := by
  intro i
  have h : (L2347Cq i).toQ - (L2347Lo i).toQ ≤ (L2347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2347Hwhi : ∀ i, ((L2347Hi i).toQ : ℝ) - ((L2347Cq i).toQ : ℝ) ≤ ((L2347Wq i).toQ : ℝ) := by
  intro i
  have h : (L2347Hi i).toQ - (L2347Cq i).toQ ≤ (L2347Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2347Ctx : NLCtx L2347Cert :=
  mkCtx L2347Cert L2347Hlo L2347Hhi L2347Hwlo L2347Hwhi

/-- **The packed terminal accepts `L2347`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2347Term : pCheckTerm L2347W L2347Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2347TermPos : ∀ x ∈ L2347Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2347Ctx) L2347W_le L2347W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2347Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2347Shape pshapes_len)
    L2347Shape hpos hfoldPS L2347Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2347Bank {x : Fin 6 → ℝ} (hx : x ∈ L2347Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2347TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2348 -/

def L2348Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2348Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2348Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2348Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2348Cert : NLICert6 := mkRad2Cert L2348Lo L2348Hi L2348Cq L2348Wq

def L2348W : Fin 6 → PInt := rad2W L2348Cert

theorem L2348W_le : ∀ i, (L2348Cert.wq i).toQ ≤ (L2348W i).toQ := rad2W_le _

theorem L2348W_nonneg : ∀ i, 0 ≤ (L2348Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2348Wq i).toQ := by fin_cases i <;> norm_num [L2348Wq, QR.toQ]
  exact h

theorem L2348Shape : L2348Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2348Hlo : ∀ i, ((L2348Lo i).toQ : ℝ) ≤ ((L2348Cq i).toQ : ℝ) := by
  intro i
  have h : (L2348Lo i).toQ ≤ (L2348Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2348Hhi : ∀ i, ((L2348Cq i).toQ : ℝ) ≤ ((L2348Hi i).toQ : ℝ) := by
  intro i
  have h : (L2348Cq i).toQ ≤ (L2348Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2348Hwlo : ∀ i, ((L2348Cq i).toQ : ℝ) - ((L2348Lo i).toQ : ℝ) ≤ ((L2348Wq i).toQ : ℝ) := by
  intro i
  have h : (L2348Cq i).toQ - (L2348Lo i).toQ ≤ (L2348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2348Hwhi : ∀ i, ((L2348Hi i).toQ : ℝ) - ((L2348Cq i).toQ : ℝ) ≤ ((L2348Wq i).toQ : ℝ) := by
  intro i
  have h : (L2348Hi i).toQ - (L2348Cq i).toQ ≤ (L2348Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2348Ctx : NLCtx L2348Cert :=
  mkCtx L2348Cert L2348Hlo L2348Hhi L2348Hwlo L2348Hwhi

/-- **The packed terminal accepts `L2348`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2348Term : pCheckTerm L2348W L2348Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2348TermPos : ∀ x ∈ L2348Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2348Ctx) L2348W_le L2348W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2348Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2348Shape pshapes_len)
    L2348Shape hpos hfoldPS L2348Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2348Bank {x : Fin 6 → ℝ} (hx : x ∈ L2348Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2348TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2349 -/

def L2349Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2349Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2349Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2349Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2349Cert : NLICert6 := mkRad2Cert L2349Lo L2349Hi L2349Cq L2349Wq

def L2349W : Fin 6 → PInt := rad2W L2349Cert

theorem L2349W_le : ∀ i, (L2349Cert.wq i).toQ ≤ (L2349W i).toQ := rad2W_le _

theorem L2349W_nonneg : ∀ i, 0 ≤ (L2349Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2349Wq i).toQ := by fin_cases i <;> norm_num [L2349Wq, QR.toQ]
  exact h

theorem L2349Shape : L2349Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2349Hlo : ∀ i, ((L2349Lo i).toQ : ℝ) ≤ ((L2349Cq i).toQ : ℝ) := by
  intro i
  have h : (L2349Lo i).toQ ≤ (L2349Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2349Hhi : ∀ i, ((L2349Cq i).toQ : ℝ) ≤ ((L2349Hi i).toQ : ℝ) := by
  intro i
  have h : (L2349Cq i).toQ ≤ (L2349Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2349Hwlo : ∀ i, ((L2349Cq i).toQ : ℝ) - ((L2349Lo i).toQ : ℝ) ≤ ((L2349Wq i).toQ : ℝ) := by
  intro i
  have h : (L2349Cq i).toQ - (L2349Lo i).toQ ≤ (L2349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2349Hwhi : ∀ i, ((L2349Hi i).toQ : ℝ) - ((L2349Cq i).toQ : ℝ) ≤ ((L2349Wq i).toQ : ℝ) := by
  intro i
  have h : (L2349Hi i).toQ - (L2349Cq i).toQ ≤ (L2349Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2349Ctx : NLCtx L2349Cert :=
  mkCtx L2349Cert L2349Hlo L2349Hhi L2349Hwlo L2349Hwhi

/-- **The packed terminal accepts `L2349`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2349Term : pCheckTerm L2349W L2349Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2349TermPos : ∀ x ∈ L2349Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2349Ctx) L2349W_le L2349W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2349Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2349Shape pshapes_len)
    L2349Shape hpos hfoldPS L2349Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2349Bank {x : Fin 6 → ℝ} (hx : x ∈ L2349Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2349TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2350 -/

def L2350Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2350Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2350Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2350Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2350Cert : NLICert6 := mkRad2Cert L2350Lo L2350Hi L2350Cq L2350Wq

def L2350W : Fin 6 → PInt := rad2W L2350Cert

theorem L2350W_le : ∀ i, (L2350Cert.wq i).toQ ≤ (L2350W i).toQ := rad2W_le _

theorem L2350W_nonneg : ∀ i, 0 ≤ (L2350Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2350Wq i).toQ := by fin_cases i <;> norm_num [L2350Wq, QR.toQ]
  exact h

theorem L2350Shape : L2350Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2350Hlo : ∀ i, ((L2350Lo i).toQ : ℝ) ≤ ((L2350Cq i).toQ : ℝ) := by
  intro i
  have h : (L2350Lo i).toQ ≤ (L2350Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2350Hhi : ∀ i, ((L2350Cq i).toQ : ℝ) ≤ ((L2350Hi i).toQ : ℝ) := by
  intro i
  have h : (L2350Cq i).toQ ≤ (L2350Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2350Hwlo : ∀ i, ((L2350Cq i).toQ : ℝ) - ((L2350Lo i).toQ : ℝ) ≤ ((L2350Wq i).toQ : ℝ) := by
  intro i
  have h : (L2350Cq i).toQ - (L2350Lo i).toQ ≤ (L2350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2350Hwhi : ∀ i, ((L2350Hi i).toQ : ℝ) - ((L2350Cq i).toQ : ℝ) ≤ ((L2350Wq i).toQ : ℝ) := by
  intro i
  have h : (L2350Hi i).toQ - (L2350Cq i).toQ ≤ (L2350Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2350Ctx : NLCtx L2350Cert :=
  mkCtx L2350Cert L2350Hlo L2350Hhi L2350Hwlo L2350Hwhi

/-- **The packed terminal accepts `L2350`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2350Term : pCheckTerm L2350W L2350Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2350TermPos : ∀ x ∈ L2350Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2350Ctx) L2350W_le L2350W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2350Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2350Shape pshapes_len)
    L2350Shape hpos hfoldPS L2350Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2350Bank {x : Fin 6 → ℝ} (hx : x ∈ L2350Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2350TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2351 -/

def L2351Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2351Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2351Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2351Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2351Cert : NLICert6 := mkRad2Cert L2351Lo L2351Hi L2351Cq L2351Wq

def L2351W : Fin 6 → PInt := rad2W L2351Cert

theorem L2351W_le : ∀ i, (L2351Cert.wq i).toQ ≤ (L2351W i).toQ := rad2W_le _

theorem L2351W_nonneg : ∀ i, 0 ≤ (L2351Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2351Wq i).toQ := by fin_cases i <;> norm_num [L2351Wq, QR.toQ]
  exact h

theorem L2351Shape : L2351Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2351Hlo : ∀ i, ((L2351Lo i).toQ : ℝ) ≤ ((L2351Cq i).toQ : ℝ) := by
  intro i
  have h : (L2351Lo i).toQ ≤ (L2351Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2351Hhi : ∀ i, ((L2351Cq i).toQ : ℝ) ≤ ((L2351Hi i).toQ : ℝ) := by
  intro i
  have h : (L2351Cq i).toQ ≤ (L2351Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2351Hwlo : ∀ i, ((L2351Cq i).toQ : ℝ) - ((L2351Lo i).toQ : ℝ) ≤ ((L2351Wq i).toQ : ℝ) := by
  intro i
  have h : (L2351Cq i).toQ - (L2351Lo i).toQ ≤ (L2351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2351Hwhi : ∀ i, ((L2351Hi i).toQ : ℝ) - ((L2351Cq i).toQ : ℝ) ≤ ((L2351Wq i).toQ : ℝ) := by
  intro i
  have h : (L2351Hi i).toQ - (L2351Cq i).toQ ≤ (L2351Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2351Ctx : NLCtx L2351Cert :=
  mkCtx L2351Cert L2351Hlo L2351Hhi L2351Hwlo L2351Hwhi

/-- **The packed terminal accepts `L2351`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2351Term : pCheckTerm L2351W L2351Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2351TermPos : ∀ x ∈ L2351Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2351Ctx) L2351W_le L2351W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2351Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2351Shape pshapes_len)
    L2351Shape hpos hfoldPS L2351Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2351Bank {x : Fin 6 → ℝ} (hx : x ∈ L2351Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2351TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
