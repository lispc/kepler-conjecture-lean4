/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_168 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2688 -/

def L2688Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2688Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2688Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2688Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2688Cert : NLICert6 := mkRad2Cert L2688Lo L2688Hi L2688Cq L2688Wq

def L2688W : Fin 6 → PInt := rad2W L2688Cert

theorem L2688W_le : ∀ i, (L2688Cert.wq i).toQ ≤ (L2688W i).toQ := rad2W_le _

theorem L2688W_nonneg : ∀ i, 0 ≤ (L2688Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2688Wq i).toQ := by fin_cases i <;> norm_num [L2688Wq, QR.toQ]
  exact h

theorem L2688Shape : L2688Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2688Hlo : ∀ i, ((L2688Lo i).toQ : ℝ) ≤ ((L2688Cq i).toQ : ℝ) := by
  intro i
  have h : (L2688Lo i).toQ ≤ (L2688Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2688Hhi : ∀ i, ((L2688Cq i).toQ : ℝ) ≤ ((L2688Hi i).toQ : ℝ) := by
  intro i
  have h : (L2688Cq i).toQ ≤ (L2688Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2688Hwlo : ∀ i, ((L2688Cq i).toQ : ℝ) - ((L2688Lo i).toQ : ℝ) ≤ ((L2688Wq i).toQ : ℝ) := by
  intro i
  have h : (L2688Cq i).toQ - (L2688Lo i).toQ ≤ (L2688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2688Hwhi : ∀ i, ((L2688Hi i).toQ : ℝ) - ((L2688Cq i).toQ : ℝ) ≤ ((L2688Wq i).toQ : ℝ) := by
  intro i
  have h : (L2688Hi i).toQ - (L2688Cq i).toQ ≤ (L2688Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2688Ctx : NLCtx L2688Cert :=
  mkCtx L2688Cert L2688Hlo L2688Hhi L2688Hwlo L2688Hwhi

/-- **The packed terminal accepts `L2688`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2688Term : pCheckTerm L2688W L2688Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2688TermPos : ∀ x ∈ L2688Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2688Ctx) L2688W_le L2688W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2688Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2688Shape pshapes_len)
    L2688Shape hpos hfoldPS L2688Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2688Bank {x : Fin 6 → ℝ} (hx : x ∈ L2688Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2688TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2689 -/

def L2689Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2689Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2689Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2689Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2689Cert : NLICert6 := mkRad2Cert L2689Lo L2689Hi L2689Cq L2689Wq

def L2689W : Fin 6 → PInt := rad2W L2689Cert

theorem L2689W_le : ∀ i, (L2689Cert.wq i).toQ ≤ (L2689W i).toQ := rad2W_le _

theorem L2689W_nonneg : ∀ i, 0 ≤ (L2689Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2689Wq i).toQ := by fin_cases i <;> norm_num [L2689Wq, QR.toQ]
  exact h

theorem L2689Shape : L2689Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2689Hlo : ∀ i, ((L2689Lo i).toQ : ℝ) ≤ ((L2689Cq i).toQ : ℝ) := by
  intro i
  have h : (L2689Lo i).toQ ≤ (L2689Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2689Hhi : ∀ i, ((L2689Cq i).toQ : ℝ) ≤ ((L2689Hi i).toQ : ℝ) := by
  intro i
  have h : (L2689Cq i).toQ ≤ (L2689Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2689Hwlo : ∀ i, ((L2689Cq i).toQ : ℝ) - ((L2689Lo i).toQ : ℝ) ≤ ((L2689Wq i).toQ : ℝ) := by
  intro i
  have h : (L2689Cq i).toQ - (L2689Lo i).toQ ≤ (L2689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2689Hwhi : ∀ i, ((L2689Hi i).toQ : ℝ) - ((L2689Cq i).toQ : ℝ) ≤ ((L2689Wq i).toQ : ℝ) := by
  intro i
  have h : (L2689Hi i).toQ - (L2689Cq i).toQ ≤ (L2689Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2689Ctx : NLCtx L2689Cert :=
  mkCtx L2689Cert L2689Hlo L2689Hhi L2689Hwlo L2689Hwhi

/-- **The packed terminal accepts `L2689`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2689Term : pCheckTerm L2689W L2689Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2689TermPos : ∀ x ∈ L2689Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2689Ctx) L2689W_le L2689W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2689Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2689Shape pshapes_len)
    L2689Shape hpos hfoldPS L2689Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2689Bank {x : Fin 6 → ℝ} (hx : x ∈ L2689Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2689TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2690 -/

def L2690Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2690Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2690Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2690Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2690Cert : NLICert6 := mkRad2Cert L2690Lo L2690Hi L2690Cq L2690Wq

def L2690W : Fin 6 → PInt := rad2W L2690Cert

theorem L2690W_le : ∀ i, (L2690Cert.wq i).toQ ≤ (L2690W i).toQ := rad2W_le _

theorem L2690W_nonneg : ∀ i, 0 ≤ (L2690Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2690Wq i).toQ := by fin_cases i <;> norm_num [L2690Wq, QR.toQ]
  exact h

theorem L2690Shape : L2690Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2690Hlo : ∀ i, ((L2690Lo i).toQ : ℝ) ≤ ((L2690Cq i).toQ : ℝ) := by
  intro i
  have h : (L2690Lo i).toQ ≤ (L2690Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2690Hhi : ∀ i, ((L2690Cq i).toQ : ℝ) ≤ ((L2690Hi i).toQ : ℝ) := by
  intro i
  have h : (L2690Cq i).toQ ≤ (L2690Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2690Hwlo : ∀ i, ((L2690Cq i).toQ : ℝ) - ((L2690Lo i).toQ : ℝ) ≤ ((L2690Wq i).toQ : ℝ) := by
  intro i
  have h : (L2690Cq i).toQ - (L2690Lo i).toQ ≤ (L2690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2690Hwhi : ∀ i, ((L2690Hi i).toQ : ℝ) - ((L2690Cq i).toQ : ℝ) ≤ ((L2690Wq i).toQ : ℝ) := by
  intro i
  have h : (L2690Hi i).toQ - (L2690Cq i).toQ ≤ (L2690Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2690Ctx : NLCtx L2690Cert :=
  mkCtx L2690Cert L2690Hlo L2690Hhi L2690Hwlo L2690Hwhi

/-- **The packed terminal accepts `L2690`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2690Term : pCheckTerm L2690W L2690Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2690TermPos : ∀ x ∈ L2690Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2690Ctx) L2690W_le L2690W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2690Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2690Shape pshapes_len)
    L2690Shape hpos hfoldPS L2690Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2690Bank {x : Fin 6 → ℝ} (hx : x ∈ L2690Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2690TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2691 -/

def L2691Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2691Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2691Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2691Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2691Cert : NLICert6 := mkRad2Cert L2691Lo L2691Hi L2691Cq L2691Wq

def L2691W : Fin 6 → PInt := rad2W L2691Cert

theorem L2691W_le : ∀ i, (L2691Cert.wq i).toQ ≤ (L2691W i).toQ := rad2W_le _

theorem L2691W_nonneg : ∀ i, 0 ≤ (L2691Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2691Wq i).toQ := by fin_cases i <;> norm_num [L2691Wq, QR.toQ]
  exact h

theorem L2691Shape : L2691Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2691Hlo : ∀ i, ((L2691Lo i).toQ : ℝ) ≤ ((L2691Cq i).toQ : ℝ) := by
  intro i
  have h : (L2691Lo i).toQ ≤ (L2691Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2691Hhi : ∀ i, ((L2691Cq i).toQ : ℝ) ≤ ((L2691Hi i).toQ : ℝ) := by
  intro i
  have h : (L2691Cq i).toQ ≤ (L2691Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2691Hwlo : ∀ i, ((L2691Cq i).toQ : ℝ) - ((L2691Lo i).toQ : ℝ) ≤ ((L2691Wq i).toQ : ℝ) := by
  intro i
  have h : (L2691Cq i).toQ - (L2691Lo i).toQ ≤ (L2691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2691Hwhi : ∀ i, ((L2691Hi i).toQ : ℝ) - ((L2691Cq i).toQ : ℝ) ≤ ((L2691Wq i).toQ : ℝ) := by
  intro i
  have h : (L2691Hi i).toQ - (L2691Cq i).toQ ≤ (L2691Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2691Ctx : NLCtx L2691Cert :=
  mkCtx L2691Cert L2691Hlo L2691Hhi L2691Hwlo L2691Hwhi

/-- **The packed terminal accepts `L2691`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2691Term : pCheckTerm L2691W L2691Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2691TermPos : ∀ x ∈ L2691Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2691Ctx) L2691W_le L2691W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2691Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2691Shape pshapes_len)
    L2691Shape hpos hfoldPS L2691Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2691Bank {x : Fin 6 → ℝ} (hx : x ∈ L2691Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2691TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2692 -/

def L2692Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2692Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2692Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2692Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2692Cert : NLICert6 := mkRad2Cert L2692Lo L2692Hi L2692Cq L2692Wq

def L2692W : Fin 6 → PInt := rad2W L2692Cert

theorem L2692W_le : ∀ i, (L2692Cert.wq i).toQ ≤ (L2692W i).toQ := rad2W_le _

theorem L2692W_nonneg : ∀ i, 0 ≤ (L2692Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2692Wq i).toQ := by fin_cases i <;> norm_num [L2692Wq, QR.toQ]
  exact h

theorem L2692Shape : L2692Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2692Hlo : ∀ i, ((L2692Lo i).toQ : ℝ) ≤ ((L2692Cq i).toQ : ℝ) := by
  intro i
  have h : (L2692Lo i).toQ ≤ (L2692Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2692Hhi : ∀ i, ((L2692Cq i).toQ : ℝ) ≤ ((L2692Hi i).toQ : ℝ) := by
  intro i
  have h : (L2692Cq i).toQ ≤ (L2692Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2692Hwlo : ∀ i, ((L2692Cq i).toQ : ℝ) - ((L2692Lo i).toQ : ℝ) ≤ ((L2692Wq i).toQ : ℝ) := by
  intro i
  have h : (L2692Cq i).toQ - (L2692Lo i).toQ ≤ (L2692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2692Hwhi : ∀ i, ((L2692Hi i).toQ : ℝ) - ((L2692Cq i).toQ : ℝ) ≤ ((L2692Wq i).toQ : ℝ) := by
  intro i
  have h : (L2692Hi i).toQ - (L2692Cq i).toQ ≤ (L2692Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2692Ctx : NLCtx L2692Cert :=
  mkCtx L2692Cert L2692Hlo L2692Hhi L2692Hwlo L2692Hwhi

/-- **The packed terminal accepts `L2692`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2692Term : pCheckTerm L2692W L2692Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2692TermPos : ∀ x ∈ L2692Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2692Ctx) L2692W_le L2692W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2692Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2692Shape pshapes_len)
    L2692Shape hpos hfoldPS L2692Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2692Bank {x : Fin 6 → ℝ} (hx : x ∈ L2692Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2692TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2693 -/

def L2693Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2693Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2693Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2693Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2693Cert : NLICert6 := mkRad2Cert L2693Lo L2693Hi L2693Cq L2693Wq

def L2693W : Fin 6 → PInt := rad2W L2693Cert

theorem L2693W_le : ∀ i, (L2693Cert.wq i).toQ ≤ (L2693W i).toQ := rad2W_le _

theorem L2693W_nonneg : ∀ i, 0 ≤ (L2693Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2693Wq i).toQ := by fin_cases i <;> norm_num [L2693Wq, QR.toQ]
  exact h

theorem L2693Shape : L2693Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2693Hlo : ∀ i, ((L2693Lo i).toQ : ℝ) ≤ ((L2693Cq i).toQ : ℝ) := by
  intro i
  have h : (L2693Lo i).toQ ≤ (L2693Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2693Hhi : ∀ i, ((L2693Cq i).toQ : ℝ) ≤ ((L2693Hi i).toQ : ℝ) := by
  intro i
  have h : (L2693Cq i).toQ ≤ (L2693Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2693Hwlo : ∀ i, ((L2693Cq i).toQ : ℝ) - ((L2693Lo i).toQ : ℝ) ≤ ((L2693Wq i).toQ : ℝ) := by
  intro i
  have h : (L2693Cq i).toQ - (L2693Lo i).toQ ≤ (L2693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2693Hwhi : ∀ i, ((L2693Hi i).toQ : ℝ) - ((L2693Cq i).toQ : ℝ) ≤ ((L2693Wq i).toQ : ℝ) := by
  intro i
  have h : (L2693Hi i).toQ - (L2693Cq i).toQ ≤ (L2693Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2693Ctx : NLCtx L2693Cert :=
  mkCtx L2693Cert L2693Hlo L2693Hhi L2693Hwlo L2693Hwhi

/-- **The packed terminal accepts `L2693`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2693Term : pCheckTerm L2693W L2693Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2693TermPos : ∀ x ∈ L2693Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2693Ctx) L2693W_le L2693W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2693Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2693Shape pshapes_len)
    L2693Shape hpos hfoldPS L2693Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2693Bank {x : Fin 6 → ℝ} (hx : x ∈ L2693Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2693TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2694 -/

def L2694Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2694Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2694Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2694Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2694Cert : NLICert6 := mkRad2Cert L2694Lo L2694Hi L2694Cq L2694Wq

def L2694W : Fin 6 → PInt := rad2W L2694Cert

theorem L2694W_le : ∀ i, (L2694Cert.wq i).toQ ≤ (L2694W i).toQ := rad2W_le _

theorem L2694W_nonneg : ∀ i, 0 ≤ (L2694Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2694Wq i).toQ := by fin_cases i <;> norm_num [L2694Wq, QR.toQ]
  exact h

theorem L2694Shape : L2694Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2694Hlo : ∀ i, ((L2694Lo i).toQ : ℝ) ≤ ((L2694Cq i).toQ : ℝ) := by
  intro i
  have h : (L2694Lo i).toQ ≤ (L2694Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2694Hhi : ∀ i, ((L2694Cq i).toQ : ℝ) ≤ ((L2694Hi i).toQ : ℝ) := by
  intro i
  have h : (L2694Cq i).toQ ≤ (L2694Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2694Hwlo : ∀ i, ((L2694Cq i).toQ : ℝ) - ((L2694Lo i).toQ : ℝ) ≤ ((L2694Wq i).toQ : ℝ) := by
  intro i
  have h : (L2694Cq i).toQ - (L2694Lo i).toQ ≤ (L2694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2694Hwhi : ∀ i, ((L2694Hi i).toQ : ℝ) - ((L2694Cq i).toQ : ℝ) ≤ ((L2694Wq i).toQ : ℝ) := by
  intro i
  have h : (L2694Hi i).toQ - (L2694Cq i).toQ ≤ (L2694Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2694Ctx : NLCtx L2694Cert :=
  mkCtx L2694Cert L2694Hlo L2694Hhi L2694Hwlo L2694Hwhi

/-- **The packed terminal accepts `L2694`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2694Term : pCheckTerm L2694W L2694Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2694TermPos : ∀ x ∈ L2694Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2694Ctx) L2694W_le L2694W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2694Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2694Shape pshapes_len)
    L2694Shape hpos hfoldPS L2694Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2694Bank {x : Fin 6 → ℝ} (hx : x ∈ L2694Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2694TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2695 -/

def L2695Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2695Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2695Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(48691 : Int), 19999⟩]
def L2695Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2695Cert : NLICert6 := mkRad2Cert L2695Lo L2695Hi L2695Cq L2695Wq

def L2695W : Fin 6 → PInt := rad2W L2695Cert

theorem L2695W_le : ∀ i, (L2695Cert.wq i).toQ ≤ (L2695W i).toQ := rad2W_le _

theorem L2695W_nonneg : ∀ i, 0 ≤ (L2695Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2695Wq i).toQ := by fin_cases i <;> norm_num [L2695Wq, QR.toQ]
  exact h

theorem L2695Shape : L2695Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2695Hlo : ∀ i, ((L2695Lo i).toQ : ℝ) ≤ ((L2695Cq i).toQ : ℝ) := by
  intro i
  have h : (L2695Lo i).toQ ≤ (L2695Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2695Hhi : ∀ i, ((L2695Cq i).toQ : ℝ) ≤ ((L2695Hi i).toQ : ℝ) := by
  intro i
  have h : (L2695Cq i).toQ ≤ (L2695Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2695Hwlo : ∀ i, ((L2695Cq i).toQ : ℝ) - ((L2695Lo i).toQ : ℝ) ≤ ((L2695Wq i).toQ : ℝ) := by
  intro i
  have h : (L2695Cq i).toQ - (L2695Lo i).toQ ≤ (L2695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2695Hwhi : ∀ i, ((L2695Hi i).toQ : ℝ) - ((L2695Cq i).toQ : ℝ) ≤ ((L2695Wq i).toQ : ℝ) := by
  intro i
  have h : (L2695Hi i).toQ - (L2695Cq i).toQ ≤ (L2695Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2695Ctx : NLCtx L2695Cert :=
  mkCtx L2695Cert L2695Hlo L2695Hhi L2695Hwlo L2695Hwhi

/-- **The packed terminal accepts `L2695`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2695Term : pCheckTerm L2695W L2695Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2695TermPos : ∀ x ∈ L2695Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2695Ctx) L2695W_le L2695W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2695Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2695Shape pshapes_len)
    L2695Shape hpos hfoldPS L2695Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2695Bank {x : Fin 6 → ℝ} (hx : x ∈ L2695Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2695TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2696 -/

def L2696Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2696Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2696Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2696Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2696Cert : NLICert6 := mkRad2Cert L2696Lo L2696Hi L2696Cq L2696Wq

def L2696W : Fin 6 → PInt := rad2W L2696Cert

theorem L2696W_le : ∀ i, (L2696Cert.wq i).toQ ≤ (L2696W i).toQ := rad2W_le _

theorem L2696W_nonneg : ∀ i, 0 ≤ (L2696Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2696Wq i).toQ := by fin_cases i <;> norm_num [L2696Wq, QR.toQ]
  exact h

theorem L2696Shape : L2696Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2696Hlo : ∀ i, ((L2696Lo i).toQ : ℝ) ≤ ((L2696Cq i).toQ : ℝ) := by
  intro i
  have h : (L2696Lo i).toQ ≤ (L2696Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2696Hhi : ∀ i, ((L2696Cq i).toQ : ℝ) ≤ ((L2696Hi i).toQ : ℝ) := by
  intro i
  have h : (L2696Cq i).toQ ≤ (L2696Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2696Hwlo : ∀ i, ((L2696Cq i).toQ : ℝ) - ((L2696Lo i).toQ : ℝ) ≤ ((L2696Wq i).toQ : ℝ) := by
  intro i
  have h : (L2696Cq i).toQ - (L2696Lo i).toQ ≤ (L2696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2696Hwhi : ∀ i, ((L2696Hi i).toQ : ℝ) - ((L2696Cq i).toQ : ℝ) ≤ ((L2696Wq i).toQ : ℝ) := by
  intro i
  have h : (L2696Hi i).toQ - (L2696Cq i).toQ ≤ (L2696Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2696Ctx : NLCtx L2696Cert :=
  mkCtx L2696Cert L2696Hlo L2696Hhi L2696Hwlo L2696Hwhi

/-- **The packed terminal accepts `L2696`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2696Term : pCheckTerm L2696W L2696Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2696TermPos : ∀ x ∈ L2696Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2696Ctx) L2696W_le L2696W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2696Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2696Shape pshapes_len)
    L2696Shape hpos hfoldPS L2696Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2696Bank {x : Fin 6 → ℝ} (hx : x ∈ L2696Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2696TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2697 -/

def L2697Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2697Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2697Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2697Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2697Cert : NLICert6 := mkRad2Cert L2697Lo L2697Hi L2697Cq L2697Wq

def L2697W : Fin 6 → PInt := rad2W L2697Cert

theorem L2697W_le : ∀ i, (L2697Cert.wq i).toQ ≤ (L2697W i).toQ := rad2W_le _

theorem L2697W_nonneg : ∀ i, 0 ≤ (L2697Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2697Wq i).toQ := by fin_cases i <;> norm_num [L2697Wq, QR.toQ]
  exact h

theorem L2697Shape : L2697Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2697Hlo : ∀ i, ((L2697Lo i).toQ : ℝ) ≤ ((L2697Cq i).toQ : ℝ) := by
  intro i
  have h : (L2697Lo i).toQ ≤ (L2697Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2697Hhi : ∀ i, ((L2697Cq i).toQ : ℝ) ≤ ((L2697Hi i).toQ : ℝ) := by
  intro i
  have h : (L2697Cq i).toQ ≤ (L2697Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2697Hwlo : ∀ i, ((L2697Cq i).toQ : ℝ) - ((L2697Lo i).toQ : ℝ) ≤ ((L2697Wq i).toQ : ℝ) := by
  intro i
  have h : (L2697Cq i).toQ - (L2697Lo i).toQ ≤ (L2697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2697Hwhi : ∀ i, ((L2697Hi i).toQ : ℝ) - ((L2697Cq i).toQ : ℝ) ≤ ((L2697Wq i).toQ : ℝ) := by
  intro i
  have h : (L2697Hi i).toQ - (L2697Cq i).toQ ≤ (L2697Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2697Ctx : NLCtx L2697Cert :=
  mkCtx L2697Cert L2697Hlo L2697Hhi L2697Hwlo L2697Hwhi

/-- **The packed terminal accepts `L2697`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2697Term : pCheckTerm L2697W L2697Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2697TermPos : ∀ x ∈ L2697Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2697Ctx) L2697W_le L2697W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2697Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2697Shape pshapes_len)
    L2697Shape hpos hfoldPS L2697Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2697Bank {x : Fin 6 → ℝ} (hx : x ∈ L2697Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2697TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2698 -/

def L2698Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2698Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2698Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2698Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2698Cert : NLICert6 := mkRad2Cert L2698Lo L2698Hi L2698Cq L2698Wq

def L2698W : Fin 6 → PInt := rad2W L2698Cert

theorem L2698W_le : ∀ i, (L2698Cert.wq i).toQ ≤ (L2698W i).toQ := rad2W_le _

theorem L2698W_nonneg : ∀ i, 0 ≤ (L2698Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2698Wq i).toQ := by fin_cases i <;> norm_num [L2698Wq, QR.toQ]
  exact h

theorem L2698Shape : L2698Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2698Hlo : ∀ i, ((L2698Lo i).toQ : ℝ) ≤ ((L2698Cq i).toQ : ℝ) := by
  intro i
  have h : (L2698Lo i).toQ ≤ (L2698Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2698Hhi : ∀ i, ((L2698Cq i).toQ : ℝ) ≤ ((L2698Hi i).toQ : ℝ) := by
  intro i
  have h : (L2698Cq i).toQ ≤ (L2698Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2698Hwlo : ∀ i, ((L2698Cq i).toQ : ℝ) - ((L2698Lo i).toQ : ℝ) ≤ ((L2698Wq i).toQ : ℝ) := by
  intro i
  have h : (L2698Cq i).toQ - (L2698Lo i).toQ ≤ (L2698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2698Hwhi : ∀ i, ((L2698Hi i).toQ : ℝ) - ((L2698Cq i).toQ : ℝ) ≤ ((L2698Wq i).toQ : ℝ) := by
  intro i
  have h : (L2698Hi i).toQ - (L2698Cq i).toQ ≤ (L2698Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2698Ctx : NLCtx L2698Cert :=
  mkCtx L2698Cert L2698Hlo L2698Hhi L2698Hwlo L2698Hwhi

/-- **The packed terminal accepts `L2698`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2698Term : pCheckTerm L2698W L2698Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2698TermPos : ∀ x ∈ L2698Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2698Ctx) L2698W_le L2698W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2698Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2698Shape pshapes_len)
    L2698Shape hpos hfoldPS L2698Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2698Bank {x : Fin 6 → ℝ} (hx : x ∈ L2698Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2698TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2699 -/

def L2699Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2699Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2699Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2699Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2699Cert : NLICert6 := mkRad2Cert L2699Lo L2699Hi L2699Cq L2699Wq

def L2699W : Fin 6 → PInt := rad2W L2699Cert

theorem L2699W_le : ∀ i, (L2699Cert.wq i).toQ ≤ (L2699W i).toQ := rad2W_le _

theorem L2699W_nonneg : ∀ i, 0 ≤ (L2699Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2699Wq i).toQ := by fin_cases i <;> norm_num [L2699Wq, QR.toQ]
  exact h

theorem L2699Shape : L2699Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2699Hlo : ∀ i, ((L2699Lo i).toQ : ℝ) ≤ ((L2699Cq i).toQ : ℝ) := by
  intro i
  have h : (L2699Lo i).toQ ≤ (L2699Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2699Hhi : ∀ i, ((L2699Cq i).toQ : ℝ) ≤ ((L2699Hi i).toQ : ℝ) := by
  intro i
  have h : (L2699Cq i).toQ ≤ (L2699Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2699Hwlo : ∀ i, ((L2699Cq i).toQ : ℝ) - ((L2699Lo i).toQ : ℝ) ≤ ((L2699Wq i).toQ : ℝ) := by
  intro i
  have h : (L2699Cq i).toQ - (L2699Lo i).toQ ≤ (L2699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2699Hwhi : ∀ i, ((L2699Hi i).toQ : ℝ) - ((L2699Cq i).toQ : ℝ) ≤ ((L2699Wq i).toQ : ℝ) := by
  intro i
  have h : (L2699Hi i).toQ - (L2699Cq i).toQ ≤ (L2699Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2699Ctx : NLCtx L2699Cert :=
  mkCtx L2699Cert L2699Hlo L2699Hhi L2699Hwlo L2699Hwhi

/-- **The packed terminal accepts `L2699`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2699Term : pCheckTerm L2699W L2699Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2699TermPos : ∀ x ∈ L2699Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2699Ctx) L2699W_le L2699W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2699Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2699Shape pshapes_len)
    L2699Shape hpos hfoldPS L2699Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2699Bank {x : Fin 6 → ℝ} (hx : x ∈ L2699Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2699TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2700 -/

def L2700Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2700Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2700Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(48691 : Int), 19999⟩]
def L2700Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2700Cert : NLICert6 := mkRad2Cert L2700Lo L2700Hi L2700Cq L2700Wq

def L2700W : Fin 6 → PInt := rad2W L2700Cert

theorem L2700W_le : ∀ i, (L2700Cert.wq i).toQ ≤ (L2700W i).toQ := rad2W_le _

theorem L2700W_nonneg : ∀ i, 0 ≤ (L2700Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2700Wq i).toQ := by fin_cases i <;> norm_num [L2700Wq, QR.toQ]
  exact h

theorem L2700Shape : L2700Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2700Hlo : ∀ i, ((L2700Lo i).toQ : ℝ) ≤ ((L2700Cq i).toQ : ℝ) := by
  intro i
  have h : (L2700Lo i).toQ ≤ (L2700Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2700Hhi : ∀ i, ((L2700Cq i).toQ : ℝ) ≤ ((L2700Hi i).toQ : ℝ) := by
  intro i
  have h : (L2700Cq i).toQ ≤ (L2700Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2700Hwlo : ∀ i, ((L2700Cq i).toQ : ℝ) - ((L2700Lo i).toQ : ℝ) ≤ ((L2700Wq i).toQ : ℝ) := by
  intro i
  have h : (L2700Cq i).toQ - (L2700Lo i).toQ ≤ (L2700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2700Hwhi : ∀ i, ((L2700Hi i).toQ : ℝ) - ((L2700Cq i).toQ : ℝ) ≤ ((L2700Wq i).toQ : ℝ) := by
  intro i
  have h : (L2700Hi i).toQ - (L2700Cq i).toQ ≤ (L2700Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2700Ctx : NLCtx L2700Cert :=
  mkCtx L2700Cert L2700Hlo L2700Hhi L2700Hwlo L2700Hwhi

/-- **The packed terminal accepts `L2700`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2700Term : pCheckTerm L2700W L2700Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2700TermPos : ∀ x ∈ L2700Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2700Ctx) L2700W_le L2700W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2700Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2700Shape pshapes_len)
    L2700Shape hpos hfoldPS L2700Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2700Bank {x : Fin 6 → ℝ} (hx : x ∈ L2700Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2700TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2701 -/

def L2701Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2701Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2701Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(237661 : Int), 99999⟩]
def L2701Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2701Cert : NLICert6 := mkRad2Cert L2701Lo L2701Hi L2701Cq L2701Wq

def L2701W : Fin 6 → PInt := rad2W L2701Cert

theorem L2701W_le : ∀ i, (L2701Cert.wq i).toQ ≤ (L2701W i).toQ := rad2W_le _

theorem L2701W_nonneg : ∀ i, 0 ≤ (L2701Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2701Wq i).toQ := by fin_cases i <;> norm_num [L2701Wq, QR.toQ]
  exact h

theorem L2701Shape : L2701Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2701Hlo : ∀ i, ((L2701Lo i).toQ : ℝ) ≤ ((L2701Cq i).toQ : ℝ) := by
  intro i
  have h : (L2701Lo i).toQ ≤ (L2701Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2701Hhi : ∀ i, ((L2701Cq i).toQ : ℝ) ≤ ((L2701Hi i).toQ : ℝ) := by
  intro i
  have h : (L2701Cq i).toQ ≤ (L2701Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2701Hwlo : ∀ i, ((L2701Cq i).toQ : ℝ) - ((L2701Lo i).toQ : ℝ) ≤ ((L2701Wq i).toQ : ℝ) := by
  intro i
  have h : (L2701Cq i).toQ - (L2701Lo i).toQ ≤ (L2701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2701Hwhi : ∀ i, ((L2701Hi i).toQ : ℝ) - ((L2701Cq i).toQ : ℝ) ≤ ((L2701Wq i).toQ : ℝ) := by
  intro i
  have h : (L2701Hi i).toQ - (L2701Cq i).toQ ≤ (L2701Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2701Ctx : NLCtx L2701Cert :=
  mkCtx L2701Cert L2701Hlo L2701Hhi L2701Hwlo L2701Hwhi

/-- **The packed terminal accepts `L2701`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2701Term : pCheckTerm L2701W L2701Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2701TermPos : ∀ x ∈ L2701Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2701Ctx) L2701W_le L2701W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2701Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2701Shape pshapes_len)
    L2701Shape hpos hfoldPS L2701Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2701Bank {x : Fin 6 → ℝ} (hx : x ∈ L2701Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2701TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2702 -/

def L2702Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2702Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(120279 : Int), 49999⟩]
def L2702Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(237661 : Int), 99999⟩]
def L2702Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2702Cert : NLICert6 := mkRad2Cert L2702Lo L2702Hi L2702Cq L2702Wq

def L2702W : Fin 6 → PInt := rad2W L2702Cert

theorem L2702W_le : ∀ i, (L2702Cert.wq i).toQ ≤ (L2702W i).toQ := rad2W_le _

theorem L2702W_nonneg : ∀ i, 0 ≤ (L2702Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2702Wq i).toQ := by fin_cases i <;> norm_num [L2702Wq, QR.toQ]
  exact h

theorem L2702Shape : L2702Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2702Hlo : ∀ i, ((L2702Lo i).toQ : ℝ) ≤ ((L2702Cq i).toQ : ℝ) := by
  intro i
  have h : (L2702Lo i).toQ ≤ (L2702Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2702Hhi : ∀ i, ((L2702Cq i).toQ : ℝ) ≤ ((L2702Hi i).toQ : ℝ) := by
  intro i
  have h : (L2702Cq i).toQ ≤ (L2702Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2702Hwlo : ∀ i, ((L2702Cq i).toQ : ℝ) - ((L2702Lo i).toQ : ℝ) ≤ ((L2702Wq i).toQ : ℝ) := by
  intro i
  have h : (L2702Cq i).toQ - (L2702Lo i).toQ ≤ (L2702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2702Hwhi : ∀ i, ((L2702Hi i).toQ : ℝ) - ((L2702Cq i).toQ : ℝ) ≤ ((L2702Wq i).toQ : ℝ) := by
  intro i
  have h : (L2702Hi i).toQ - (L2702Cq i).toQ ≤ (L2702Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2702Ctx : NLCtx L2702Cert :=
  mkCtx L2702Cert L2702Hlo L2702Hhi L2702Hwlo L2702Hwhi

/-- **The packed terminal accepts `L2702`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2702Term : pCheckTerm L2702W L2702Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2702TermPos : ∀ x ∈ L2702Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2702Ctx) L2702W_le L2702W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2702Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2702Shape pshapes_len)
    L2702Shape hpos hfoldPS L2702Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2702Bank {x : Fin 6 → ℝ} (hx : x ∈ L2702Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2702TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2703 -/

def L2703Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(120279 : Int), 49999⟩]
def L2703Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2703Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(48691 : Int), 19999⟩]
def L2703Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2703Cert : NLICert6 := mkRad2Cert L2703Lo L2703Hi L2703Cq L2703Wq

def L2703W : Fin 6 → PInt := rad2W L2703Cert

theorem L2703W_le : ∀ i, (L2703Cert.wq i).toQ ≤ (L2703W i).toQ := rad2W_le _

theorem L2703W_nonneg : ∀ i, 0 ≤ (L2703Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2703Wq i).toQ := by fin_cases i <;> norm_num [L2703Wq, QR.toQ]
  exact h

theorem L2703Shape : L2703Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2703Hlo : ∀ i, ((L2703Lo i).toQ : ℝ) ≤ ((L2703Cq i).toQ : ℝ) := by
  intro i
  have h : (L2703Lo i).toQ ≤ (L2703Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2703Hhi : ∀ i, ((L2703Cq i).toQ : ℝ) ≤ ((L2703Hi i).toQ : ℝ) := by
  intro i
  have h : (L2703Cq i).toQ ≤ (L2703Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2703Hwlo : ∀ i, ((L2703Cq i).toQ : ℝ) - ((L2703Lo i).toQ : ℝ) ≤ ((L2703Wq i).toQ : ℝ) := by
  intro i
  have h : (L2703Cq i).toQ - (L2703Lo i).toQ ≤ (L2703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2703Hwhi : ∀ i, ((L2703Hi i).toQ : ℝ) - ((L2703Cq i).toQ : ℝ) ≤ ((L2703Wq i).toQ : ℝ) := by
  intro i
  have h : (L2703Hi i).toQ - (L2703Cq i).toQ ≤ (L2703Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2703Ctx : NLCtx L2703Cert :=
  mkCtx L2703Cert L2703Hlo L2703Hhi L2703Hwlo L2703Hwhi

/-- **The packed terminal accepts `L2703`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2703Term : pCheckTerm L2703W L2703Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2703TermPos : ∀ x ∈ L2703Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2703Ctx) L2703W_le L2703W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2703Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2703Shape pshapes_len)
    L2703Shape hpos hfoldPS L2703Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2703Bank {x : Fin 6 → ℝ} (hx : x ∈ L2703Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2703TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
