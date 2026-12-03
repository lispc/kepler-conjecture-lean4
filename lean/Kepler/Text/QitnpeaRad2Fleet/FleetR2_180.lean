/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_180 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2880 -/

def L2880Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2880Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2880Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2880Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2880Cert : NLICert6 := mkRad2Cert L2880Lo L2880Hi L2880Cq L2880Wq

def L2880W : Fin 6 → PInt := rad2W L2880Cert

theorem L2880W_le : ∀ i, (L2880Cert.wq i).toQ ≤ (L2880W i).toQ := rad2W_le _

theorem L2880W_nonneg : ∀ i, 0 ≤ (L2880Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2880Wq i).toQ := by fin_cases i <;> norm_num [L2880Wq, QR.toQ]
  exact h

theorem L2880Shape : L2880Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2880Hlo : ∀ i, ((L2880Lo i).toQ : ℝ) ≤ ((L2880Cq i).toQ : ℝ) := by
  intro i
  have h : (L2880Lo i).toQ ≤ (L2880Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2880Hhi : ∀ i, ((L2880Cq i).toQ : ℝ) ≤ ((L2880Hi i).toQ : ℝ) := by
  intro i
  have h : (L2880Cq i).toQ ≤ (L2880Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2880Hwlo : ∀ i, ((L2880Cq i).toQ : ℝ) - ((L2880Lo i).toQ : ℝ) ≤ ((L2880Wq i).toQ : ℝ) := by
  intro i
  have h : (L2880Cq i).toQ - (L2880Lo i).toQ ≤ (L2880Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2880Hwhi : ∀ i, ((L2880Hi i).toQ : ℝ) - ((L2880Cq i).toQ : ℝ) ≤ ((L2880Wq i).toQ : ℝ) := by
  intro i
  have h : (L2880Hi i).toQ - (L2880Cq i).toQ ≤ (L2880Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2880Ctx : NLCtx L2880Cert :=
  mkCtx L2880Cert L2880Hlo L2880Hhi L2880Hwlo L2880Hwhi

/-- **The packed terminal accepts `L2880`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2880Term : pCheckTerm L2880W L2880Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2880TermPos : ∀ x ∈ L2880Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2880Ctx) L2880W_le L2880W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2880Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2880Shape pshapes_len)
    L2880Shape hpos hfoldPS L2880Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2880Bank {x : Fin 6 → ℝ} (hx : x ∈ L2880Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2880TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2881 -/

def L2881Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2881Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2881Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2881Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L2881Cert : NLICert6 := mkRad2Cert L2881Lo L2881Hi L2881Cq L2881Wq

def L2881W : Fin 6 → PInt := rad2W L2881Cert

theorem L2881W_le : ∀ i, (L2881Cert.wq i).toQ ≤ (L2881W i).toQ := rad2W_le _

theorem L2881W_nonneg : ∀ i, 0 ≤ (L2881Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2881Wq i).toQ := by fin_cases i <;> norm_num [L2881Wq, QR.toQ]
  exact h

theorem L2881Shape : L2881Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2881Hlo : ∀ i, ((L2881Lo i).toQ : ℝ) ≤ ((L2881Cq i).toQ : ℝ) := by
  intro i
  have h : (L2881Lo i).toQ ≤ (L2881Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2881Hhi : ∀ i, ((L2881Cq i).toQ : ℝ) ≤ ((L2881Hi i).toQ : ℝ) := by
  intro i
  have h : (L2881Cq i).toQ ≤ (L2881Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2881Hwlo : ∀ i, ((L2881Cq i).toQ : ℝ) - ((L2881Lo i).toQ : ℝ) ≤ ((L2881Wq i).toQ : ℝ) := by
  intro i
  have h : (L2881Cq i).toQ - (L2881Lo i).toQ ≤ (L2881Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2881Hwhi : ∀ i, ((L2881Hi i).toQ : ℝ) - ((L2881Cq i).toQ : ℝ) ≤ ((L2881Wq i).toQ : ℝ) := by
  intro i
  have h : (L2881Hi i).toQ - (L2881Cq i).toQ ≤ (L2881Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2881Ctx : NLCtx L2881Cert :=
  mkCtx L2881Cert L2881Hlo L2881Hhi L2881Hwlo L2881Hwhi

/-- **The packed terminal accepts `L2881`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2881Term : pCheckTerm L2881W L2881Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2881TermPos : ∀ x ∈ L2881Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2881Ctx) L2881W_le L2881W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2881Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2881Shape pshapes_len)
    L2881Shape hpos hfoldPS L2881Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2881Bank {x : Fin 6 → ℝ} (hx : x ∈ L2881Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2881TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2882 -/

def L2882Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2882Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(15397 : Int), 6249⟩]
def L2882Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(120279 : Int), 49999⟩]
def L2882Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 49999⟩]

def L2882Cert : NLICert6 := mkRad2Cert L2882Lo L2882Hi L2882Cq L2882Wq

def L2882W : Fin 6 → PInt := rad2W L2882Cert

theorem L2882W_le : ∀ i, (L2882Cert.wq i).toQ ≤ (L2882W i).toQ := rad2W_le _

theorem L2882W_nonneg : ∀ i, 0 ≤ (L2882Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2882Wq i).toQ := by fin_cases i <;> norm_num [L2882Wq, QR.toQ]
  exact h

theorem L2882Shape : L2882Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2882Hlo : ∀ i, ((L2882Lo i).toQ : ℝ) ≤ ((L2882Cq i).toQ : ℝ) := by
  intro i
  have h : (L2882Lo i).toQ ≤ (L2882Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2882Hhi : ∀ i, ((L2882Cq i).toQ : ℝ) ≤ ((L2882Hi i).toQ : ℝ) := by
  intro i
  have h : (L2882Cq i).toQ ≤ (L2882Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2882Hwlo : ∀ i, ((L2882Cq i).toQ : ℝ) - ((L2882Lo i).toQ : ℝ) ≤ ((L2882Wq i).toQ : ℝ) := by
  intro i
  have h : (L2882Cq i).toQ - (L2882Lo i).toQ ≤ (L2882Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2882Hwhi : ∀ i, ((L2882Hi i).toQ : ℝ) - ((L2882Cq i).toQ : ℝ) ≤ ((L2882Wq i).toQ : ℝ) := by
  intro i
  have h : (L2882Hi i).toQ - (L2882Cq i).toQ ≤ (L2882Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2882Ctx : NLCtx L2882Cert :=
  mkCtx L2882Cert L2882Hlo L2882Hhi L2882Hwlo L2882Hwhi

/-- **The packed terminal accepts `L2882`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2882Term : pCheckTerm L2882W L2882Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2882TermPos : ∀ x ∈ L2882Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2882Ctx) L2882W_le L2882W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2882Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2882Shape pshapes_len)
    L2882Shape hpos hfoldPS L2882Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2882Bank {x : Fin 6 → ℝ} (hx : x ∈ L2882Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2882TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2883 -/

def L2883Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2883Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2883Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2883Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2883Cert : NLICert6 := mkRad2Cert L2883Lo L2883Hi L2883Cq L2883Wq

def L2883W : Fin 6 → PInt := rad2W L2883Cert

theorem L2883W_le : ∀ i, (L2883Cert.wq i).toQ ≤ (L2883W i).toQ := rad2W_le _

theorem L2883W_nonneg : ∀ i, 0 ≤ (L2883Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2883Wq i).toQ := by fin_cases i <;> norm_num [L2883Wq, QR.toQ]
  exact h

theorem L2883Shape : L2883Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2883Hlo : ∀ i, ((L2883Lo i).toQ : ℝ) ≤ ((L2883Cq i).toQ : ℝ) := by
  intro i
  have h : (L2883Lo i).toQ ≤ (L2883Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2883Hhi : ∀ i, ((L2883Cq i).toQ : ℝ) ≤ ((L2883Hi i).toQ : ℝ) := by
  intro i
  have h : (L2883Cq i).toQ ≤ (L2883Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2883Hwlo : ∀ i, ((L2883Cq i).toQ : ℝ) - ((L2883Lo i).toQ : ℝ) ≤ ((L2883Wq i).toQ : ℝ) := by
  intro i
  have h : (L2883Cq i).toQ - (L2883Lo i).toQ ≤ (L2883Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2883Hwhi : ∀ i, ((L2883Hi i).toQ : ℝ) - ((L2883Cq i).toQ : ℝ) ≤ ((L2883Wq i).toQ : ℝ) := by
  intro i
  have h : (L2883Hi i).toQ - (L2883Cq i).toQ ≤ (L2883Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2883Ctx : NLCtx L2883Cert :=
  mkCtx L2883Cert L2883Hlo L2883Hhi L2883Hwlo L2883Hwhi

/-- **The packed terminal accepts `L2883`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2883Term : pCheckTerm L2883W L2883Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2883TermPos : ∀ x ∈ L2883Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2883Ctx) L2883W_le L2883W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2883Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2883Shape pshapes_len)
    L2883Shape hpos hfoldPS L2883Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2883Bank {x : Fin 6 → ℝ} (hx : x ∈ L2883Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2883TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2884 -/

def L2884Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2884Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2884Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2884Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2884Cert : NLICert6 := mkRad2Cert L2884Lo L2884Hi L2884Cq L2884Wq

def L2884W : Fin 6 → PInt := rad2W L2884Cert

theorem L2884W_le : ∀ i, (L2884Cert.wq i).toQ ≤ (L2884W i).toQ := rad2W_le _

theorem L2884W_nonneg : ∀ i, 0 ≤ (L2884Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2884Wq i).toQ := by fin_cases i <;> norm_num [L2884Wq, QR.toQ]
  exact h

theorem L2884Shape : L2884Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2884Hlo : ∀ i, ((L2884Lo i).toQ : ℝ) ≤ ((L2884Cq i).toQ : ℝ) := by
  intro i
  have h : (L2884Lo i).toQ ≤ (L2884Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2884Hhi : ∀ i, ((L2884Cq i).toQ : ℝ) ≤ ((L2884Hi i).toQ : ℝ) := by
  intro i
  have h : (L2884Cq i).toQ ≤ (L2884Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2884Hwlo : ∀ i, ((L2884Cq i).toQ : ℝ) - ((L2884Lo i).toQ : ℝ) ≤ ((L2884Wq i).toQ : ℝ) := by
  intro i
  have h : (L2884Cq i).toQ - (L2884Lo i).toQ ≤ (L2884Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2884Hwhi : ∀ i, ((L2884Hi i).toQ : ℝ) - ((L2884Cq i).toQ : ℝ) ≤ ((L2884Wq i).toQ : ℝ) := by
  intro i
  have h : (L2884Hi i).toQ - (L2884Cq i).toQ ≤ (L2884Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2884Ctx : NLCtx L2884Cert :=
  mkCtx L2884Cert L2884Hlo L2884Hhi L2884Hwlo L2884Hwhi

/-- **The packed terminal accepts `L2884`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2884Term : pCheckTerm L2884W L2884Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2884TermPos : ∀ x ∈ L2884Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2884Ctx) L2884W_le L2884W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2884Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2884Shape pshapes_len)
    L2884Shape hpos hfoldPS L2884Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2884Bank {x : Fin 6 → ℝ} (hx : x ∈ L2884Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2884TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2885 -/

def L2885Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2885Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2885Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2885Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2885Cert : NLICert6 := mkRad2Cert L2885Lo L2885Hi L2885Cq L2885Wq

def L2885W : Fin 6 → PInt := rad2W L2885Cert

theorem L2885W_le : ∀ i, (L2885Cert.wq i).toQ ≤ (L2885W i).toQ := rad2W_le _

theorem L2885W_nonneg : ∀ i, 0 ≤ (L2885Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2885Wq i).toQ := by fin_cases i <;> norm_num [L2885Wq, QR.toQ]
  exact h

theorem L2885Shape : L2885Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2885Hlo : ∀ i, ((L2885Lo i).toQ : ℝ) ≤ ((L2885Cq i).toQ : ℝ) := by
  intro i
  have h : (L2885Lo i).toQ ≤ (L2885Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2885Hhi : ∀ i, ((L2885Cq i).toQ : ℝ) ≤ ((L2885Hi i).toQ : ℝ) := by
  intro i
  have h : (L2885Cq i).toQ ≤ (L2885Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2885Hwlo : ∀ i, ((L2885Cq i).toQ : ℝ) - ((L2885Lo i).toQ : ℝ) ≤ ((L2885Wq i).toQ : ℝ) := by
  intro i
  have h : (L2885Cq i).toQ - (L2885Lo i).toQ ≤ (L2885Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2885Hwhi : ∀ i, ((L2885Hi i).toQ : ℝ) - ((L2885Cq i).toQ : ℝ) ≤ ((L2885Wq i).toQ : ℝ) := by
  intro i
  have h : (L2885Hi i).toQ - (L2885Cq i).toQ ≤ (L2885Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2885Ctx : NLCtx L2885Cert :=
  mkCtx L2885Cert L2885Hlo L2885Hhi L2885Hwlo L2885Hwhi

/-- **The packed terminal accepts `L2885`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2885Term : pCheckTerm L2885W L2885Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2885TermPos : ∀ x ∈ L2885Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2885Ctx) L2885W_le L2885W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2885Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2885Shape pshapes_len)
    L2885Shape hpos hfoldPS L2885Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2885Bank {x : Fin 6 → ℝ} (hx : x ∈ L2885Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2885TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2886 -/

def L2886Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2886Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2886Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2886Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2886Cert : NLICert6 := mkRad2Cert L2886Lo L2886Hi L2886Cq L2886Wq

def L2886W : Fin 6 → PInt := rad2W L2886Cert

theorem L2886W_le : ∀ i, (L2886Cert.wq i).toQ ≤ (L2886W i).toQ := rad2W_le _

theorem L2886W_nonneg : ∀ i, 0 ≤ (L2886Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2886Wq i).toQ := by fin_cases i <;> norm_num [L2886Wq, QR.toQ]
  exact h

theorem L2886Shape : L2886Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2886Hlo : ∀ i, ((L2886Lo i).toQ : ℝ) ≤ ((L2886Cq i).toQ : ℝ) := by
  intro i
  have h : (L2886Lo i).toQ ≤ (L2886Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2886Hhi : ∀ i, ((L2886Cq i).toQ : ℝ) ≤ ((L2886Hi i).toQ : ℝ) := by
  intro i
  have h : (L2886Cq i).toQ ≤ (L2886Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2886Hwlo : ∀ i, ((L2886Cq i).toQ : ℝ) - ((L2886Lo i).toQ : ℝ) ≤ ((L2886Wq i).toQ : ℝ) := by
  intro i
  have h : (L2886Cq i).toQ - (L2886Lo i).toQ ≤ (L2886Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2886Hwhi : ∀ i, ((L2886Hi i).toQ : ℝ) - ((L2886Cq i).toQ : ℝ) ≤ ((L2886Wq i).toQ : ℝ) := by
  intro i
  have h : (L2886Hi i).toQ - (L2886Cq i).toQ ≤ (L2886Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2886Ctx : NLCtx L2886Cert :=
  mkCtx L2886Cert L2886Hlo L2886Hhi L2886Hwlo L2886Hwhi

/-- **The packed terminal accepts `L2886`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2886Term : pCheckTerm L2886W L2886Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2886TermPos : ∀ x ∈ L2886Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2886Ctx) L2886W_le L2886W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2886Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2886Shape pshapes_len)
    L2886Shape hpos hfoldPS L2886Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2886Bank {x : Fin 6 → ℝ} (hx : x ∈ L2886Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2886TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2887 -/

def L2887Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2887Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2887Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2887Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2887Cert : NLICert6 := mkRad2Cert L2887Lo L2887Hi L2887Cq L2887Wq

def L2887W : Fin 6 → PInt := rad2W L2887Cert

theorem L2887W_le : ∀ i, (L2887Cert.wq i).toQ ≤ (L2887W i).toQ := rad2W_le _

theorem L2887W_nonneg : ∀ i, 0 ≤ (L2887Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2887Wq i).toQ := by fin_cases i <;> norm_num [L2887Wq, QR.toQ]
  exact h

theorem L2887Shape : L2887Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2887Hlo : ∀ i, ((L2887Lo i).toQ : ℝ) ≤ ((L2887Cq i).toQ : ℝ) := by
  intro i
  have h : (L2887Lo i).toQ ≤ (L2887Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2887Hhi : ∀ i, ((L2887Cq i).toQ : ℝ) ≤ ((L2887Hi i).toQ : ℝ) := by
  intro i
  have h : (L2887Cq i).toQ ≤ (L2887Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2887Hwlo : ∀ i, ((L2887Cq i).toQ : ℝ) - ((L2887Lo i).toQ : ℝ) ≤ ((L2887Wq i).toQ : ℝ) := by
  intro i
  have h : (L2887Cq i).toQ - (L2887Lo i).toQ ≤ (L2887Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2887Hwhi : ∀ i, ((L2887Hi i).toQ : ℝ) - ((L2887Cq i).toQ : ℝ) ≤ ((L2887Wq i).toQ : ℝ) := by
  intro i
  have h : (L2887Hi i).toQ - (L2887Cq i).toQ ≤ (L2887Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2887Ctx : NLCtx L2887Cert :=
  mkCtx L2887Cert L2887Hlo L2887Hhi L2887Hwlo L2887Hwhi

/-- **The packed terminal accepts `L2887`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2887Term : pCheckTerm L2887W L2887Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2887TermPos : ∀ x ∈ L2887Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2887Ctx) L2887W_le L2887W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2887Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2887Shape pshapes_len)
    L2887Shape hpos hfoldPS L2887Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2887Bank {x : Fin 6 → ℝ} (hx : x ∈ L2887Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2887TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2888 -/

def L2888Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2888Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2888Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2888Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2888Cert : NLICert6 := mkRad2Cert L2888Lo L2888Hi L2888Cq L2888Wq

def L2888W : Fin 6 → PInt := rad2W L2888Cert

theorem L2888W_le : ∀ i, (L2888Cert.wq i).toQ ≤ (L2888W i).toQ := rad2W_le _

theorem L2888W_nonneg : ∀ i, 0 ≤ (L2888Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2888Wq i).toQ := by fin_cases i <;> norm_num [L2888Wq, QR.toQ]
  exact h

theorem L2888Shape : L2888Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2888Hlo : ∀ i, ((L2888Lo i).toQ : ℝ) ≤ ((L2888Cq i).toQ : ℝ) := by
  intro i
  have h : (L2888Lo i).toQ ≤ (L2888Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2888Hhi : ∀ i, ((L2888Cq i).toQ : ℝ) ≤ ((L2888Hi i).toQ : ℝ) := by
  intro i
  have h : (L2888Cq i).toQ ≤ (L2888Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2888Hwlo : ∀ i, ((L2888Cq i).toQ : ℝ) - ((L2888Lo i).toQ : ℝ) ≤ ((L2888Wq i).toQ : ℝ) := by
  intro i
  have h : (L2888Cq i).toQ - (L2888Lo i).toQ ≤ (L2888Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2888Hwhi : ∀ i, ((L2888Hi i).toQ : ℝ) - ((L2888Cq i).toQ : ℝ) ≤ ((L2888Wq i).toQ : ℝ) := by
  intro i
  have h : (L2888Hi i).toQ - (L2888Cq i).toQ ≤ (L2888Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2888Ctx : NLCtx L2888Cert :=
  mkCtx L2888Cert L2888Hlo L2888Hhi L2888Hwlo L2888Hwhi

/-- **The packed terminal accepts `L2888`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2888Term : pCheckTerm L2888W L2888Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2888TermPos : ∀ x ∈ L2888Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2888Ctx) L2888W_le L2888W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2888Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2888Shape pshapes_len)
    L2888Shape hpos hfoldPS L2888Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2888Bank {x : Fin 6 → ℝ} (hx : x ∈ L2888Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2888TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2889 -/

def L2889Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2889Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2889Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2889Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2889Cert : NLICert6 := mkRad2Cert L2889Lo L2889Hi L2889Cq L2889Wq

def L2889W : Fin 6 → PInt := rad2W L2889Cert

theorem L2889W_le : ∀ i, (L2889Cert.wq i).toQ ≤ (L2889W i).toQ := rad2W_le _

theorem L2889W_nonneg : ∀ i, 0 ≤ (L2889Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2889Wq i).toQ := by fin_cases i <;> norm_num [L2889Wq, QR.toQ]
  exact h

theorem L2889Shape : L2889Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2889Hlo : ∀ i, ((L2889Lo i).toQ : ℝ) ≤ ((L2889Cq i).toQ : ℝ) := by
  intro i
  have h : (L2889Lo i).toQ ≤ (L2889Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2889Hhi : ∀ i, ((L2889Cq i).toQ : ℝ) ≤ ((L2889Hi i).toQ : ℝ) := by
  intro i
  have h : (L2889Cq i).toQ ≤ (L2889Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2889Hwlo : ∀ i, ((L2889Cq i).toQ : ℝ) - ((L2889Lo i).toQ : ℝ) ≤ ((L2889Wq i).toQ : ℝ) := by
  intro i
  have h : (L2889Cq i).toQ - (L2889Lo i).toQ ≤ (L2889Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2889Hwhi : ∀ i, ((L2889Hi i).toQ : ℝ) - ((L2889Cq i).toQ : ℝ) ≤ ((L2889Wq i).toQ : ℝ) := by
  intro i
  have h : (L2889Hi i).toQ - (L2889Cq i).toQ ≤ (L2889Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2889Ctx : NLCtx L2889Cert :=
  mkCtx L2889Cert L2889Hlo L2889Hhi L2889Hwlo L2889Hwhi

/-- **The packed terminal accepts `L2889`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2889Term : pCheckTerm L2889W L2889Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2889TermPos : ∀ x ∈ L2889Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2889Ctx) L2889W_le L2889W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2889Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2889Shape pshapes_len)
    L2889Shape hpos hfoldPS L2889Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2889Bank {x : Fin 6 → ℝ} (hx : x ∈ L2889Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2889TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2890 -/

def L2890Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2890Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2890Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13365017 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2890Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2890Cert : NLICert6 := mkRad2Cert L2890Lo L2890Hi L2890Cq L2890Wq

def L2890W : Fin 6 → PInt := rad2W L2890Cert

theorem L2890W_le : ∀ i, (L2890Cert.wq i).toQ ≤ (L2890W i).toQ := rad2W_le _

theorem L2890W_nonneg : ∀ i, 0 ≤ (L2890Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2890Wq i).toQ := by fin_cases i <;> norm_num [L2890Wq, QR.toQ]
  exact h

theorem L2890Shape : L2890Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2890Hlo : ∀ i, ((L2890Lo i).toQ : ℝ) ≤ ((L2890Cq i).toQ : ℝ) := by
  intro i
  have h : (L2890Lo i).toQ ≤ (L2890Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2890Hhi : ∀ i, ((L2890Cq i).toQ : ℝ) ≤ ((L2890Hi i).toQ : ℝ) := by
  intro i
  have h : (L2890Cq i).toQ ≤ (L2890Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2890Hwlo : ∀ i, ((L2890Cq i).toQ : ℝ) - ((L2890Lo i).toQ : ℝ) ≤ ((L2890Wq i).toQ : ℝ) := by
  intro i
  have h : (L2890Cq i).toQ - (L2890Lo i).toQ ≤ (L2890Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2890Hwhi : ∀ i, ((L2890Hi i).toQ : ℝ) - ((L2890Cq i).toQ : ℝ) ≤ ((L2890Wq i).toQ : ℝ) := by
  intro i
  have h : (L2890Hi i).toQ - (L2890Cq i).toQ ≤ (L2890Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2890Ctx : NLCtx L2890Cert :=
  mkCtx L2890Cert L2890Hlo L2890Hhi L2890Hwlo L2890Hwhi

/-- **The packed terminal accepts `L2890`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2890Term : pCheckTerm L2890W L2890Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2890TermPos : ∀ x ∈ L2890Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2890Ctx) L2890W_le L2890W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2890Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2890Shape pshapes_len)
    L2890Shape hpos hfoldPS L2890Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2890Bank {x : Fin 6 → ℝ} (hx : x ∈ L2890Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2890TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2891 -/

def L2891Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2891Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2891Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(13587051 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2891Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2891Cert : NLICert6 := mkRad2Cert L2891Lo L2891Hi L2891Cq L2891Wq

def L2891W : Fin 6 → PInt := rad2W L2891Cert

theorem L2891W_le : ∀ i, (L2891Cert.wq i).toQ ≤ (L2891W i).toQ := rad2W_le _

theorem L2891W_nonneg : ∀ i, 0 ≤ (L2891Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2891Wq i).toQ := by fin_cases i <;> norm_num [L2891Wq, QR.toQ]
  exact h

theorem L2891Shape : L2891Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2891Hlo : ∀ i, ((L2891Lo i).toQ : ℝ) ≤ ((L2891Cq i).toQ : ℝ) := by
  intro i
  have h : (L2891Lo i).toQ ≤ (L2891Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2891Hhi : ∀ i, ((L2891Cq i).toQ : ℝ) ≤ ((L2891Hi i).toQ : ℝ) := by
  intro i
  have h : (L2891Cq i).toQ ≤ (L2891Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2891Hwlo : ∀ i, ((L2891Cq i).toQ : ℝ) - ((L2891Lo i).toQ : ℝ) ≤ ((L2891Wq i).toQ : ℝ) := by
  intro i
  have h : (L2891Cq i).toQ - (L2891Lo i).toQ ≤ (L2891Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2891Hwhi : ∀ i, ((L2891Hi i).toQ : ℝ) - ((L2891Cq i).toQ : ℝ) ≤ ((L2891Wq i).toQ : ℝ) := by
  intro i
  have h : (L2891Hi i).toQ - (L2891Cq i).toQ ≤ (L2891Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2891Ctx : NLCtx L2891Cert :=
  mkCtx L2891Cert L2891Hlo L2891Hhi L2891Hwlo L2891Hwhi

/-- **The packed terminal accepts `L2891`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2891Term : pCheckTerm L2891W L2891Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2891TermPos : ∀ x ∈ L2891Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2891Ctx) L2891W_le L2891W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2891Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2891Shape pshapes_len)
    L2891Shape hpos hfoldPS L2891Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2891Bank {x : Fin 6 → ℝ} (hx : x ∈ L2891Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2891TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2892 -/

def L2892Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2892Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2892Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2892Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2892Cert : NLICert6 := mkRad2Cert L2892Lo L2892Hi L2892Cq L2892Wq

def L2892W : Fin 6 → PInt := rad2W L2892Cert

theorem L2892W_le : ∀ i, (L2892Cert.wq i).toQ ≤ (L2892W i).toQ := rad2W_le _

theorem L2892W_nonneg : ∀ i, 0 ≤ (L2892Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2892Wq i).toQ := by fin_cases i <;> norm_num [L2892Wq, QR.toQ]
  exact h

theorem L2892Shape : L2892Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2892Hlo : ∀ i, ((L2892Lo i).toQ : ℝ) ≤ ((L2892Cq i).toQ : ℝ) := by
  intro i
  have h : (L2892Lo i).toQ ≤ (L2892Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2892Hhi : ∀ i, ((L2892Cq i).toQ : ℝ) ≤ ((L2892Hi i).toQ : ℝ) := by
  intro i
  have h : (L2892Cq i).toQ ≤ (L2892Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2892Hwlo : ∀ i, ((L2892Cq i).toQ : ℝ) - ((L2892Lo i).toQ : ℝ) ≤ ((L2892Wq i).toQ : ℝ) := by
  intro i
  have h : (L2892Cq i).toQ - (L2892Lo i).toQ ≤ (L2892Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2892Hwhi : ∀ i, ((L2892Hi i).toQ : ℝ) - ((L2892Cq i).toQ : ℝ) ≤ ((L2892Wq i).toQ : ℝ) := by
  intro i
  have h : (L2892Hi i).toQ - (L2892Cq i).toQ ≤ (L2892Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2892Ctx : NLCtx L2892Cert :=
  mkCtx L2892Cert L2892Hlo L2892Hhi L2892Hwlo L2892Hwhi

/-- **The packed terminal accepts `L2892`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2892Term : pCheckTerm L2892W L2892Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2892TermPos : ∀ x ∈ L2892Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2892Ctx) L2892W_le L2892W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2892Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2892Shape pshapes_len)
    L2892Shape hpos hfoldPS L2892Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2892Bank {x : Fin 6 → ℝ} (hx : x ∈ L2892Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2892TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2893 -/

def L2893Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2893Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(58691 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L2893Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2893Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2893Cert : NLICert6 := mkRad2Cert L2893Lo L2893Hi L2893Cq L2893Wq

def L2893W : Fin 6 → PInt := rad2W L2893Cert

theorem L2893W_le : ∀ i, (L2893Cert.wq i).toQ ≤ (L2893W i).toQ := rad2W_le _

theorem L2893W_nonneg : ∀ i, 0 ≤ (L2893Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2893Wq i).toQ := by fin_cases i <;> norm_num [L2893Wq, QR.toQ]
  exact h

theorem L2893Shape : L2893Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2893Hlo : ∀ i, ((L2893Lo i).toQ : ℝ) ≤ ((L2893Cq i).toQ : ℝ) := by
  intro i
  have h : (L2893Lo i).toQ ≤ (L2893Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2893Hhi : ∀ i, ((L2893Cq i).toQ : ℝ) ≤ ((L2893Hi i).toQ : ℝ) := by
  intro i
  have h : (L2893Cq i).toQ ≤ (L2893Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2893Hwlo : ∀ i, ((L2893Cq i).toQ : ℝ) - ((L2893Lo i).toQ : ℝ) ≤ ((L2893Wq i).toQ : ℝ) := by
  intro i
  have h : (L2893Cq i).toQ - (L2893Lo i).toQ ≤ (L2893Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2893Hwhi : ∀ i, ((L2893Hi i).toQ : ℝ) - ((L2893Cq i).toQ : ℝ) ≤ ((L2893Wq i).toQ : ℝ) := by
  intro i
  have h : (L2893Hi i).toQ - (L2893Cq i).toQ ≤ (L2893Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2893Ctx : NLCtx L2893Cert :=
  mkCtx L2893Cert L2893Hlo L2893Hhi L2893Hwlo L2893Hwhi

/-- **The packed terminal accepts `L2893`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2893Term : pCheckTerm L2893W L2893Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2893TermPos : ∀ x ∈ L2893Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2893Ctx) L2893W_le L2893W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2893Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2893Shape pshapes_len)
    L2893Shape hpos hfoldPS L2893Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2893Bank {x : Fin 6 → ℝ} (hx : x ∈ L2893Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2893TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2894 -/

def L2894Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2894Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2894Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2894Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2894Cert : NLICert6 := mkRad2Cert L2894Lo L2894Hi L2894Cq L2894Wq

def L2894W : Fin 6 → PInt := rad2W L2894Cert

theorem L2894W_le : ∀ i, (L2894Cert.wq i).toQ ≤ (L2894W i).toQ := rad2W_le _

theorem L2894W_nonneg : ∀ i, 0 ≤ (L2894Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2894Wq i).toQ := by fin_cases i <;> norm_num [L2894Wq, QR.toQ]
  exact h

theorem L2894Shape : L2894Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2894Hlo : ∀ i, ((L2894Lo i).toQ : ℝ) ≤ ((L2894Cq i).toQ : ℝ) := by
  intro i
  have h : (L2894Lo i).toQ ≤ (L2894Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2894Hhi : ∀ i, ((L2894Cq i).toQ : ℝ) ≤ ((L2894Hi i).toQ : ℝ) := by
  intro i
  have h : (L2894Cq i).toQ ≤ (L2894Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2894Hwlo : ∀ i, ((L2894Cq i).toQ : ℝ) - ((L2894Lo i).toQ : ℝ) ≤ ((L2894Wq i).toQ : ℝ) := by
  intro i
  have h : (L2894Cq i).toQ - (L2894Lo i).toQ ≤ (L2894Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2894Hwhi : ∀ i, ((L2894Hi i).toQ : ℝ) - ((L2894Cq i).toQ : ℝ) ≤ ((L2894Wq i).toQ : ℝ) := by
  intro i
  have h : (L2894Hi i).toQ - (L2894Cq i).toQ ≤ (L2894Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2894Ctx : NLCtx L2894Cert :=
  mkCtx L2894Cert L2894Hlo L2894Hhi L2894Hwlo L2894Hwhi

/-- **The packed terminal accepts `L2894`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2894Term : pCheckTerm L2894W L2894Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2894TermPos : ∀ x ∈ L2894Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2894Ctx) L2894W_le L2894W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2894Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2894Shape pshapes_len)
    L2894Shape hpos hfoldPS L2894Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2894Bank {x : Fin 6 → ℝ} (hx : x ∈ L2894Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2894TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2895 -/

def L2895Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2895Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2895Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2895Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2895Cert : NLICert6 := mkRad2Cert L2895Lo L2895Hi L2895Cq L2895Wq

def L2895W : Fin 6 → PInt := rad2W L2895Cert

theorem L2895W_le : ∀ i, (L2895Cert.wq i).toQ ≤ (L2895W i).toQ := rad2W_le _

theorem L2895W_nonneg : ∀ i, 0 ≤ (L2895Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2895Wq i).toQ := by fin_cases i <;> norm_num [L2895Wq, QR.toQ]
  exact h

theorem L2895Shape : L2895Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2895Hlo : ∀ i, ((L2895Lo i).toQ : ℝ) ≤ ((L2895Cq i).toQ : ℝ) := by
  intro i
  have h : (L2895Lo i).toQ ≤ (L2895Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2895Hhi : ∀ i, ((L2895Cq i).toQ : ℝ) ≤ ((L2895Hi i).toQ : ℝ) := by
  intro i
  have h : (L2895Cq i).toQ ≤ (L2895Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2895Hwlo : ∀ i, ((L2895Cq i).toQ : ℝ) - ((L2895Lo i).toQ : ℝ) ≤ ((L2895Wq i).toQ : ℝ) := by
  intro i
  have h : (L2895Cq i).toQ - (L2895Lo i).toQ ≤ (L2895Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2895Hwhi : ∀ i, ((L2895Hi i).toQ : ℝ) - ((L2895Cq i).toQ : ℝ) ≤ ((L2895Wq i).toQ : ℝ) := by
  intro i
  have h : (L2895Hi i).toQ - (L2895Cq i).toQ ≤ (L2895Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2895Ctx : NLCtx L2895Cert :=
  mkCtx L2895Cert L2895Hlo L2895Hhi L2895Hwlo L2895Hwhi

/-- **The packed terminal accepts `L2895`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2895Term : pCheckTerm L2895W L2895Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2895TermPos : ∀ x ∈ L2895Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2895Ctx) L2895W_le L2895W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2895Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2895Shape pshapes_len)
    L2895Shape hpos hfoldPS L2895Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2895Bank {x : Fin 6 → ℝ} (hx : x ∈ L2895Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2895TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
