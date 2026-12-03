/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_132 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2112 -/

def L2112Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2112Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2112Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2112Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2112Cert : NLICert6 := mkRad2Cert L2112Lo L2112Hi L2112Cq L2112Wq

def L2112W : Fin 6 → PInt := rad2W L2112Cert

theorem L2112W_le : ∀ i, (L2112Cert.wq i).toQ ≤ (L2112W i).toQ := rad2W_le _

theorem L2112W_nonneg : ∀ i, 0 ≤ (L2112Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2112Wq i).toQ := by fin_cases i <;> norm_num [L2112Wq, QR.toQ]
  exact h

theorem L2112Shape : L2112Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2112Hlo : ∀ i, ((L2112Lo i).toQ : ℝ) ≤ ((L2112Cq i).toQ : ℝ) := by
  intro i
  have h : (L2112Lo i).toQ ≤ (L2112Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2112Hhi : ∀ i, ((L2112Cq i).toQ : ℝ) ≤ ((L2112Hi i).toQ : ℝ) := by
  intro i
  have h : (L2112Cq i).toQ ≤ (L2112Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2112Hwlo : ∀ i, ((L2112Cq i).toQ : ℝ) - ((L2112Lo i).toQ : ℝ) ≤ ((L2112Wq i).toQ : ℝ) := by
  intro i
  have h : (L2112Cq i).toQ - (L2112Lo i).toQ ≤ (L2112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2112Hwhi : ∀ i, ((L2112Hi i).toQ : ℝ) - ((L2112Cq i).toQ : ℝ) ≤ ((L2112Wq i).toQ : ℝ) := by
  intro i
  have h : (L2112Hi i).toQ - (L2112Cq i).toQ ≤ (L2112Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2112Ctx : NLCtx L2112Cert :=
  mkCtx L2112Cert L2112Hlo L2112Hhi L2112Hwlo L2112Hwhi

/-- **The packed terminal accepts `L2112`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2112Term : pCheckTerm L2112W L2112Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2112TermPos : ∀ x ∈ L2112Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2112Ctx) L2112W_le L2112W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2112Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2112Shape pshapes_len)
    L2112Shape hpos hfoldPS L2112Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2112Bank {x : Fin 6 → ℝ} (hx : x ∈ L2112Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2112TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2113 -/

def L2113Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2113Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2113Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2113Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2113Cert : NLICert6 := mkRad2Cert L2113Lo L2113Hi L2113Cq L2113Wq

def L2113W : Fin 6 → PInt := rad2W L2113Cert

theorem L2113W_le : ∀ i, (L2113Cert.wq i).toQ ≤ (L2113W i).toQ := rad2W_le _

theorem L2113W_nonneg : ∀ i, 0 ≤ (L2113Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2113Wq i).toQ := by fin_cases i <;> norm_num [L2113Wq, QR.toQ]
  exact h

theorem L2113Shape : L2113Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2113Hlo : ∀ i, ((L2113Lo i).toQ : ℝ) ≤ ((L2113Cq i).toQ : ℝ) := by
  intro i
  have h : (L2113Lo i).toQ ≤ (L2113Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2113Hhi : ∀ i, ((L2113Cq i).toQ : ℝ) ≤ ((L2113Hi i).toQ : ℝ) := by
  intro i
  have h : (L2113Cq i).toQ ≤ (L2113Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2113Hwlo : ∀ i, ((L2113Cq i).toQ : ℝ) - ((L2113Lo i).toQ : ℝ) ≤ ((L2113Wq i).toQ : ℝ) := by
  intro i
  have h : (L2113Cq i).toQ - (L2113Lo i).toQ ≤ (L2113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2113Hwhi : ∀ i, ((L2113Hi i).toQ : ℝ) - ((L2113Cq i).toQ : ℝ) ≤ ((L2113Wq i).toQ : ℝ) := by
  intro i
  have h : (L2113Hi i).toQ - (L2113Cq i).toQ ≤ (L2113Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2113Ctx : NLCtx L2113Cert :=
  mkCtx L2113Cert L2113Hlo L2113Hhi L2113Hwlo L2113Hwhi

/-- **The packed terminal accepts `L2113`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2113Term : pCheckTerm L2113W L2113Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2113TermPos : ∀ x ∈ L2113Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2113Ctx) L2113W_le L2113W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2113Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2113Shape pshapes_len)
    L2113Shape hpos hfoldPS L2113Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2113Bank {x : Fin 6 → ℝ} (hx : x ∈ L2113Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2113TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2114 -/

def L2114Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2114Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2114Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2114Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2114Cert : NLICert6 := mkRad2Cert L2114Lo L2114Hi L2114Cq L2114Wq

def L2114W : Fin 6 → PInt := rad2W L2114Cert

theorem L2114W_le : ∀ i, (L2114Cert.wq i).toQ ≤ (L2114W i).toQ := rad2W_le _

theorem L2114W_nonneg : ∀ i, 0 ≤ (L2114Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2114Wq i).toQ := by fin_cases i <;> norm_num [L2114Wq, QR.toQ]
  exact h

theorem L2114Shape : L2114Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2114Hlo : ∀ i, ((L2114Lo i).toQ : ℝ) ≤ ((L2114Cq i).toQ : ℝ) := by
  intro i
  have h : (L2114Lo i).toQ ≤ (L2114Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2114Hhi : ∀ i, ((L2114Cq i).toQ : ℝ) ≤ ((L2114Hi i).toQ : ℝ) := by
  intro i
  have h : (L2114Cq i).toQ ≤ (L2114Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2114Hwlo : ∀ i, ((L2114Cq i).toQ : ℝ) - ((L2114Lo i).toQ : ℝ) ≤ ((L2114Wq i).toQ : ℝ) := by
  intro i
  have h : (L2114Cq i).toQ - (L2114Lo i).toQ ≤ (L2114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2114Hwhi : ∀ i, ((L2114Hi i).toQ : ℝ) - ((L2114Cq i).toQ : ℝ) ≤ ((L2114Wq i).toQ : ℝ) := by
  intro i
  have h : (L2114Hi i).toQ - (L2114Cq i).toQ ≤ (L2114Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2114Ctx : NLCtx L2114Cert :=
  mkCtx L2114Cert L2114Hlo L2114Hhi L2114Hwlo L2114Hwhi

/-- **The packed terminal accepts `L2114`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2114Term : pCheckTerm L2114W L2114Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2114TermPos : ∀ x ∈ L2114Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2114Ctx) L2114W_le L2114W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2114Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2114Shape pshapes_len)
    L2114Shape hpos hfoldPS L2114Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2114Bank {x : Fin 6 → ℝ} (hx : x ∈ L2114Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2114TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2115 -/

def L2115Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2115Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2115Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2115Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2115Cert : NLICert6 := mkRad2Cert L2115Lo L2115Hi L2115Cq L2115Wq

def L2115W : Fin 6 → PInt := rad2W L2115Cert

theorem L2115W_le : ∀ i, (L2115Cert.wq i).toQ ≤ (L2115W i).toQ := rad2W_le _

theorem L2115W_nonneg : ∀ i, 0 ≤ (L2115Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2115Wq i).toQ := by fin_cases i <;> norm_num [L2115Wq, QR.toQ]
  exact h

theorem L2115Shape : L2115Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2115Hlo : ∀ i, ((L2115Lo i).toQ : ℝ) ≤ ((L2115Cq i).toQ : ℝ) := by
  intro i
  have h : (L2115Lo i).toQ ≤ (L2115Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2115Hhi : ∀ i, ((L2115Cq i).toQ : ℝ) ≤ ((L2115Hi i).toQ : ℝ) := by
  intro i
  have h : (L2115Cq i).toQ ≤ (L2115Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2115Hwlo : ∀ i, ((L2115Cq i).toQ : ℝ) - ((L2115Lo i).toQ : ℝ) ≤ ((L2115Wq i).toQ : ℝ) := by
  intro i
  have h : (L2115Cq i).toQ - (L2115Lo i).toQ ≤ (L2115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2115Hwhi : ∀ i, ((L2115Hi i).toQ : ℝ) - ((L2115Cq i).toQ : ℝ) ≤ ((L2115Wq i).toQ : ℝ) := by
  intro i
  have h : (L2115Hi i).toQ - (L2115Cq i).toQ ≤ (L2115Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2115Ctx : NLCtx L2115Cert :=
  mkCtx L2115Cert L2115Hlo L2115Hhi L2115Hwlo L2115Hwhi

/-- **The packed terminal accepts `L2115`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2115Term : pCheckTerm L2115W L2115Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2115TermPos : ∀ x ∈ L2115Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2115Ctx) L2115W_le L2115W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2115Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2115Shape pshapes_len)
    L2115Shape hpos hfoldPS L2115Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2115Bank {x : Fin 6 → ℝ} (hx : x ∈ L2115Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2115TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2116 -/

def L2116Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2116Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2116Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2116Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2116Cert : NLICert6 := mkRad2Cert L2116Lo L2116Hi L2116Cq L2116Wq

def L2116W : Fin 6 → PInt := rad2W L2116Cert

theorem L2116W_le : ∀ i, (L2116Cert.wq i).toQ ≤ (L2116W i).toQ := rad2W_le _

theorem L2116W_nonneg : ∀ i, 0 ≤ (L2116Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2116Wq i).toQ := by fin_cases i <;> norm_num [L2116Wq, QR.toQ]
  exact h

theorem L2116Shape : L2116Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2116Hlo : ∀ i, ((L2116Lo i).toQ : ℝ) ≤ ((L2116Cq i).toQ : ℝ) := by
  intro i
  have h : (L2116Lo i).toQ ≤ (L2116Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2116Hhi : ∀ i, ((L2116Cq i).toQ : ℝ) ≤ ((L2116Hi i).toQ : ℝ) := by
  intro i
  have h : (L2116Cq i).toQ ≤ (L2116Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2116Hwlo : ∀ i, ((L2116Cq i).toQ : ℝ) - ((L2116Lo i).toQ : ℝ) ≤ ((L2116Wq i).toQ : ℝ) := by
  intro i
  have h : (L2116Cq i).toQ - (L2116Lo i).toQ ≤ (L2116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2116Hwhi : ∀ i, ((L2116Hi i).toQ : ℝ) - ((L2116Cq i).toQ : ℝ) ≤ ((L2116Wq i).toQ : ℝ) := by
  intro i
  have h : (L2116Hi i).toQ - (L2116Cq i).toQ ≤ (L2116Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2116Ctx : NLCtx L2116Cert :=
  mkCtx L2116Cert L2116Hlo L2116Hhi L2116Hwlo L2116Hwhi

/-- **The packed terminal accepts `L2116`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2116Term : pCheckTerm L2116W L2116Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2116TermPos : ∀ x ∈ L2116Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2116Ctx) L2116W_le L2116W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2116Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2116Shape pshapes_len)
    L2116Shape hpos hfoldPS L2116Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2116Bank {x : Fin 6 → ℝ} (hx : x ∈ L2116Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2116TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2117 -/

def L2117Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2117Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2117Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2117Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2117Cert : NLICert6 := mkRad2Cert L2117Lo L2117Hi L2117Cq L2117Wq

def L2117W : Fin 6 → PInt := rad2W L2117Cert

theorem L2117W_le : ∀ i, (L2117Cert.wq i).toQ ≤ (L2117W i).toQ := rad2W_le _

theorem L2117W_nonneg : ∀ i, 0 ≤ (L2117Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2117Wq i).toQ := by fin_cases i <;> norm_num [L2117Wq, QR.toQ]
  exact h

theorem L2117Shape : L2117Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2117Hlo : ∀ i, ((L2117Lo i).toQ : ℝ) ≤ ((L2117Cq i).toQ : ℝ) := by
  intro i
  have h : (L2117Lo i).toQ ≤ (L2117Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2117Hhi : ∀ i, ((L2117Cq i).toQ : ℝ) ≤ ((L2117Hi i).toQ : ℝ) := by
  intro i
  have h : (L2117Cq i).toQ ≤ (L2117Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2117Hwlo : ∀ i, ((L2117Cq i).toQ : ℝ) - ((L2117Lo i).toQ : ℝ) ≤ ((L2117Wq i).toQ : ℝ) := by
  intro i
  have h : (L2117Cq i).toQ - (L2117Lo i).toQ ≤ (L2117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2117Hwhi : ∀ i, ((L2117Hi i).toQ : ℝ) - ((L2117Cq i).toQ : ℝ) ≤ ((L2117Wq i).toQ : ℝ) := by
  intro i
  have h : (L2117Hi i).toQ - (L2117Cq i).toQ ≤ (L2117Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2117Ctx : NLCtx L2117Cert :=
  mkCtx L2117Cert L2117Hlo L2117Hhi L2117Hwlo L2117Hwhi

/-- **The packed terminal accepts `L2117`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2117Term : pCheckTerm L2117W L2117Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2117TermPos : ∀ x ∈ L2117Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2117Ctx) L2117W_le L2117W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2117Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2117Shape pshapes_len)
    L2117Shape hpos hfoldPS L2117Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2117Bank {x : Fin 6 → ℝ} (hx : x ∈ L2117Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2117TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2118 -/

def L2118Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2118Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2118Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2118Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2118Cert : NLICert6 := mkRad2Cert L2118Lo L2118Hi L2118Cq L2118Wq

def L2118W : Fin 6 → PInt := rad2W L2118Cert

theorem L2118W_le : ∀ i, (L2118Cert.wq i).toQ ≤ (L2118W i).toQ := rad2W_le _

theorem L2118W_nonneg : ∀ i, 0 ≤ (L2118Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2118Wq i).toQ := by fin_cases i <;> norm_num [L2118Wq, QR.toQ]
  exact h

theorem L2118Shape : L2118Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2118Hlo : ∀ i, ((L2118Lo i).toQ : ℝ) ≤ ((L2118Cq i).toQ : ℝ) := by
  intro i
  have h : (L2118Lo i).toQ ≤ (L2118Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2118Hhi : ∀ i, ((L2118Cq i).toQ : ℝ) ≤ ((L2118Hi i).toQ : ℝ) := by
  intro i
  have h : (L2118Cq i).toQ ≤ (L2118Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2118Hwlo : ∀ i, ((L2118Cq i).toQ : ℝ) - ((L2118Lo i).toQ : ℝ) ≤ ((L2118Wq i).toQ : ℝ) := by
  intro i
  have h : (L2118Cq i).toQ - (L2118Lo i).toQ ≤ (L2118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2118Hwhi : ∀ i, ((L2118Hi i).toQ : ℝ) - ((L2118Cq i).toQ : ℝ) ≤ ((L2118Wq i).toQ : ℝ) := by
  intro i
  have h : (L2118Hi i).toQ - (L2118Cq i).toQ ≤ (L2118Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2118Ctx : NLCtx L2118Cert :=
  mkCtx L2118Cert L2118Hlo L2118Hhi L2118Hwlo L2118Hwhi

/-- **The packed terminal accepts `L2118`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2118Term : pCheckTerm L2118W L2118Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2118TermPos : ∀ x ∈ L2118Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2118Ctx) L2118W_le L2118W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2118Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2118Shape pshapes_len)
    L2118Shape hpos hfoldPS L2118Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2118Bank {x : Fin 6 → ℝ} (hx : x ∈ L2118Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2118TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2119 -/

def L2119Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2119Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2119Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2119Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2119Cert : NLICert6 := mkRad2Cert L2119Lo L2119Hi L2119Cq L2119Wq

def L2119W : Fin 6 → PInt := rad2W L2119Cert

theorem L2119W_le : ∀ i, (L2119Cert.wq i).toQ ≤ (L2119W i).toQ := rad2W_le _

theorem L2119W_nonneg : ∀ i, 0 ≤ (L2119Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2119Wq i).toQ := by fin_cases i <;> norm_num [L2119Wq, QR.toQ]
  exact h

theorem L2119Shape : L2119Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2119Hlo : ∀ i, ((L2119Lo i).toQ : ℝ) ≤ ((L2119Cq i).toQ : ℝ) := by
  intro i
  have h : (L2119Lo i).toQ ≤ (L2119Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2119Hhi : ∀ i, ((L2119Cq i).toQ : ℝ) ≤ ((L2119Hi i).toQ : ℝ) := by
  intro i
  have h : (L2119Cq i).toQ ≤ (L2119Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2119Hwlo : ∀ i, ((L2119Cq i).toQ : ℝ) - ((L2119Lo i).toQ : ℝ) ≤ ((L2119Wq i).toQ : ℝ) := by
  intro i
  have h : (L2119Cq i).toQ - (L2119Lo i).toQ ≤ (L2119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2119Hwhi : ∀ i, ((L2119Hi i).toQ : ℝ) - ((L2119Cq i).toQ : ℝ) ≤ ((L2119Wq i).toQ : ℝ) := by
  intro i
  have h : (L2119Hi i).toQ - (L2119Cq i).toQ ≤ (L2119Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2119Ctx : NLCtx L2119Cert :=
  mkCtx L2119Cert L2119Hlo L2119Hhi L2119Hwlo L2119Hwhi

/-- **The packed terminal accepts `L2119`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2119Term : pCheckTerm L2119W L2119Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2119TermPos : ∀ x ∈ L2119Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2119Ctx) L2119W_le L2119W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2119Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2119Shape pshapes_len)
    L2119Shape hpos hfoldPS L2119Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2119Bank {x : Fin 6 → ℝ} (hx : x ∈ L2119Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2119TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2120 -/

def L2120Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2120Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2120Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2120Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2120Cert : NLICert6 := mkRad2Cert L2120Lo L2120Hi L2120Cq L2120Wq

def L2120W : Fin 6 → PInt := rad2W L2120Cert

theorem L2120W_le : ∀ i, (L2120Cert.wq i).toQ ≤ (L2120W i).toQ := rad2W_le _

theorem L2120W_nonneg : ∀ i, 0 ≤ (L2120Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2120Wq i).toQ := by fin_cases i <;> norm_num [L2120Wq, QR.toQ]
  exact h

theorem L2120Shape : L2120Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2120Hlo : ∀ i, ((L2120Lo i).toQ : ℝ) ≤ ((L2120Cq i).toQ : ℝ) := by
  intro i
  have h : (L2120Lo i).toQ ≤ (L2120Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2120Hhi : ∀ i, ((L2120Cq i).toQ : ℝ) ≤ ((L2120Hi i).toQ : ℝ) := by
  intro i
  have h : (L2120Cq i).toQ ≤ (L2120Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2120Hwlo : ∀ i, ((L2120Cq i).toQ : ℝ) - ((L2120Lo i).toQ : ℝ) ≤ ((L2120Wq i).toQ : ℝ) := by
  intro i
  have h : (L2120Cq i).toQ - (L2120Lo i).toQ ≤ (L2120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2120Hwhi : ∀ i, ((L2120Hi i).toQ : ℝ) - ((L2120Cq i).toQ : ℝ) ≤ ((L2120Wq i).toQ : ℝ) := by
  intro i
  have h : (L2120Hi i).toQ - (L2120Cq i).toQ ≤ (L2120Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2120Ctx : NLCtx L2120Cert :=
  mkCtx L2120Cert L2120Hlo L2120Hhi L2120Hwlo L2120Hwhi

/-- **The packed terminal accepts `L2120`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2120Term : pCheckTerm L2120W L2120Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2120TermPos : ∀ x ∈ L2120Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2120Ctx) L2120W_le L2120W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2120Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2120Shape pshapes_len)
    L2120Shape hpos hfoldPS L2120Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2120Bank {x : Fin 6 → ℝ} (hx : x ∈ L2120Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2120TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2121 -/

def L2121Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2121Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2121Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2121Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2121Cert : NLICert6 := mkRad2Cert L2121Lo L2121Hi L2121Cq L2121Wq

def L2121W : Fin 6 → PInt := rad2W L2121Cert

theorem L2121W_le : ∀ i, (L2121Cert.wq i).toQ ≤ (L2121W i).toQ := rad2W_le _

theorem L2121W_nonneg : ∀ i, 0 ≤ (L2121Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2121Wq i).toQ := by fin_cases i <;> norm_num [L2121Wq, QR.toQ]
  exact h

theorem L2121Shape : L2121Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2121Hlo : ∀ i, ((L2121Lo i).toQ : ℝ) ≤ ((L2121Cq i).toQ : ℝ) := by
  intro i
  have h : (L2121Lo i).toQ ≤ (L2121Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2121Hhi : ∀ i, ((L2121Cq i).toQ : ℝ) ≤ ((L2121Hi i).toQ : ℝ) := by
  intro i
  have h : (L2121Cq i).toQ ≤ (L2121Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2121Hwlo : ∀ i, ((L2121Cq i).toQ : ℝ) - ((L2121Lo i).toQ : ℝ) ≤ ((L2121Wq i).toQ : ℝ) := by
  intro i
  have h : (L2121Cq i).toQ - (L2121Lo i).toQ ≤ (L2121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2121Hwhi : ∀ i, ((L2121Hi i).toQ : ℝ) - ((L2121Cq i).toQ : ℝ) ≤ ((L2121Wq i).toQ : ℝ) := by
  intro i
  have h : (L2121Hi i).toQ - (L2121Cq i).toQ ≤ (L2121Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2121Ctx : NLCtx L2121Cert :=
  mkCtx L2121Cert L2121Hlo L2121Hhi L2121Hwlo L2121Hwhi

/-- **The packed terminal accepts `L2121`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2121Term : pCheckTerm L2121W L2121Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2121TermPos : ∀ x ∈ L2121Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2121Ctx) L2121W_le L2121W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2121Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2121Shape pshapes_len)
    L2121Shape hpos hfoldPS L2121Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2121Bank {x : Fin 6 → ℝ} (hx : x ∈ L2121Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2121TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2122 -/

def L2122Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2122Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2122Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2122Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2122Cert : NLICert6 := mkRad2Cert L2122Lo L2122Hi L2122Cq L2122Wq

def L2122W : Fin 6 → PInt := rad2W L2122Cert

theorem L2122W_le : ∀ i, (L2122Cert.wq i).toQ ≤ (L2122W i).toQ := rad2W_le _

theorem L2122W_nonneg : ∀ i, 0 ≤ (L2122Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2122Wq i).toQ := by fin_cases i <;> norm_num [L2122Wq, QR.toQ]
  exact h

theorem L2122Shape : L2122Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2122Hlo : ∀ i, ((L2122Lo i).toQ : ℝ) ≤ ((L2122Cq i).toQ : ℝ) := by
  intro i
  have h : (L2122Lo i).toQ ≤ (L2122Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2122Hhi : ∀ i, ((L2122Cq i).toQ : ℝ) ≤ ((L2122Hi i).toQ : ℝ) := by
  intro i
  have h : (L2122Cq i).toQ ≤ (L2122Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2122Hwlo : ∀ i, ((L2122Cq i).toQ : ℝ) - ((L2122Lo i).toQ : ℝ) ≤ ((L2122Wq i).toQ : ℝ) := by
  intro i
  have h : (L2122Cq i).toQ - (L2122Lo i).toQ ≤ (L2122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2122Hwhi : ∀ i, ((L2122Hi i).toQ : ℝ) - ((L2122Cq i).toQ : ℝ) ≤ ((L2122Wq i).toQ : ℝ) := by
  intro i
  have h : (L2122Hi i).toQ - (L2122Cq i).toQ ≤ (L2122Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2122Ctx : NLCtx L2122Cert :=
  mkCtx L2122Cert L2122Hlo L2122Hhi L2122Hwlo L2122Hwhi

/-- **The packed terminal accepts `L2122`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2122Term : pCheckTerm L2122W L2122Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2122TermPos : ∀ x ∈ L2122Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2122Ctx) L2122W_le L2122W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2122Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2122Shape pshapes_len)
    L2122Shape hpos hfoldPS L2122Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2122Bank {x : Fin 6 → ℝ} (hx : x ∈ L2122Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2122TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2123 -/

def L2123Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2123Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2123Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2123Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2123Cert : NLICert6 := mkRad2Cert L2123Lo L2123Hi L2123Cq L2123Wq

def L2123W : Fin 6 → PInt := rad2W L2123Cert

theorem L2123W_le : ∀ i, (L2123Cert.wq i).toQ ≤ (L2123W i).toQ := rad2W_le _

theorem L2123W_nonneg : ∀ i, 0 ≤ (L2123Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2123Wq i).toQ := by fin_cases i <;> norm_num [L2123Wq, QR.toQ]
  exact h

theorem L2123Shape : L2123Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2123Hlo : ∀ i, ((L2123Lo i).toQ : ℝ) ≤ ((L2123Cq i).toQ : ℝ) := by
  intro i
  have h : (L2123Lo i).toQ ≤ (L2123Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2123Hhi : ∀ i, ((L2123Cq i).toQ : ℝ) ≤ ((L2123Hi i).toQ : ℝ) := by
  intro i
  have h : (L2123Cq i).toQ ≤ (L2123Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2123Hwlo : ∀ i, ((L2123Cq i).toQ : ℝ) - ((L2123Lo i).toQ : ℝ) ≤ ((L2123Wq i).toQ : ℝ) := by
  intro i
  have h : (L2123Cq i).toQ - (L2123Lo i).toQ ≤ (L2123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2123Hwhi : ∀ i, ((L2123Hi i).toQ : ℝ) - ((L2123Cq i).toQ : ℝ) ≤ ((L2123Wq i).toQ : ℝ) := by
  intro i
  have h : (L2123Hi i).toQ - (L2123Cq i).toQ ≤ (L2123Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2123Ctx : NLCtx L2123Cert :=
  mkCtx L2123Cert L2123Hlo L2123Hhi L2123Hwlo L2123Hwhi

/-- **The packed terminal accepts `L2123`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2123Term : pCheckTerm L2123W L2123Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2123TermPos : ∀ x ∈ L2123Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2123Ctx) L2123W_le L2123W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2123Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2123Shape pshapes_len)
    L2123Shape hpos hfoldPS L2123Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2123Bank {x : Fin 6 → ℝ} (hx : x ∈ L2123Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2123TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2124 -/

def L2124Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2124Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2124Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2124Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2124Cert : NLICert6 := mkRad2Cert L2124Lo L2124Hi L2124Cq L2124Wq

def L2124W : Fin 6 → PInt := rad2W L2124Cert

theorem L2124W_le : ∀ i, (L2124Cert.wq i).toQ ≤ (L2124W i).toQ := rad2W_le _

theorem L2124W_nonneg : ∀ i, 0 ≤ (L2124Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2124Wq i).toQ := by fin_cases i <;> norm_num [L2124Wq, QR.toQ]
  exact h

theorem L2124Shape : L2124Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2124Hlo : ∀ i, ((L2124Lo i).toQ : ℝ) ≤ ((L2124Cq i).toQ : ℝ) := by
  intro i
  have h : (L2124Lo i).toQ ≤ (L2124Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2124Hhi : ∀ i, ((L2124Cq i).toQ : ℝ) ≤ ((L2124Hi i).toQ : ℝ) := by
  intro i
  have h : (L2124Cq i).toQ ≤ (L2124Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2124Hwlo : ∀ i, ((L2124Cq i).toQ : ℝ) - ((L2124Lo i).toQ : ℝ) ≤ ((L2124Wq i).toQ : ℝ) := by
  intro i
  have h : (L2124Cq i).toQ - (L2124Lo i).toQ ≤ (L2124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2124Hwhi : ∀ i, ((L2124Hi i).toQ : ℝ) - ((L2124Cq i).toQ : ℝ) ≤ ((L2124Wq i).toQ : ℝ) := by
  intro i
  have h : (L2124Hi i).toQ - (L2124Cq i).toQ ≤ (L2124Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2124Ctx : NLCtx L2124Cert :=
  mkCtx L2124Cert L2124Hlo L2124Hhi L2124Hwlo L2124Hwhi

/-- **The packed terminal accepts `L2124`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2124Term : pCheckTerm L2124W L2124Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2124TermPos : ∀ x ∈ L2124Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2124Ctx) L2124W_le L2124W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2124Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2124Shape pshapes_len)
    L2124Shape hpos hfoldPS L2124Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2124Bank {x : Fin 6 → ℝ} (hx : x ∈ L2124Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2124TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2125 -/

def L2125Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2125Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2125Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2125Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2125Cert : NLICert6 := mkRad2Cert L2125Lo L2125Hi L2125Cq L2125Wq

def L2125W : Fin 6 → PInt := rad2W L2125Cert

theorem L2125W_le : ∀ i, (L2125Cert.wq i).toQ ≤ (L2125W i).toQ := rad2W_le _

theorem L2125W_nonneg : ∀ i, 0 ≤ (L2125Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2125Wq i).toQ := by fin_cases i <;> norm_num [L2125Wq, QR.toQ]
  exact h

theorem L2125Shape : L2125Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2125Hlo : ∀ i, ((L2125Lo i).toQ : ℝ) ≤ ((L2125Cq i).toQ : ℝ) := by
  intro i
  have h : (L2125Lo i).toQ ≤ (L2125Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2125Hhi : ∀ i, ((L2125Cq i).toQ : ℝ) ≤ ((L2125Hi i).toQ : ℝ) := by
  intro i
  have h : (L2125Cq i).toQ ≤ (L2125Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2125Hwlo : ∀ i, ((L2125Cq i).toQ : ℝ) - ((L2125Lo i).toQ : ℝ) ≤ ((L2125Wq i).toQ : ℝ) := by
  intro i
  have h : (L2125Cq i).toQ - (L2125Lo i).toQ ≤ (L2125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2125Hwhi : ∀ i, ((L2125Hi i).toQ : ℝ) - ((L2125Cq i).toQ : ℝ) ≤ ((L2125Wq i).toQ : ℝ) := by
  intro i
  have h : (L2125Hi i).toQ - (L2125Cq i).toQ ≤ (L2125Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2125Ctx : NLCtx L2125Cert :=
  mkCtx L2125Cert L2125Hlo L2125Hhi L2125Hwlo L2125Hwhi

/-- **The packed terminal accepts `L2125`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2125Term : pCheckTerm L2125W L2125Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2125TermPos : ∀ x ∈ L2125Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2125Ctx) L2125W_le L2125W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2125Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2125Shape pshapes_len)
    L2125Shape hpos hfoldPS L2125Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2125Bank {x : Fin 6 → ℝ} (hx : x ∈ L2125Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2125TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2126 -/

def L2126Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2126Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2126Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2126Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2126Cert : NLICert6 := mkRad2Cert L2126Lo L2126Hi L2126Cq L2126Wq

def L2126W : Fin 6 → PInt := rad2W L2126Cert

theorem L2126W_le : ∀ i, (L2126Cert.wq i).toQ ≤ (L2126W i).toQ := rad2W_le _

theorem L2126W_nonneg : ∀ i, 0 ≤ (L2126Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2126Wq i).toQ := by fin_cases i <;> norm_num [L2126Wq, QR.toQ]
  exact h

theorem L2126Shape : L2126Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2126Hlo : ∀ i, ((L2126Lo i).toQ : ℝ) ≤ ((L2126Cq i).toQ : ℝ) := by
  intro i
  have h : (L2126Lo i).toQ ≤ (L2126Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2126Hhi : ∀ i, ((L2126Cq i).toQ : ℝ) ≤ ((L2126Hi i).toQ : ℝ) := by
  intro i
  have h : (L2126Cq i).toQ ≤ (L2126Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2126Hwlo : ∀ i, ((L2126Cq i).toQ : ℝ) - ((L2126Lo i).toQ : ℝ) ≤ ((L2126Wq i).toQ : ℝ) := by
  intro i
  have h : (L2126Cq i).toQ - (L2126Lo i).toQ ≤ (L2126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2126Hwhi : ∀ i, ((L2126Hi i).toQ : ℝ) - ((L2126Cq i).toQ : ℝ) ≤ ((L2126Wq i).toQ : ℝ) := by
  intro i
  have h : (L2126Hi i).toQ - (L2126Cq i).toQ ≤ (L2126Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2126Ctx : NLCtx L2126Cert :=
  mkCtx L2126Cert L2126Hlo L2126Hhi L2126Hwlo L2126Hwhi

/-- **The packed terminal accepts `L2126`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2126Term : pCheckTerm L2126W L2126Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2126TermPos : ∀ x ∈ L2126Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2126Ctx) L2126W_le L2126W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2126Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2126Shape pshapes_len)
    L2126Shape hpos hfoldPS L2126Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2126Bank {x : Fin 6 → ℝ} (hx : x ∈ L2126Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2126TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2127 -/

def L2127Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2127Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2127Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2127Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2127Cert : NLICert6 := mkRad2Cert L2127Lo L2127Hi L2127Cq L2127Wq

def L2127W : Fin 6 → PInt := rad2W L2127Cert

theorem L2127W_le : ∀ i, (L2127Cert.wq i).toQ ≤ (L2127W i).toQ := rad2W_le _

theorem L2127W_nonneg : ∀ i, 0 ≤ (L2127Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2127Wq i).toQ := by fin_cases i <;> norm_num [L2127Wq, QR.toQ]
  exact h

theorem L2127Shape : L2127Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2127Hlo : ∀ i, ((L2127Lo i).toQ : ℝ) ≤ ((L2127Cq i).toQ : ℝ) := by
  intro i
  have h : (L2127Lo i).toQ ≤ (L2127Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2127Hhi : ∀ i, ((L2127Cq i).toQ : ℝ) ≤ ((L2127Hi i).toQ : ℝ) := by
  intro i
  have h : (L2127Cq i).toQ ≤ (L2127Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2127Hwlo : ∀ i, ((L2127Cq i).toQ : ℝ) - ((L2127Lo i).toQ : ℝ) ≤ ((L2127Wq i).toQ : ℝ) := by
  intro i
  have h : (L2127Cq i).toQ - (L2127Lo i).toQ ≤ (L2127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2127Hwhi : ∀ i, ((L2127Hi i).toQ : ℝ) - ((L2127Cq i).toQ : ℝ) ≤ ((L2127Wq i).toQ : ℝ) := by
  intro i
  have h : (L2127Hi i).toQ - (L2127Cq i).toQ ≤ (L2127Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2127Ctx : NLCtx L2127Cert :=
  mkCtx L2127Cert L2127Hlo L2127Hhi L2127Hwlo L2127Hwhi

/-- **The packed terminal accepts `L2127`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2127Term : pCheckTerm L2127W L2127Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2127TermPos : ∀ x ∈ L2127Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2127Ctx) L2127W_le L2127W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2127Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2127Shape pshapes_len)
    L2127Shape hpos hfoldPS L2127Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2127Bank {x : Fin 6 → ℝ} (hx : x ∈ L2127Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2127TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
