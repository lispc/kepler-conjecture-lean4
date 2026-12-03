/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_176 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2816 -/

def L2816Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(58691 : Int), 24999⟩]
def L2816Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(15397 : Int), 6249⟩]
def L2816Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2816Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2816Cert : NLICert6 := mkRad2Cert L2816Lo L2816Hi L2816Cq L2816Wq

def L2816W : Fin 6 → PInt := rad2W L2816Cert

theorem L2816W_le : ∀ i, (L2816Cert.wq i).toQ ≤ (L2816W i).toQ := rad2W_le _

theorem L2816W_nonneg : ∀ i, 0 ≤ (L2816Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2816Wq i).toQ := by fin_cases i <;> norm_num [L2816Wq, QR.toQ]
  exact h

theorem L2816Shape : L2816Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2816Hlo : ∀ i, ((L2816Lo i).toQ : ℝ) ≤ ((L2816Cq i).toQ : ℝ) := by
  intro i
  have h : (L2816Lo i).toQ ≤ (L2816Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2816Hhi : ∀ i, ((L2816Cq i).toQ : ℝ) ≤ ((L2816Hi i).toQ : ℝ) := by
  intro i
  have h : (L2816Cq i).toQ ≤ (L2816Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2816Hwlo : ∀ i, ((L2816Cq i).toQ : ℝ) - ((L2816Lo i).toQ : ℝ) ≤ ((L2816Wq i).toQ : ℝ) := by
  intro i
  have h : (L2816Cq i).toQ - (L2816Lo i).toQ ≤ (L2816Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2816Hwhi : ∀ i, ((L2816Hi i).toQ : ℝ) - ((L2816Cq i).toQ : ℝ) ≤ ((L2816Wq i).toQ : ℝ) := by
  intro i
  have h : (L2816Hi i).toQ - (L2816Cq i).toQ ≤ (L2816Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2816Ctx : NLCtx L2816Cert :=
  mkCtx L2816Cert L2816Hlo L2816Hhi L2816Hwlo L2816Hwhi

/-- **The packed terminal accepts `L2816`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2816Term : pCheckTerm L2816W L2816Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2816TermPos : ∀ x ∈ L2816Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2816Ctx) L2816W_le L2816W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2816Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2816Shape pshapes_len)
    L2816Shape hpos hfoldPS L2816Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2816Bank {x : Fin 6 → ℝ} (hx : x ∈ L2816Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2816TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2817 -/

def L2817Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2817Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(15397 : Int), 6249⟩]
def L2817Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(120279 : Int), 49999⟩]
def L2817Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2817Cert : NLICert6 := mkRad2Cert L2817Lo L2817Hi L2817Cq L2817Wq

def L2817W : Fin 6 → PInt := rad2W L2817Cert

theorem L2817W_le : ∀ i, (L2817Cert.wq i).toQ ≤ (L2817W i).toQ := rad2W_le _

theorem L2817W_nonneg : ∀ i, 0 ≤ (L2817Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2817Wq i).toQ := by fin_cases i <;> norm_num [L2817Wq, QR.toQ]
  exact h

theorem L2817Shape : L2817Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2817Hlo : ∀ i, ((L2817Lo i).toQ : ℝ) ≤ ((L2817Cq i).toQ : ℝ) := by
  intro i
  have h : (L2817Lo i).toQ ≤ (L2817Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2817Hhi : ∀ i, ((L2817Cq i).toQ : ℝ) ≤ ((L2817Hi i).toQ : ℝ) := by
  intro i
  have h : (L2817Cq i).toQ ≤ (L2817Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2817Hwlo : ∀ i, ((L2817Cq i).toQ : ℝ) - ((L2817Lo i).toQ : ℝ) ≤ ((L2817Wq i).toQ : ℝ) := by
  intro i
  have h : (L2817Cq i).toQ - (L2817Lo i).toQ ≤ (L2817Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2817Hwhi : ∀ i, ((L2817Hi i).toQ : ℝ) - ((L2817Cq i).toQ : ℝ) ≤ ((L2817Wq i).toQ : ℝ) := by
  intro i
  have h : (L2817Hi i).toQ - (L2817Cq i).toQ ≤ (L2817Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2817Ctx : NLCtx L2817Cert :=
  mkCtx L2817Cert L2817Hlo L2817Hhi L2817Hwlo L2817Hwhi

/-- **The packed terminal accepts `L2817`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2817Term : pCheckTerm L2817W L2817Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2817TermPos : ∀ x ∈ L2817Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2817Ctx) L2817W_le L2817W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2817Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2817Shape pshapes_len)
    L2817Shape hpos hfoldPS L2817Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2817Bank {x : Fin 6 → ℝ} (hx : x ∈ L2817Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2817TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2818 -/

def L2818Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2818Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2818Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2818Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2818Cert : NLICert6 := mkRad2Cert L2818Lo L2818Hi L2818Cq L2818Wq

def L2818W : Fin 6 → PInt := rad2W L2818Cert

theorem L2818W_le : ∀ i, (L2818Cert.wq i).toQ ≤ (L2818W i).toQ := rad2W_le _

theorem L2818W_nonneg : ∀ i, 0 ≤ (L2818Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2818Wq i).toQ := by fin_cases i <;> norm_num [L2818Wq, QR.toQ]
  exact h

theorem L2818Shape : L2818Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2818Hlo : ∀ i, ((L2818Lo i).toQ : ℝ) ≤ ((L2818Cq i).toQ : ℝ) := by
  intro i
  have h : (L2818Lo i).toQ ≤ (L2818Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2818Hhi : ∀ i, ((L2818Cq i).toQ : ℝ) ≤ ((L2818Hi i).toQ : ℝ) := by
  intro i
  have h : (L2818Cq i).toQ ≤ (L2818Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2818Hwlo : ∀ i, ((L2818Cq i).toQ : ℝ) - ((L2818Lo i).toQ : ℝ) ≤ ((L2818Wq i).toQ : ℝ) := by
  intro i
  have h : (L2818Cq i).toQ - (L2818Lo i).toQ ≤ (L2818Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2818Hwhi : ∀ i, ((L2818Hi i).toQ : ℝ) - ((L2818Cq i).toQ : ℝ) ≤ ((L2818Wq i).toQ : ℝ) := by
  intro i
  have h : (L2818Hi i).toQ - (L2818Cq i).toQ ≤ (L2818Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2818Ctx : NLCtx L2818Cert :=
  mkCtx L2818Cert L2818Hlo L2818Hhi L2818Hwlo L2818Hwhi

/-- **The packed terminal accepts `L2818`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2818Term : pCheckTerm L2818W L2818Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2818TermPos : ∀ x ∈ L2818Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2818Ctx) L2818W_le L2818W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2818Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2818Shape pshapes_len)
    L2818Shape hpos hfoldPS L2818Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2818Bank {x : Fin 6 → ℝ} (hx : x ∈ L2818Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2818TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2819 -/

def L2819Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2819Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2819Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2819Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2819Cert : NLICert6 := mkRad2Cert L2819Lo L2819Hi L2819Cq L2819Wq

def L2819W : Fin 6 → PInt := rad2W L2819Cert

theorem L2819W_le : ∀ i, (L2819Cert.wq i).toQ ≤ (L2819W i).toQ := rad2W_le _

theorem L2819W_nonneg : ∀ i, 0 ≤ (L2819Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2819Wq i).toQ := by fin_cases i <;> norm_num [L2819Wq, QR.toQ]
  exact h

theorem L2819Shape : L2819Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2819Hlo : ∀ i, ((L2819Lo i).toQ : ℝ) ≤ ((L2819Cq i).toQ : ℝ) := by
  intro i
  have h : (L2819Lo i).toQ ≤ (L2819Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2819Hhi : ∀ i, ((L2819Cq i).toQ : ℝ) ≤ ((L2819Hi i).toQ : ℝ) := by
  intro i
  have h : (L2819Cq i).toQ ≤ (L2819Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2819Hwlo : ∀ i, ((L2819Cq i).toQ : ℝ) - ((L2819Lo i).toQ : ℝ) ≤ ((L2819Wq i).toQ : ℝ) := by
  intro i
  have h : (L2819Cq i).toQ - (L2819Lo i).toQ ≤ (L2819Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2819Hwhi : ∀ i, ((L2819Hi i).toQ : ℝ) - ((L2819Cq i).toQ : ℝ) ≤ ((L2819Wq i).toQ : ℝ) := by
  intro i
  have h : (L2819Hi i).toQ - (L2819Cq i).toQ ≤ (L2819Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2819Ctx : NLCtx L2819Cert :=
  mkCtx L2819Cert L2819Hlo L2819Hhi L2819Hwlo L2819Hwhi

/-- **The packed terminal accepts `L2819`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2819Term : pCheckTerm L2819W L2819Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2819TermPos : ∀ x ∈ L2819Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2819Ctx) L2819W_le L2819W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2819Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2819Shape pshapes_len)
    L2819Shape hpos hfoldPS L2819Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2819Bank {x : Fin 6 → ℝ} (hx : x ∈ L2819Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2819TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2820 -/

def L2820Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2820Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2820Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2820Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2820Cert : NLICert6 := mkRad2Cert L2820Lo L2820Hi L2820Cq L2820Wq

def L2820W : Fin 6 → PInt := rad2W L2820Cert

theorem L2820W_le : ∀ i, (L2820Cert.wq i).toQ ≤ (L2820W i).toQ := rad2W_le _

theorem L2820W_nonneg : ∀ i, 0 ≤ (L2820Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2820Wq i).toQ := by fin_cases i <;> norm_num [L2820Wq, QR.toQ]
  exact h

theorem L2820Shape : L2820Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2820Hlo : ∀ i, ((L2820Lo i).toQ : ℝ) ≤ ((L2820Cq i).toQ : ℝ) := by
  intro i
  have h : (L2820Lo i).toQ ≤ (L2820Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2820Hhi : ∀ i, ((L2820Cq i).toQ : ℝ) ≤ ((L2820Hi i).toQ : ℝ) := by
  intro i
  have h : (L2820Cq i).toQ ≤ (L2820Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2820Hwlo : ∀ i, ((L2820Cq i).toQ : ℝ) - ((L2820Lo i).toQ : ℝ) ≤ ((L2820Wq i).toQ : ℝ) := by
  intro i
  have h : (L2820Cq i).toQ - (L2820Lo i).toQ ≤ (L2820Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2820Hwhi : ∀ i, ((L2820Hi i).toQ : ℝ) - ((L2820Cq i).toQ : ℝ) ≤ ((L2820Wq i).toQ : ℝ) := by
  intro i
  have h : (L2820Hi i).toQ - (L2820Cq i).toQ ≤ (L2820Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2820Ctx : NLCtx L2820Cert :=
  mkCtx L2820Cert L2820Hlo L2820Hhi L2820Hwlo L2820Hwhi

/-- **The packed terminal accepts `L2820`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2820Term : pCheckTerm L2820W L2820Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2820TermPos : ∀ x ∈ L2820Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2820Ctx) L2820W_le L2820W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2820Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2820Shape pshapes_len)
    L2820Shape hpos hfoldPS L2820Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2820Bank {x : Fin 6 → ℝ} (hx : x ∈ L2820Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2820TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2821 -/

def L2821Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2821Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2821Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2821Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2821Cert : NLICert6 := mkRad2Cert L2821Lo L2821Hi L2821Cq L2821Wq

def L2821W : Fin 6 → PInt := rad2W L2821Cert

theorem L2821W_le : ∀ i, (L2821Cert.wq i).toQ ≤ (L2821W i).toQ := rad2W_le _

theorem L2821W_nonneg : ∀ i, 0 ≤ (L2821Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2821Wq i).toQ := by fin_cases i <;> norm_num [L2821Wq, QR.toQ]
  exact h

theorem L2821Shape : L2821Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2821Hlo : ∀ i, ((L2821Lo i).toQ : ℝ) ≤ ((L2821Cq i).toQ : ℝ) := by
  intro i
  have h : (L2821Lo i).toQ ≤ (L2821Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2821Hhi : ∀ i, ((L2821Cq i).toQ : ℝ) ≤ ((L2821Hi i).toQ : ℝ) := by
  intro i
  have h : (L2821Cq i).toQ ≤ (L2821Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2821Hwlo : ∀ i, ((L2821Cq i).toQ : ℝ) - ((L2821Lo i).toQ : ℝ) ≤ ((L2821Wq i).toQ : ℝ) := by
  intro i
  have h : (L2821Cq i).toQ - (L2821Lo i).toQ ≤ (L2821Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2821Hwhi : ∀ i, ((L2821Hi i).toQ : ℝ) - ((L2821Cq i).toQ : ℝ) ≤ ((L2821Wq i).toQ : ℝ) := by
  intro i
  have h : (L2821Hi i).toQ - (L2821Cq i).toQ ≤ (L2821Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2821Ctx : NLCtx L2821Cert :=
  mkCtx L2821Cert L2821Hlo L2821Hhi L2821Hwlo L2821Hwhi

/-- **The packed terminal accepts `L2821`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2821Term : pCheckTerm L2821W L2821Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2821TermPos : ∀ x ∈ L2821Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2821Ctx) L2821W_le L2821W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2821Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2821Shape pshapes_len)
    L2821Shape hpos hfoldPS L2821Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2821Bank {x : Fin 6 → ℝ} (hx : x ∈ L2821Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2821TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2822 -/

def L2822Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2822Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2822Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2822Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2822Cert : NLICert6 := mkRad2Cert L2822Lo L2822Hi L2822Cq L2822Wq

def L2822W : Fin 6 → PInt := rad2W L2822Cert

theorem L2822W_le : ∀ i, (L2822Cert.wq i).toQ ≤ (L2822W i).toQ := rad2W_le _

theorem L2822W_nonneg : ∀ i, 0 ≤ (L2822Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2822Wq i).toQ := by fin_cases i <;> norm_num [L2822Wq, QR.toQ]
  exact h

theorem L2822Shape : L2822Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2822Hlo : ∀ i, ((L2822Lo i).toQ : ℝ) ≤ ((L2822Cq i).toQ : ℝ) := by
  intro i
  have h : (L2822Lo i).toQ ≤ (L2822Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2822Hhi : ∀ i, ((L2822Cq i).toQ : ℝ) ≤ ((L2822Hi i).toQ : ℝ) := by
  intro i
  have h : (L2822Cq i).toQ ≤ (L2822Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2822Hwlo : ∀ i, ((L2822Cq i).toQ : ℝ) - ((L2822Lo i).toQ : ℝ) ≤ ((L2822Wq i).toQ : ℝ) := by
  intro i
  have h : (L2822Cq i).toQ - (L2822Lo i).toQ ≤ (L2822Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2822Hwhi : ∀ i, ((L2822Hi i).toQ : ℝ) - ((L2822Cq i).toQ : ℝ) ≤ ((L2822Wq i).toQ : ℝ) := by
  intro i
  have h : (L2822Hi i).toQ - (L2822Cq i).toQ ≤ (L2822Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2822Ctx : NLCtx L2822Cert :=
  mkCtx L2822Cert L2822Hlo L2822Hhi L2822Hwlo L2822Hwhi

/-- **The packed terminal accepts `L2822`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2822Term : pCheckTerm L2822W L2822Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2822TermPos : ∀ x ∈ L2822Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2822Ctx) L2822W_le L2822W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2822Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2822Shape pshapes_len)
    L2822Shape hpos hfoldPS L2822Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2822Bank {x : Fin 6 → ℝ} (hx : x ∈ L2822Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2822TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2823 -/

def L2823Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2823Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2823Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2823Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2823Cert : NLICert6 := mkRad2Cert L2823Lo L2823Hi L2823Cq L2823Wq

def L2823W : Fin 6 → PInt := rad2W L2823Cert

theorem L2823W_le : ∀ i, (L2823Cert.wq i).toQ ≤ (L2823W i).toQ := rad2W_le _

theorem L2823W_nonneg : ∀ i, 0 ≤ (L2823Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2823Wq i).toQ := by fin_cases i <;> norm_num [L2823Wq, QR.toQ]
  exact h

theorem L2823Shape : L2823Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2823Hlo : ∀ i, ((L2823Lo i).toQ : ℝ) ≤ ((L2823Cq i).toQ : ℝ) := by
  intro i
  have h : (L2823Lo i).toQ ≤ (L2823Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2823Hhi : ∀ i, ((L2823Cq i).toQ : ℝ) ≤ ((L2823Hi i).toQ : ℝ) := by
  intro i
  have h : (L2823Cq i).toQ ≤ (L2823Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2823Hwlo : ∀ i, ((L2823Cq i).toQ : ℝ) - ((L2823Lo i).toQ : ℝ) ≤ ((L2823Wq i).toQ : ℝ) := by
  intro i
  have h : (L2823Cq i).toQ - (L2823Lo i).toQ ≤ (L2823Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2823Hwhi : ∀ i, ((L2823Hi i).toQ : ℝ) - ((L2823Cq i).toQ : ℝ) ≤ ((L2823Wq i).toQ : ℝ) := by
  intro i
  have h : (L2823Hi i).toQ - (L2823Cq i).toQ ≤ (L2823Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2823Ctx : NLCtx L2823Cert :=
  mkCtx L2823Cert L2823Hlo L2823Hhi L2823Hwlo L2823Hwhi

/-- **The packed terminal accepts `L2823`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2823Term : pCheckTerm L2823W L2823Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2823TermPos : ∀ x ∈ L2823Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2823Ctx) L2823W_le L2823W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2823Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2823Shape pshapes_len)
    L2823Shape hpos hfoldPS L2823Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2823Bank {x : Fin 6 → ℝ} (hx : x ∈ L2823Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2823TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2824 -/

def L2824Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2824Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2824Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2824Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2824Cert : NLICert6 := mkRad2Cert L2824Lo L2824Hi L2824Cq L2824Wq

def L2824W : Fin 6 → PInt := rad2W L2824Cert

theorem L2824W_le : ∀ i, (L2824Cert.wq i).toQ ≤ (L2824W i).toQ := rad2W_le _

theorem L2824W_nonneg : ∀ i, 0 ≤ (L2824Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2824Wq i).toQ := by fin_cases i <;> norm_num [L2824Wq, QR.toQ]
  exact h

theorem L2824Shape : L2824Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2824Hlo : ∀ i, ((L2824Lo i).toQ : ℝ) ≤ ((L2824Cq i).toQ : ℝ) := by
  intro i
  have h : (L2824Lo i).toQ ≤ (L2824Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2824Hhi : ∀ i, ((L2824Cq i).toQ : ℝ) ≤ ((L2824Hi i).toQ : ℝ) := by
  intro i
  have h : (L2824Cq i).toQ ≤ (L2824Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2824Hwlo : ∀ i, ((L2824Cq i).toQ : ℝ) - ((L2824Lo i).toQ : ℝ) ≤ ((L2824Wq i).toQ : ℝ) := by
  intro i
  have h : (L2824Cq i).toQ - (L2824Lo i).toQ ≤ (L2824Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2824Hwhi : ∀ i, ((L2824Hi i).toQ : ℝ) - ((L2824Cq i).toQ : ℝ) ≤ ((L2824Wq i).toQ : ℝ) := by
  intro i
  have h : (L2824Hi i).toQ - (L2824Cq i).toQ ≤ (L2824Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2824Ctx : NLCtx L2824Cert :=
  mkCtx L2824Cert L2824Hlo L2824Hhi L2824Hwlo L2824Hwhi

/-- **The packed terminal accepts `L2824`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2824Term : pCheckTerm L2824W L2824Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2824TermPos : ∀ x ∈ L2824Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2824Ctx) L2824W_le L2824W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2824Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2824Shape pshapes_len)
    L2824Shape hpos hfoldPS L2824Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2824Bank {x : Fin 6 → ℝ} (hx : x ∈ L2824Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2824TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2825 -/

def L2825Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2825Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2825Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2825Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2825Cert : NLICert6 := mkRad2Cert L2825Lo L2825Hi L2825Cq L2825Wq

def L2825W : Fin 6 → PInt := rad2W L2825Cert

theorem L2825W_le : ∀ i, (L2825Cert.wq i).toQ ≤ (L2825W i).toQ := rad2W_le _

theorem L2825W_nonneg : ∀ i, 0 ≤ (L2825Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2825Wq i).toQ := by fin_cases i <;> norm_num [L2825Wq, QR.toQ]
  exact h

theorem L2825Shape : L2825Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2825Hlo : ∀ i, ((L2825Lo i).toQ : ℝ) ≤ ((L2825Cq i).toQ : ℝ) := by
  intro i
  have h : (L2825Lo i).toQ ≤ (L2825Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2825Hhi : ∀ i, ((L2825Cq i).toQ : ℝ) ≤ ((L2825Hi i).toQ : ℝ) := by
  intro i
  have h : (L2825Cq i).toQ ≤ (L2825Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2825Hwlo : ∀ i, ((L2825Cq i).toQ : ℝ) - ((L2825Lo i).toQ : ℝ) ≤ ((L2825Wq i).toQ : ℝ) := by
  intro i
  have h : (L2825Cq i).toQ - (L2825Lo i).toQ ≤ (L2825Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2825Hwhi : ∀ i, ((L2825Hi i).toQ : ℝ) - ((L2825Cq i).toQ : ℝ) ≤ ((L2825Wq i).toQ : ℝ) := by
  intro i
  have h : (L2825Hi i).toQ - (L2825Cq i).toQ ≤ (L2825Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2825Ctx : NLCtx L2825Cert :=
  mkCtx L2825Cert L2825Hlo L2825Hhi L2825Hwlo L2825Hwhi

/-- **The packed terminal accepts `L2825`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2825Term : pCheckTerm L2825W L2825Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2825TermPos : ∀ x ∈ L2825Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2825Ctx) L2825W_le L2825W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2825Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2825Shape pshapes_len)
    L2825Shape hpos hfoldPS L2825Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2825Bank {x : Fin 6 → ℝ} (hx : x ∈ L2825Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2825TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2826 -/

def L2826Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2826Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2826Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(22897 : Int), 9999⟩]
def L2826Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 49999⟩]

def L2826Cert : NLICert6 := mkRad2Cert L2826Lo L2826Hi L2826Cq L2826Wq

def L2826W : Fin 6 → PInt := rad2W L2826Cert

theorem L2826W_le : ∀ i, (L2826Cert.wq i).toQ ≤ (L2826W i).toQ := rad2W_le _

theorem L2826W_nonneg : ∀ i, 0 ≤ (L2826Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2826Wq i).toQ := by fin_cases i <;> norm_num [L2826Wq, QR.toQ]
  exact h

theorem L2826Shape : L2826Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2826Hlo : ∀ i, ((L2826Lo i).toQ : ℝ) ≤ ((L2826Cq i).toQ : ℝ) := by
  intro i
  have h : (L2826Lo i).toQ ≤ (L2826Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2826Hhi : ∀ i, ((L2826Cq i).toQ : ℝ) ≤ ((L2826Hi i).toQ : ℝ) := by
  intro i
  have h : (L2826Cq i).toQ ≤ (L2826Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2826Hwlo : ∀ i, ((L2826Cq i).toQ : ℝ) - ((L2826Lo i).toQ : ℝ) ≤ ((L2826Wq i).toQ : ℝ) := by
  intro i
  have h : (L2826Cq i).toQ - (L2826Lo i).toQ ≤ (L2826Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2826Hwhi : ∀ i, ((L2826Hi i).toQ : ℝ) - ((L2826Cq i).toQ : ℝ) ≤ ((L2826Wq i).toQ : ℝ) := by
  intro i
  have h : (L2826Hi i).toQ - (L2826Cq i).toQ ≤ (L2826Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2826Ctx : NLCtx L2826Cert :=
  mkCtx L2826Cert L2826Hlo L2826Hhi L2826Hwlo L2826Hwhi

/-- **The packed terminal accepts `L2826`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2826Term : pCheckTerm L2826W L2826Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2826TermPos : ∀ x ∈ L2826Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2826Ctx) L2826W_le L2826W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2826Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2826Shape pshapes_len)
    L2826Shape hpos hfoldPS L2826Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2826Bank {x : Fin 6 → ℝ} (hx : x ∈ L2826Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2826TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2827 -/

def L2827Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2827Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2827Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(226073 : Int), 99999⟩]
def L2827Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2827Cert : NLICert6 := mkRad2Cert L2827Lo L2827Hi L2827Cq L2827Wq

def L2827W : Fin 6 → PInt := rad2W L2827Cert

theorem L2827W_le : ∀ i, (L2827Cert.wq i).toQ ≤ (L2827W i).toQ := rad2W_le _

theorem L2827W_nonneg : ∀ i, 0 ≤ (L2827Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2827Wq i).toQ := by fin_cases i <;> norm_num [L2827Wq, QR.toQ]
  exact h

theorem L2827Shape : L2827Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2827Hlo : ∀ i, ((L2827Lo i).toQ : ℝ) ≤ ((L2827Cq i).toQ : ℝ) := by
  intro i
  have h : (L2827Lo i).toQ ≤ (L2827Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2827Hhi : ∀ i, ((L2827Cq i).toQ : ℝ) ≤ ((L2827Hi i).toQ : ℝ) := by
  intro i
  have h : (L2827Cq i).toQ ≤ (L2827Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2827Hwlo : ∀ i, ((L2827Cq i).toQ : ℝ) - ((L2827Lo i).toQ : ℝ) ≤ ((L2827Wq i).toQ : ℝ) := by
  intro i
  have h : (L2827Cq i).toQ - (L2827Lo i).toQ ≤ (L2827Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2827Hwhi : ∀ i, ((L2827Hi i).toQ : ℝ) - ((L2827Cq i).toQ : ℝ) ≤ ((L2827Wq i).toQ : ℝ) := by
  intro i
  have h : (L2827Hi i).toQ - (L2827Cq i).toQ ≤ (L2827Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2827Ctx : NLCtx L2827Cert :=
  mkCtx L2827Cert L2827Hlo L2827Hhi L2827Hwlo L2827Hwhi

/-- **The packed terminal accepts `L2827`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2827Term : pCheckTerm L2827W L2827Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2827TermPos : ∀ x ∈ L2827Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2827Ctx) L2827W_le L2827W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2827Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2827Shape pshapes_len)
    L2827Shape hpos hfoldPS L2827Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2827Bank {x : Fin 6 → ℝ} (hx : x ∈ L2827Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2827TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2828 -/

def L2828Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2828Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(58691 : Int), 24999⟩]
def L2828Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(231867 : Int), 99999⟩]
def L2828Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 49999⟩, ⟨(2897 : Int), 99999⟩]

def L2828Cert : NLICert6 := mkRad2Cert L2828Lo L2828Hi L2828Cq L2828Wq

def L2828W : Fin 6 → PInt := rad2W L2828Cert

theorem L2828W_le : ∀ i, (L2828Cert.wq i).toQ ≤ (L2828W i).toQ := rad2W_le _

theorem L2828W_nonneg : ∀ i, 0 ≤ (L2828Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2828Wq i).toQ := by fin_cases i <;> norm_num [L2828Wq, QR.toQ]
  exact h

theorem L2828Shape : L2828Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2828Hlo : ∀ i, ((L2828Lo i).toQ : ℝ) ≤ ((L2828Cq i).toQ : ℝ) := by
  intro i
  have h : (L2828Lo i).toQ ≤ (L2828Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2828Hhi : ∀ i, ((L2828Cq i).toQ : ℝ) ≤ ((L2828Hi i).toQ : ℝ) := by
  intro i
  have h : (L2828Cq i).toQ ≤ (L2828Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2828Hwlo : ∀ i, ((L2828Cq i).toQ : ℝ) - ((L2828Lo i).toQ : ℝ) ≤ ((L2828Wq i).toQ : ℝ) := by
  intro i
  have h : (L2828Cq i).toQ - (L2828Lo i).toQ ≤ (L2828Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2828Hwhi : ∀ i, ((L2828Hi i).toQ : ℝ) - ((L2828Cq i).toQ : ℝ) ≤ ((L2828Wq i).toQ : ℝ) := by
  intro i
  have h : (L2828Hi i).toQ - (L2828Cq i).toQ ≤ (L2828Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2828Ctx : NLCtx L2828Cert :=
  mkCtx L2828Cert L2828Hlo L2828Hhi L2828Hwlo L2828Hwhi

/-- **The packed terminal accepts `L2828`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2828Term : pCheckTerm L2828W L2828Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2828TermPos : ∀ x ∈ L2828Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2828Ctx) L2828W_le L2828W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2828Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2828Shape pshapes_len)
    L2828Shape hpos hfoldPS L2828Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2828Bank {x : Fin 6 → ℝ} (hx : x ∈ L2828Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2828TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2829 -/

def L2829Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2829Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2829Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(226073 : Int), 99999⟩]
def L2829Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2829Cert : NLICert6 := mkRad2Cert L2829Lo L2829Hi L2829Cq L2829Wq

def L2829W : Fin 6 → PInt := rad2W L2829Cert

theorem L2829W_le : ∀ i, (L2829Cert.wq i).toQ ≤ (L2829W i).toQ := rad2W_le _

theorem L2829W_nonneg : ∀ i, 0 ≤ (L2829Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2829Wq i).toQ := by fin_cases i <;> norm_num [L2829Wq, QR.toQ]
  exact h

theorem L2829Shape : L2829Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2829Hlo : ∀ i, ((L2829Lo i).toQ : ℝ) ≤ ((L2829Cq i).toQ : ℝ) := by
  intro i
  have h : (L2829Lo i).toQ ≤ (L2829Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2829Hhi : ∀ i, ((L2829Cq i).toQ : ℝ) ≤ ((L2829Hi i).toQ : ℝ) := by
  intro i
  have h : (L2829Cq i).toQ ≤ (L2829Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2829Hwlo : ∀ i, ((L2829Cq i).toQ : ℝ) - ((L2829Lo i).toQ : ℝ) ≤ ((L2829Wq i).toQ : ℝ) := by
  intro i
  have h : (L2829Cq i).toQ - (L2829Lo i).toQ ≤ (L2829Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2829Hwhi : ∀ i, ((L2829Hi i).toQ : ℝ) - ((L2829Cq i).toQ : ℝ) ≤ ((L2829Wq i).toQ : ℝ) := by
  intro i
  have h : (L2829Hi i).toQ - (L2829Cq i).toQ ≤ (L2829Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2829Ctx : NLCtx L2829Cert :=
  mkCtx L2829Cert L2829Hlo L2829Hhi L2829Hwlo L2829Hwhi

/-- **The packed terminal accepts `L2829`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2829Term : pCheckTerm L2829W L2829Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2829TermPos : ∀ x ∈ L2829Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2829Ctx) L2829W_le L2829W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2829Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2829Shape pshapes_len)
    L2829Shape hpos hfoldPS L2829Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2829Bank {x : Fin 6 → ℝ} (hx : x ∈ L2829Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2829TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2830 -/

def L2830Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2830Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2830Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(231867 : Int), 99999⟩]
def L2830Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2830Cert : NLICert6 := mkRad2Cert L2830Lo L2830Hi L2830Cq L2830Wq

def L2830W : Fin 6 → PInt := rad2W L2830Cert

theorem L2830W_le : ∀ i, (L2830Cert.wq i).toQ ≤ (L2830W i).toQ := rad2W_le _

theorem L2830W_nonneg : ∀ i, 0 ≤ (L2830Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2830Wq i).toQ := by fin_cases i <;> norm_num [L2830Wq, QR.toQ]
  exact h

theorem L2830Shape : L2830Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2830Hlo : ∀ i, ((L2830Lo i).toQ : ℝ) ≤ ((L2830Cq i).toQ : ℝ) := by
  intro i
  have h : (L2830Lo i).toQ ≤ (L2830Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2830Hhi : ∀ i, ((L2830Cq i).toQ : ℝ) ≤ ((L2830Hi i).toQ : ℝ) := by
  intro i
  have h : (L2830Cq i).toQ ≤ (L2830Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2830Hwlo : ∀ i, ((L2830Cq i).toQ : ℝ) - ((L2830Lo i).toQ : ℝ) ≤ ((L2830Wq i).toQ : ℝ) := by
  intro i
  have h : (L2830Cq i).toQ - (L2830Lo i).toQ ≤ (L2830Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2830Hwhi : ∀ i, ((L2830Hi i).toQ : ℝ) - ((L2830Cq i).toQ : ℝ) ≤ ((L2830Wq i).toQ : ℝ) := by
  intro i
  have h : (L2830Hi i).toQ - (L2830Cq i).toQ ≤ (L2830Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2830Ctx : NLCtx L2830Cert :=
  mkCtx L2830Cert L2830Hlo L2830Hhi L2830Hwlo L2830Hwhi

/-- **The packed terminal accepts `L2830`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2830Term : pCheckTerm L2830W L2830Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2830TermPos : ∀ x ∈ L2830Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2830Ctx) L2830W_le L2830W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2830Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2830Shape pshapes_len)
    L2830Shape hpos hfoldPS L2830Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2830Bank {x : Fin 6 → ℝ} (hx : x ∈ L2830Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2830TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2831 -/

def L2831Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2831Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(22897 : Int), 9999⟩]
def L2831Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2831Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2831Cert : NLICert6 := mkRad2Cert L2831Lo L2831Hi L2831Cq L2831Wq

def L2831W : Fin 6 → PInt := rad2W L2831Cert

theorem L2831W_le : ∀ i, (L2831Cert.wq i).toQ ≤ (L2831W i).toQ := rad2W_le _

theorem L2831W_nonneg : ∀ i, 0 ≤ (L2831Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2831Wq i).toQ := by fin_cases i <;> norm_num [L2831Wq, QR.toQ]
  exact h

theorem L2831Shape : L2831Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2831Hlo : ∀ i, ((L2831Lo i).toQ : ℝ) ≤ ((L2831Cq i).toQ : ℝ) := by
  intro i
  have h : (L2831Lo i).toQ ≤ (L2831Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2831Hhi : ∀ i, ((L2831Cq i).toQ : ℝ) ≤ ((L2831Hi i).toQ : ℝ) := by
  intro i
  have h : (L2831Cq i).toQ ≤ (L2831Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2831Hwlo : ∀ i, ((L2831Cq i).toQ : ℝ) - ((L2831Lo i).toQ : ℝ) ≤ ((L2831Wq i).toQ : ℝ) := by
  intro i
  have h : (L2831Cq i).toQ - (L2831Lo i).toQ ≤ (L2831Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2831Hwhi : ∀ i, ((L2831Hi i).toQ : ℝ) - ((L2831Cq i).toQ : ℝ) ≤ ((L2831Wq i).toQ : ℝ) := by
  intro i
  have h : (L2831Hi i).toQ - (L2831Cq i).toQ ≤ (L2831Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2831Ctx : NLCtx L2831Cert :=
  mkCtx L2831Cert L2831Hlo L2831Hhi L2831Hwlo L2831Hwhi

/-- **The packed terminal accepts `L2831`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2831Term : pCheckTerm L2831W L2831Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2831TermPos : ∀ x ∈ L2831Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2831Ctx) L2831W_le L2831W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2831Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2831Shape pshapes_len)
    L2831Shape hpos hfoldPS L2831Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2831Bank {x : Fin 6 → ℝ} (hx : x ∈ L2831Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2831TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
