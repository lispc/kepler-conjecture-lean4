/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_051 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0816 -/

def L0816Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0816Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0816Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0816Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0816Cert : NLICert6 := mkRad2Cert L0816Lo L0816Hi L0816Cq L0816Wq

def L0816W : Fin 6 → PInt := rad2W L0816Cert

theorem L0816W_le : ∀ i, (L0816Cert.wq i).toQ ≤ (L0816W i).toQ := rad2W_le _

theorem L0816W_nonneg : ∀ i, 0 ≤ (L0816Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0816Wq i).toQ := by fin_cases i <;> norm_num [L0816Wq, QR.toQ]
  exact h

theorem L0816Shape : L0816Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0816Hlo : ∀ i, ((L0816Lo i).toQ : ℝ) ≤ ((L0816Cq i).toQ : ℝ) := by
  intro i
  have h : (L0816Lo i).toQ ≤ (L0816Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0816Hhi : ∀ i, ((L0816Cq i).toQ : ℝ) ≤ ((L0816Hi i).toQ : ℝ) := by
  intro i
  have h : (L0816Cq i).toQ ≤ (L0816Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0816Hwlo : ∀ i, ((L0816Cq i).toQ : ℝ) - ((L0816Lo i).toQ : ℝ) ≤ ((L0816Wq i).toQ : ℝ) := by
  intro i
  have h : (L0816Cq i).toQ - (L0816Lo i).toQ ≤ (L0816Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0816Hwhi : ∀ i, ((L0816Hi i).toQ : ℝ) - ((L0816Cq i).toQ : ℝ) ≤ ((L0816Wq i).toQ : ℝ) := by
  intro i
  have h : (L0816Hi i).toQ - (L0816Cq i).toQ ≤ (L0816Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0816Ctx : NLCtx L0816Cert :=
  mkCtx L0816Cert L0816Hlo L0816Hhi L0816Hwlo L0816Hwhi

/-- **The packed terminal accepts `L0816`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0816Term : pCheckTerm L0816W L0816Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0816TermPos : ∀ x ∈ L0816Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0816Ctx) L0816W_le L0816W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0816Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0816Shape pshapes_len)
    L0816Shape hpos hfoldPS L0816Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0816Bank {x : Fin 6 → ℝ} (hx : x ∈ L0816Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0816TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0817 -/

def L0817Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0817Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0817Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0817Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0817Cert : NLICert6 := mkRad2Cert L0817Lo L0817Hi L0817Cq L0817Wq

def L0817W : Fin 6 → PInt := rad2W L0817Cert

theorem L0817W_le : ∀ i, (L0817Cert.wq i).toQ ≤ (L0817W i).toQ := rad2W_le _

theorem L0817W_nonneg : ∀ i, 0 ≤ (L0817Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0817Wq i).toQ := by fin_cases i <;> norm_num [L0817Wq, QR.toQ]
  exact h

theorem L0817Shape : L0817Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0817Hlo : ∀ i, ((L0817Lo i).toQ : ℝ) ≤ ((L0817Cq i).toQ : ℝ) := by
  intro i
  have h : (L0817Lo i).toQ ≤ (L0817Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0817Hhi : ∀ i, ((L0817Cq i).toQ : ℝ) ≤ ((L0817Hi i).toQ : ℝ) := by
  intro i
  have h : (L0817Cq i).toQ ≤ (L0817Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0817Hwlo : ∀ i, ((L0817Cq i).toQ : ℝ) - ((L0817Lo i).toQ : ℝ) ≤ ((L0817Wq i).toQ : ℝ) := by
  intro i
  have h : (L0817Cq i).toQ - (L0817Lo i).toQ ≤ (L0817Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0817Hwhi : ∀ i, ((L0817Hi i).toQ : ℝ) - ((L0817Cq i).toQ : ℝ) ≤ ((L0817Wq i).toQ : ℝ) := by
  intro i
  have h : (L0817Hi i).toQ - (L0817Cq i).toQ ≤ (L0817Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0817Ctx : NLCtx L0817Cert :=
  mkCtx L0817Cert L0817Hlo L0817Hhi L0817Hwlo L0817Hwhi

/-- **The packed terminal accepts `L0817`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0817Term : pCheckTerm L0817W L0817Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0817TermPos : ∀ x ∈ L0817Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0817Ctx) L0817W_le L0817W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0817Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0817Shape pshapes_len)
    L0817Shape hpos hfoldPS L0817Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0817Bank {x : Fin 6 → ℝ} (hx : x ∈ L0817Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0817TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0818 -/

def L0818Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0818Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0818Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0818Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0818Cert : NLICert6 := mkRad2Cert L0818Lo L0818Hi L0818Cq L0818Wq

def L0818W : Fin 6 → PInt := rad2W L0818Cert

theorem L0818W_le : ∀ i, (L0818Cert.wq i).toQ ≤ (L0818W i).toQ := rad2W_le _

theorem L0818W_nonneg : ∀ i, 0 ≤ (L0818Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0818Wq i).toQ := by fin_cases i <;> norm_num [L0818Wq, QR.toQ]
  exact h

theorem L0818Shape : L0818Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0818Hlo : ∀ i, ((L0818Lo i).toQ : ℝ) ≤ ((L0818Cq i).toQ : ℝ) := by
  intro i
  have h : (L0818Lo i).toQ ≤ (L0818Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0818Hhi : ∀ i, ((L0818Cq i).toQ : ℝ) ≤ ((L0818Hi i).toQ : ℝ) := by
  intro i
  have h : (L0818Cq i).toQ ≤ (L0818Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0818Hwlo : ∀ i, ((L0818Cq i).toQ : ℝ) - ((L0818Lo i).toQ : ℝ) ≤ ((L0818Wq i).toQ : ℝ) := by
  intro i
  have h : (L0818Cq i).toQ - (L0818Lo i).toQ ≤ (L0818Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0818Hwhi : ∀ i, ((L0818Hi i).toQ : ℝ) - ((L0818Cq i).toQ : ℝ) ≤ ((L0818Wq i).toQ : ℝ) := by
  intro i
  have h : (L0818Hi i).toQ - (L0818Cq i).toQ ≤ (L0818Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0818Ctx : NLCtx L0818Cert :=
  mkCtx L0818Cert L0818Hlo L0818Hhi L0818Hwlo L0818Hwhi

/-- **The packed terminal accepts `L0818`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0818Term : pCheckTerm L0818W L0818Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0818TermPos : ∀ x ∈ L0818Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0818Ctx) L0818W_le L0818W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0818Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0818Shape pshapes_len)
    L0818Shape hpos hfoldPS L0818Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0818Bank {x : Fin 6 → ℝ} (hx : x ∈ L0818Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0818TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0819 -/

def L0819Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0819Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0819Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0819Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0819Cert : NLICert6 := mkRad2Cert L0819Lo L0819Hi L0819Cq L0819Wq

def L0819W : Fin 6 → PInt := rad2W L0819Cert

theorem L0819W_le : ∀ i, (L0819Cert.wq i).toQ ≤ (L0819W i).toQ := rad2W_le _

theorem L0819W_nonneg : ∀ i, 0 ≤ (L0819Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0819Wq i).toQ := by fin_cases i <;> norm_num [L0819Wq, QR.toQ]
  exact h

theorem L0819Shape : L0819Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0819Hlo : ∀ i, ((L0819Lo i).toQ : ℝ) ≤ ((L0819Cq i).toQ : ℝ) := by
  intro i
  have h : (L0819Lo i).toQ ≤ (L0819Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0819Hhi : ∀ i, ((L0819Cq i).toQ : ℝ) ≤ ((L0819Hi i).toQ : ℝ) := by
  intro i
  have h : (L0819Cq i).toQ ≤ (L0819Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0819Hwlo : ∀ i, ((L0819Cq i).toQ : ℝ) - ((L0819Lo i).toQ : ℝ) ≤ ((L0819Wq i).toQ : ℝ) := by
  intro i
  have h : (L0819Cq i).toQ - (L0819Lo i).toQ ≤ (L0819Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0819Hwhi : ∀ i, ((L0819Hi i).toQ : ℝ) - ((L0819Cq i).toQ : ℝ) ≤ ((L0819Wq i).toQ : ℝ) := by
  intro i
  have h : (L0819Hi i).toQ - (L0819Cq i).toQ ≤ (L0819Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0819Ctx : NLCtx L0819Cert :=
  mkCtx L0819Cert L0819Hlo L0819Hhi L0819Hwlo L0819Hwhi

/-- **The packed terminal accepts `L0819`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0819Term : pCheckTerm L0819W L0819Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0819TermPos : ∀ x ∈ L0819Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0819Ctx) L0819W_le L0819W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0819Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0819Shape pshapes_len)
    L0819Shape hpos hfoldPS L0819Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0819Bank {x : Fin 6 → ℝ} (hx : x ∈ L0819Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0819TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0820 -/

def L0820Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0820Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0820Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0820Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0820Cert : NLICert6 := mkRad2Cert L0820Lo L0820Hi L0820Cq L0820Wq

def L0820W : Fin 6 → PInt := rad2W L0820Cert

theorem L0820W_le : ∀ i, (L0820Cert.wq i).toQ ≤ (L0820W i).toQ := rad2W_le _

theorem L0820W_nonneg : ∀ i, 0 ≤ (L0820Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0820Wq i).toQ := by fin_cases i <;> norm_num [L0820Wq, QR.toQ]
  exact h

theorem L0820Shape : L0820Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0820Hlo : ∀ i, ((L0820Lo i).toQ : ℝ) ≤ ((L0820Cq i).toQ : ℝ) := by
  intro i
  have h : (L0820Lo i).toQ ≤ (L0820Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0820Hhi : ∀ i, ((L0820Cq i).toQ : ℝ) ≤ ((L0820Hi i).toQ : ℝ) := by
  intro i
  have h : (L0820Cq i).toQ ≤ (L0820Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0820Hwlo : ∀ i, ((L0820Cq i).toQ : ℝ) - ((L0820Lo i).toQ : ℝ) ≤ ((L0820Wq i).toQ : ℝ) := by
  intro i
  have h : (L0820Cq i).toQ - (L0820Lo i).toQ ≤ (L0820Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0820Hwhi : ∀ i, ((L0820Hi i).toQ : ℝ) - ((L0820Cq i).toQ : ℝ) ≤ ((L0820Wq i).toQ : ℝ) := by
  intro i
  have h : (L0820Hi i).toQ - (L0820Cq i).toQ ≤ (L0820Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0820Ctx : NLCtx L0820Cert :=
  mkCtx L0820Cert L0820Hlo L0820Hhi L0820Hwlo L0820Hwhi

/-- **The packed terminal accepts `L0820`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0820Term : pCheckTerm L0820W L0820Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0820TermPos : ∀ x ∈ L0820Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0820Ctx) L0820W_le L0820W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0820Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0820Shape pshapes_len)
    L0820Shape hpos hfoldPS L0820Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0820Bank {x : Fin 6 → ℝ} (hx : x ∈ L0820Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0820TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0821 -/

def L0821Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0821Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0821Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0821Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0821Cert : NLICert6 := mkRad2Cert L0821Lo L0821Hi L0821Cq L0821Wq

def L0821W : Fin 6 → PInt := rad2W L0821Cert

theorem L0821W_le : ∀ i, (L0821Cert.wq i).toQ ≤ (L0821W i).toQ := rad2W_le _

theorem L0821W_nonneg : ∀ i, 0 ≤ (L0821Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0821Wq i).toQ := by fin_cases i <;> norm_num [L0821Wq, QR.toQ]
  exact h

theorem L0821Shape : L0821Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0821Hlo : ∀ i, ((L0821Lo i).toQ : ℝ) ≤ ((L0821Cq i).toQ : ℝ) := by
  intro i
  have h : (L0821Lo i).toQ ≤ (L0821Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0821Hhi : ∀ i, ((L0821Cq i).toQ : ℝ) ≤ ((L0821Hi i).toQ : ℝ) := by
  intro i
  have h : (L0821Cq i).toQ ≤ (L0821Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0821Hwlo : ∀ i, ((L0821Cq i).toQ : ℝ) - ((L0821Lo i).toQ : ℝ) ≤ ((L0821Wq i).toQ : ℝ) := by
  intro i
  have h : (L0821Cq i).toQ - (L0821Lo i).toQ ≤ (L0821Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0821Hwhi : ∀ i, ((L0821Hi i).toQ : ℝ) - ((L0821Cq i).toQ : ℝ) ≤ ((L0821Wq i).toQ : ℝ) := by
  intro i
  have h : (L0821Hi i).toQ - (L0821Cq i).toQ ≤ (L0821Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0821Ctx : NLCtx L0821Cert :=
  mkCtx L0821Cert L0821Hlo L0821Hhi L0821Hwlo L0821Hwhi

/-- **The packed terminal accepts `L0821`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0821Term : pCheckTerm L0821W L0821Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0821TermPos : ∀ x ∈ L0821Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0821Ctx) L0821W_le L0821W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0821Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0821Shape pshapes_len)
    L0821Shape hpos hfoldPS L0821Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0821Bank {x : Fin 6 → ℝ} (hx : x ∈ L0821Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0821TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0822 -/

def L0822Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0822Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0822Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0822Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0822Cert : NLICert6 := mkRad2Cert L0822Lo L0822Hi L0822Cq L0822Wq

def L0822W : Fin 6 → PInt := rad2W L0822Cert

theorem L0822W_le : ∀ i, (L0822Cert.wq i).toQ ≤ (L0822W i).toQ := rad2W_le _

theorem L0822W_nonneg : ∀ i, 0 ≤ (L0822Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0822Wq i).toQ := by fin_cases i <;> norm_num [L0822Wq, QR.toQ]
  exact h

theorem L0822Shape : L0822Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0822Hlo : ∀ i, ((L0822Lo i).toQ : ℝ) ≤ ((L0822Cq i).toQ : ℝ) := by
  intro i
  have h : (L0822Lo i).toQ ≤ (L0822Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0822Hhi : ∀ i, ((L0822Cq i).toQ : ℝ) ≤ ((L0822Hi i).toQ : ℝ) := by
  intro i
  have h : (L0822Cq i).toQ ≤ (L0822Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0822Hwlo : ∀ i, ((L0822Cq i).toQ : ℝ) - ((L0822Lo i).toQ : ℝ) ≤ ((L0822Wq i).toQ : ℝ) := by
  intro i
  have h : (L0822Cq i).toQ - (L0822Lo i).toQ ≤ (L0822Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0822Hwhi : ∀ i, ((L0822Hi i).toQ : ℝ) - ((L0822Cq i).toQ : ℝ) ≤ ((L0822Wq i).toQ : ℝ) := by
  intro i
  have h : (L0822Hi i).toQ - (L0822Cq i).toQ ≤ (L0822Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0822Ctx : NLCtx L0822Cert :=
  mkCtx L0822Cert L0822Hlo L0822Hhi L0822Hwlo L0822Hwhi

/-- **The packed terminal accepts `L0822`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0822Term : pCheckTerm L0822W L0822Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0822TermPos : ∀ x ∈ L0822Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0822Ctx) L0822W_le L0822W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0822Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0822Shape pshapes_len)
    L0822Shape hpos hfoldPS L0822Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0822Bank {x : Fin 6 → ℝ} (hx : x ∈ L0822Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0822TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0823 -/

def L0823Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0823Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0823Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0823Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0823Cert : NLICert6 := mkRad2Cert L0823Lo L0823Hi L0823Cq L0823Wq

def L0823W : Fin 6 → PInt := rad2W L0823Cert

theorem L0823W_le : ∀ i, (L0823Cert.wq i).toQ ≤ (L0823W i).toQ := rad2W_le _

theorem L0823W_nonneg : ∀ i, 0 ≤ (L0823Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0823Wq i).toQ := by fin_cases i <;> norm_num [L0823Wq, QR.toQ]
  exact h

theorem L0823Shape : L0823Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0823Hlo : ∀ i, ((L0823Lo i).toQ : ℝ) ≤ ((L0823Cq i).toQ : ℝ) := by
  intro i
  have h : (L0823Lo i).toQ ≤ (L0823Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0823Hhi : ∀ i, ((L0823Cq i).toQ : ℝ) ≤ ((L0823Hi i).toQ : ℝ) := by
  intro i
  have h : (L0823Cq i).toQ ≤ (L0823Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0823Hwlo : ∀ i, ((L0823Cq i).toQ : ℝ) - ((L0823Lo i).toQ : ℝ) ≤ ((L0823Wq i).toQ : ℝ) := by
  intro i
  have h : (L0823Cq i).toQ - (L0823Lo i).toQ ≤ (L0823Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0823Hwhi : ∀ i, ((L0823Hi i).toQ : ℝ) - ((L0823Cq i).toQ : ℝ) ≤ ((L0823Wq i).toQ : ℝ) := by
  intro i
  have h : (L0823Hi i).toQ - (L0823Cq i).toQ ≤ (L0823Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0823Ctx : NLCtx L0823Cert :=
  mkCtx L0823Cert L0823Hlo L0823Hhi L0823Hwlo L0823Hwhi

/-- **The packed terminal accepts `L0823`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0823Term : pCheckTerm L0823W L0823Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0823TermPos : ∀ x ∈ L0823Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0823Ctx) L0823W_le L0823W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0823Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0823Shape pshapes_len)
    L0823Shape hpos hfoldPS L0823Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0823Bank {x : Fin 6 → ℝ} (hx : x ∈ L0823Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0823TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0824 -/

def L0824Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩]
def L0824Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0824Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0824Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0824Cert : NLICert6 := mkRad2Cert L0824Lo L0824Hi L0824Cq L0824Wq

def L0824W : Fin 6 → PInt := rad2W L0824Cert

theorem L0824W_le : ∀ i, (L0824Cert.wq i).toQ ≤ (L0824W i).toQ := rad2W_le _

theorem L0824W_nonneg : ∀ i, 0 ≤ (L0824Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0824Wq i).toQ := by fin_cases i <;> norm_num [L0824Wq, QR.toQ]
  exact h

theorem L0824Shape : L0824Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0824Hlo : ∀ i, ((L0824Lo i).toQ : ℝ) ≤ ((L0824Cq i).toQ : ℝ) := by
  intro i
  have h : (L0824Lo i).toQ ≤ (L0824Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0824Hhi : ∀ i, ((L0824Cq i).toQ : ℝ) ≤ ((L0824Hi i).toQ : ℝ) := by
  intro i
  have h : (L0824Cq i).toQ ≤ (L0824Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0824Hwlo : ∀ i, ((L0824Cq i).toQ : ℝ) - ((L0824Lo i).toQ : ℝ) ≤ ((L0824Wq i).toQ : ℝ) := by
  intro i
  have h : (L0824Cq i).toQ - (L0824Lo i).toQ ≤ (L0824Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0824Hwhi : ∀ i, ((L0824Hi i).toQ : ℝ) - ((L0824Cq i).toQ : ℝ) ≤ ((L0824Wq i).toQ : ℝ) := by
  intro i
  have h : (L0824Hi i).toQ - (L0824Cq i).toQ ≤ (L0824Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0824Ctx : NLCtx L0824Cert :=
  mkCtx L0824Cert L0824Hlo L0824Hhi L0824Hwlo L0824Hwhi

/-- **The packed terminal accepts `L0824`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0824Term : pCheckTerm L0824W L0824Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0824TermPos : ∀ x ∈ L0824Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0824Ctx) L0824W_le L0824W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0824Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0824Shape pshapes_len)
    L0824Shape hpos hfoldPS L0824Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0824Bank {x : Fin 6 → ℝ} (hx : x ∈ L0824Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0824TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0825 -/

def L0825Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0825Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0825Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0825Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0825Cert : NLICert6 := mkRad2Cert L0825Lo L0825Hi L0825Cq L0825Wq

def L0825W : Fin 6 → PInt := rad2W L0825Cert

theorem L0825W_le : ∀ i, (L0825Cert.wq i).toQ ≤ (L0825W i).toQ := rad2W_le _

theorem L0825W_nonneg : ∀ i, 0 ≤ (L0825Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0825Wq i).toQ := by fin_cases i <;> norm_num [L0825Wq, QR.toQ]
  exact h

theorem L0825Shape : L0825Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0825Hlo : ∀ i, ((L0825Lo i).toQ : ℝ) ≤ ((L0825Cq i).toQ : ℝ) := by
  intro i
  have h : (L0825Lo i).toQ ≤ (L0825Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0825Hhi : ∀ i, ((L0825Cq i).toQ : ℝ) ≤ ((L0825Hi i).toQ : ℝ) := by
  intro i
  have h : (L0825Cq i).toQ ≤ (L0825Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0825Hwlo : ∀ i, ((L0825Cq i).toQ : ℝ) - ((L0825Lo i).toQ : ℝ) ≤ ((L0825Wq i).toQ : ℝ) := by
  intro i
  have h : (L0825Cq i).toQ - (L0825Lo i).toQ ≤ (L0825Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0825Hwhi : ∀ i, ((L0825Hi i).toQ : ℝ) - ((L0825Cq i).toQ : ℝ) ≤ ((L0825Wq i).toQ : ℝ) := by
  intro i
  have h : (L0825Hi i).toQ - (L0825Cq i).toQ ≤ (L0825Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0825Ctx : NLCtx L0825Cert :=
  mkCtx L0825Cert L0825Hlo L0825Hhi L0825Hwlo L0825Hwhi

/-- **The packed terminal accepts `L0825`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0825Term : pCheckTerm L0825W L0825Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0825TermPos : ∀ x ∈ L0825Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0825Ctx) L0825W_le L0825W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0825Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0825Shape pshapes_len)
    L0825Shape hpos hfoldPS L0825Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0825Bank {x : Fin 6 → ℝ} (hx : x ∈ L0825Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0825TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0826 -/

def L0826Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0826Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0826Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0826Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0826Cert : NLICert6 := mkRad2Cert L0826Lo L0826Hi L0826Cq L0826Wq

def L0826W : Fin 6 → PInt := rad2W L0826Cert

theorem L0826W_le : ∀ i, (L0826Cert.wq i).toQ ≤ (L0826W i).toQ := rad2W_le _

theorem L0826W_nonneg : ∀ i, 0 ≤ (L0826Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0826Wq i).toQ := by fin_cases i <;> norm_num [L0826Wq, QR.toQ]
  exact h

theorem L0826Shape : L0826Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0826Hlo : ∀ i, ((L0826Lo i).toQ : ℝ) ≤ ((L0826Cq i).toQ : ℝ) := by
  intro i
  have h : (L0826Lo i).toQ ≤ (L0826Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0826Hhi : ∀ i, ((L0826Cq i).toQ : ℝ) ≤ ((L0826Hi i).toQ : ℝ) := by
  intro i
  have h : (L0826Cq i).toQ ≤ (L0826Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0826Hwlo : ∀ i, ((L0826Cq i).toQ : ℝ) - ((L0826Lo i).toQ : ℝ) ≤ ((L0826Wq i).toQ : ℝ) := by
  intro i
  have h : (L0826Cq i).toQ - (L0826Lo i).toQ ≤ (L0826Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0826Hwhi : ∀ i, ((L0826Hi i).toQ : ℝ) - ((L0826Cq i).toQ : ℝ) ≤ ((L0826Wq i).toQ : ℝ) := by
  intro i
  have h : (L0826Hi i).toQ - (L0826Cq i).toQ ≤ (L0826Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0826Ctx : NLCtx L0826Cert :=
  mkCtx L0826Cert L0826Hlo L0826Hhi L0826Hwlo L0826Hwhi

/-- **The packed terminal accepts `L0826`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0826Term : pCheckTerm L0826W L0826Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0826TermPos : ∀ x ∈ L0826Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0826Ctx) L0826W_le L0826W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0826Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0826Shape pshapes_len)
    L0826Shape hpos hfoldPS L0826Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0826Bank {x : Fin 6 → ℝ} (hx : x ∈ L0826Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0826TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0827 -/

def L0827Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0827Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0827Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0827Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0827Cert : NLICert6 := mkRad2Cert L0827Lo L0827Hi L0827Cq L0827Wq

def L0827W : Fin 6 → PInt := rad2W L0827Cert

theorem L0827W_le : ∀ i, (L0827Cert.wq i).toQ ≤ (L0827W i).toQ := rad2W_le _

theorem L0827W_nonneg : ∀ i, 0 ≤ (L0827Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0827Wq i).toQ := by fin_cases i <;> norm_num [L0827Wq, QR.toQ]
  exact h

theorem L0827Shape : L0827Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0827Hlo : ∀ i, ((L0827Lo i).toQ : ℝ) ≤ ((L0827Cq i).toQ : ℝ) := by
  intro i
  have h : (L0827Lo i).toQ ≤ (L0827Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0827Hhi : ∀ i, ((L0827Cq i).toQ : ℝ) ≤ ((L0827Hi i).toQ : ℝ) := by
  intro i
  have h : (L0827Cq i).toQ ≤ (L0827Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0827Hwlo : ∀ i, ((L0827Cq i).toQ : ℝ) - ((L0827Lo i).toQ : ℝ) ≤ ((L0827Wq i).toQ : ℝ) := by
  intro i
  have h : (L0827Cq i).toQ - (L0827Lo i).toQ ≤ (L0827Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0827Hwhi : ∀ i, ((L0827Hi i).toQ : ℝ) - ((L0827Cq i).toQ : ℝ) ≤ ((L0827Wq i).toQ : ℝ) := by
  intro i
  have h : (L0827Hi i).toQ - (L0827Cq i).toQ ≤ (L0827Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0827Ctx : NLCtx L0827Cert :=
  mkCtx L0827Cert L0827Hlo L0827Hhi L0827Hwlo L0827Hwhi

/-- **The packed terminal accepts `L0827`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0827Term : pCheckTerm L0827W L0827Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0827TermPos : ∀ x ∈ L0827Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0827Ctx) L0827W_le L0827W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0827Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0827Shape pshapes_len)
    L0827Shape hpos hfoldPS L0827Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0827Bank {x : Fin 6 → ℝ} (hx : x ∈ L0827Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0827TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0828 -/

def L0828Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0828Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0828Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0828Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0828Cert : NLICert6 := mkRad2Cert L0828Lo L0828Hi L0828Cq L0828Wq

def L0828W : Fin 6 → PInt := rad2W L0828Cert

theorem L0828W_le : ∀ i, (L0828Cert.wq i).toQ ≤ (L0828W i).toQ := rad2W_le _

theorem L0828W_nonneg : ∀ i, 0 ≤ (L0828Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0828Wq i).toQ := by fin_cases i <;> norm_num [L0828Wq, QR.toQ]
  exact h

theorem L0828Shape : L0828Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0828Hlo : ∀ i, ((L0828Lo i).toQ : ℝ) ≤ ((L0828Cq i).toQ : ℝ) := by
  intro i
  have h : (L0828Lo i).toQ ≤ (L0828Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0828Hhi : ∀ i, ((L0828Cq i).toQ : ℝ) ≤ ((L0828Hi i).toQ : ℝ) := by
  intro i
  have h : (L0828Cq i).toQ ≤ (L0828Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0828Hwlo : ∀ i, ((L0828Cq i).toQ : ℝ) - ((L0828Lo i).toQ : ℝ) ≤ ((L0828Wq i).toQ : ℝ) := by
  intro i
  have h : (L0828Cq i).toQ - (L0828Lo i).toQ ≤ (L0828Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0828Hwhi : ∀ i, ((L0828Hi i).toQ : ℝ) - ((L0828Cq i).toQ : ℝ) ≤ ((L0828Wq i).toQ : ℝ) := by
  intro i
  have h : (L0828Hi i).toQ - (L0828Cq i).toQ ≤ (L0828Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0828Ctx : NLCtx L0828Cert :=
  mkCtx L0828Cert L0828Hlo L0828Hhi L0828Hwlo L0828Hwhi

/-- **The packed terminal accepts `L0828`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0828Term : pCheckTerm L0828W L0828Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0828TermPos : ∀ x ∈ L0828Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0828Ctx) L0828W_le L0828W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0828Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0828Shape pshapes_len)
    L0828Shape hpos hfoldPS L0828Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0828Bank {x : Fin 6 → ℝ} (hx : x ∈ L0828Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0828TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0829 -/

def L0829Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0829Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0829Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0829Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0829Cert : NLICert6 := mkRad2Cert L0829Lo L0829Hi L0829Cq L0829Wq

def L0829W : Fin 6 → PInt := rad2W L0829Cert

theorem L0829W_le : ∀ i, (L0829Cert.wq i).toQ ≤ (L0829W i).toQ := rad2W_le _

theorem L0829W_nonneg : ∀ i, 0 ≤ (L0829Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0829Wq i).toQ := by fin_cases i <;> norm_num [L0829Wq, QR.toQ]
  exact h

theorem L0829Shape : L0829Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0829Hlo : ∀ i, ((L0829Lo i).toQ : ℝ) ≤ ((L0829Cq i).toQ : ℝ) := by
  intro i
  have h : (L0829Lo i).toQ ≤ (L0829Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0829Hhi : ∀ i, ((L0829Cq i).toQ : ℝ) ≤ ((L0829Hi i).toQ : ℝ) := by
  intro i
  have h : (L0829Cq i).toQ ≤ (L0829Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0829Hwlo : ∀ i, ((L0829Cq i).toQ : ℝ) - ((L0829Lo i).toQ : ℝ) ≤ ((L0829Wq i).toQ : ℝ) := by
  intro i
  have h : (L0829Cq i).toQ - (L0829Lo i).toQ ≤ (L0829Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0829Hwhi : ∀ i, ((L0829Hi i).toQ : ℝ) - ((L0829Cq i).toQ : ℝ) ≤ ((L0829Wq i).toQ : ℝ) := by
  intro i
  have h : (L0829Hi i).toQ - (L0829Cq i).toQ ≤ (L0829Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0829Ctx : NLCtx L0829Cert :=
  mkCtx L0829Cert L0829Hlo L0829Hhi L0829Hwlo L0829Hwhi

/-- **The packed terminal accepts `L0829`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0829Term : pCheckTerm L0829W L0829Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0829TermPos : ∀ x ∈ L0829Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0829Ctx) L0829W_le L0829W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0829Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0829Shape pshapes_len)
    L0829Shape hpos hfoldPS L0829Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0829Bank {x : Fin 6 → ℝ} (hx : x ∈ L0829Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0829TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0830 -/

def L0830Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0830Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0830Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0830Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0830Cert : NLICert6 := mkRad2Cert L0830Lo L0830Hi L0830Cq L0830Wq

def L0830W : Fin 6 → PInt := rad2W L0830Cert

theorem L0830W_le : ∀ i, (L0830Cert.wq i).toQ ≤ (L0830W i).toQ := rad2W_le _

theorem L0830W_nonneg : ∀ i, 0 ≤ (L0830Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0830Wq i).toQ := by fin_cases i <;> norm_num [L0830Wq, QR.toQ]
  exact h

theorem L0830Shape : L0830Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0830Hlo : ∀ i, ((L0830Lo i).toQ : ℝ) ≤ ((L0830Cq i).toQ : ℝ) := by
  intro i
  have h : (L0830Lo i).toQ ≤ (L0830Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0830Hhi : ∀ i, ((L0830Cq i).toQ : ℝ) ≤ ((L0830Hi i).toQ : ℝ) := by
  intro i
  have h : (L0830Cq i).toQ ≤ (L0830Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0830Hwlo : ∀ i, ((L0830Cq i).toQ : ℝ) - ((L0830Lo i).toQ : ℝ) ≤ ((L0830Wq i).toQ : ℝ) := by
  intro i
  have h : (L0830Cq i).toQ - (L0830Lo i).toQ ≤ (L0830Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0830Hwhi : ∀ i, ((L0830Hi i).toQ : ℝ) - ((L0830Cq i).toQ : ℝ) ≤ ((L0830Wq i).toQ : ℝ) := by
  intro i
  have h : (L0830Hi i).toQ - (L0830Cq i).toQ ≤ (L0830Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0830Ctx : NLCtx L0830Cert :=
  mkCtx L0830Cert L0830Hlo L0830Hhi L0830Hwlo L0830Hwhi

/-- **The packed terminal accepts `L0830`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0830Term : pCheckTerm L0830W L0830Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0830TermPos : ∀ x ∈ L0830Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0830Ctx) L0830W_le L0830W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0830Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0830Shape pshapes_len)
    L0830Shape hpos hfoldPS L0830Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0830Bank {x : Fin 6 → ℝ} (hx : x ∈ L0830Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0830TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0831 -/

def L0831Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L0831Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L0831Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L0831Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0831Cert : NLICert6 := mkRad2Cert L0831Lo L0831Hi L0831Cq L0831Wq

def L0831W : Fin 6 → PInt := rad2W L0831Cert

theorem L0831W_le : ∀ i, (L0831Cert.wq i).toQ ≤ (L0831W i).toQ := rad2W_le _

theorem L0831W_nonneg : ∀ i, 0 ≤ (L0831Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0831Wq i).toQ := by fin_cases i <;> norm_num [L0831Wq, QR.toQ]
  exact h

theorem L0831Shape : L0831Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0831Hlo : ∀ i, ((L0831Lo i).toQ : ℝ) ≤ ((L0831Cq i).toQ : ℝ) := by
  intro i
  have h : (L0831Lo i).toQ ≤ (L0831Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0831Hhi : ∀ i, ((L0831Cq i).toQ : ℝ) ≤ ((L0831Hi i).toQ : ℝ) := by
  intro i
  have h : (L0831Cq i).toQ ≤ (L0831Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0831Hwlo : ∀ i, ((L0831Cq i).toQ : ℝ) - ((L0831Lo i).toQ : ℝ) ≤ ((L0831Wq i).toQ : ℝ) := by
  intro i
  have h : (L0831Cq i).toQ - (L0831Lo i).toQ ≤ (L0831Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0831Hwhi : ∀ i, ((L0831Hi i).toQ : ℝ) - ((L0831Cq i).toQ : ℝ) ≤ ((L0831Wq i).toQ : ℝ) := by
  intro i
  have h : (L0831Hi i).toQ - (L0831Cq i).toQ ≤ (L0831Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0831Ctx : NLCtx L0831Cert :=
  mkCtx L0831Cert L0831Hlo L0831Hhi L0831Hwlo L0831Hwhi

/-- **The packed terminal accepts `L0831`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0831Term : pCheckTerm L0831W L0831Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0831TermPos : ∀ x ∈ L0831Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0831Ctx) L0831W_le L0831W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0831Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0831Shape pshapes_len)
    L0831Shape hpos hfoldPS L0831Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0831Bank {x : Fin 6 → ℝ} (hx : x ∈ L0831Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0831TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
