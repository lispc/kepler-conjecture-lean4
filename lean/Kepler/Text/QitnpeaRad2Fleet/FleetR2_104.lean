/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_104 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1664 -/

def L1664Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1664Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1664Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1664Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1664Cert : NLICert6 := mkRad2Cert L1664Lo L1664Hi L1664Cq L1664Wq

def L1664W : Fin 6 → PInt := rad2W L1664Cert

theorem L1664W_le : ∀ i, (L1664Cert.wq i).toQ ≤ (L1664W i).toQ := rad2W_le _

theorem L1664W_nonneg : ∀ i, 0 ≤ (L1664Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1664Wq i).toQ := by fin_cases i <;> norm_num [L1664Wq, QR.toQ]
  exact h

theorem L1664Shape : L1664Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1664Hlo : ∀ i, ((L1664Lo i).toQ : ℝ) ≤ ((L1664Cq i).toQ : ℝ) := by
  intro i
  have h : (L1664Lo i).toQ ≤ (L1664Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1664Hhi : ∀ i, ((L1664Cq i).toQ : ℝ) ≤ ((L1664Hi i).toQ : ℝ) := by
  intro i
  have h : (L1664Cq i).toQ ≤ (L1664Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1664Hwlo : ∀ i, ((L1664Cq i).toQ : ℝ) - ((L1664Lo i).toQ : ℝ) ≤ ((L1664Wq i).toQ : ℝ) := by
  intro i
  have h : (L1664Cq i).toQ - (L1664Lo i).toQ ≤ (L1664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1664Hwhi : ∀ i, ((L1664Hi i).toQ : ℝ) - ((L1664Cq i).toQ : ℝ) ≤ ((L1664Wq i).toQ : ℝ) := by
  intro i
  have h : (L1664Hi i).toQ - (L1664Cq i).toQ ≤ (L1664Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1664Ctx : NLCtx L1664Cert :=
  mkCtx L1664Cert L1664Hlo L1664Hhi L1664Hwlo L1664Hwhi

/-- **The packed terminal accepts `L1664`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1664Term : pCheckTerm L1664W L1664Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1664TermPos : ∀ x ∈ L1664Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1664Ctx) L1664W_le L1664W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1664Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1664Shape pshapes_len)
    L1664Shape hpos hfoldPS L1664Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1664Bank {x : Fin 6 → ℝ} (hx : x ∈ L1664Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1664TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1665 -/

def L1665Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1665Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L1665Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1665Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1665Cert : NLICert6 := mkRad2Cert L1665Lo L1665Hi L1665Cq L1665Wq

def L1665W : Fin 6 → PInt := rad2W L1665Cert

theorem L1665W_le : ∀ i, (L1665Cert.wq i).toQ ≤ (L1665W i).toQ := rad2W_le _

theorem L1665W_nonneg : ∀ i, 0 ≤ (L1665Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1665Wq i).toQ := by fin_cases i <;> norm_num [L1665Wq, QR.toQ]
  exact h

theorem L1665Shape : L1665Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1665Hlo : ∀ i, ((L1665Lo i).toQ : ℝ) ≤ ((L1665Cq i).toQ : ℝ) := by
  intro i
  have h : (L1665Lo i).toQ ≤ (L1665Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1665Hhi : ∀ i, ((L1665Cq i).toQ : ℝ) ≤ ((L1665Hi i).toQ : ℝ) := by
  intro i
  have h : (L1665Cq i).toQ ≤ (L1665Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1665Hwlo : ∀ i, ((L1665Cq i).toQ : ℝ) - ((L1665Lo i).toQ : ℝ) ≤ ((L1665Wq i).toQ : ℝ) := by
  intro i
  have h : (L1665Cq i).toQ - (L1665Lo i).toQ ≤ (L1665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1665Hwhi : ∀ i, ((L1665Hi i).toQ : ℝ) - ((L1665Cq i).toQ : ℝ) ≤ ((L1665Wq i).toQ : ℝ) := by
  intro i
  have h : (L1665Hi i).toQ - (L1665Cq i).toQ ≤ (L1665Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1665Ctx : NLCtx L1665Cert :=
  mkCtx L1665Cert L1665Hlo L1665Hhi L1665Hwlo L1665Hwhi

/-- **The packed terminal accepts `L1665`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1665Term : pCheckTerm L1665W L1665Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1665TermPos : ∀ x ∈ L1665Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1665Ctx) L1665W_le L1665W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1665Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1665Shape pshapes_len)
    L1665Shape hpos hfoldPS L1665Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1665Bank {x : Fin 6 → ℝ} (hx : x ∈ L1665Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1665TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1666 -/

def L1666Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1666Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1666Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1666Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1666Cert : NLICert6 := mkRad2Cert L1666Lo L1666Hi L1666Cq L1666Wq

def L1666W : Fin 6 → PInt := rad2W L1666Cert

theorem L1666W_le : ∀ i, (L1666Cert.wq i).toQ ≤ (L1666W i).toQ := rad2W_le _

theorem L1666W_nonneg : ∀ i, 0 ≤ (L1666Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1666Wq i).toQ := by fin_cases i <;> norm_num [L1666Wq, QR.toQ]
  exact h

theorem L1666Shape : L1666Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1666Hlo : ∀ i, ((L1666Lo i).toQ : ℝ) ≤ ((L1666Cq i).toQ : ℝ) := by
  intro i
  have h : (L1666Lo i).toQ ≤ (L1666Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1666Hhi : ∀ i, ((L1666Cq i).toQ : ℝ) ≤ ((L1666Hi i).toQ : ℝ) := by
  intro i
  have h : (L1666Cq i).toQ ≤ (L1666Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1666Hwlo : ∀ i, ((L1666Cq i).toQ : ℝ) - ((L1666Lo i).toQ : ℝ) ≤ ((L1666Wq i).toQ : ℝ) := by
  intro i
  have h : (L1666Cq i).toQ - (L1666Lo i).toQ ≤ (L1666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1666Hwhi : ∀ i, ((L1666Hi i).toQ : ℝ) - ((L1666Cq i).toQ : ℝ) ≤ ((L1666Wq i).toQ : ℝ) := by
  intro i
  have h : (L1666Hi i).toQ - (L1666Cq i).toQ ≤ (L1666Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1666Ctx : NLCtx L1666Cert :=
  mkCtx L1666Cert L1666Hlo L1666Hhi L1666Hwlo L1666Hwhi

/-- **The packed terminal accepts `L1666`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1666Term : pCheckTerm L1666W L1666Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1666TermPos : ∀ x ∈ L1666Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1666Ctx) L1666W_le L1666W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1666Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1666Shape pshapes_len)
    L1666Shape hpos hfoldPS L1666Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1666Bank {x : Fin 6 → ℝ} (hx : x ∈ L1666Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1666TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1667 -/

def L1667Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1667Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1667Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1667Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1667Cert : NLICert6 := mkRad2Cert L1667Lo L1667Hi L1667Cq L1667Wq

def L1667W : Fin 6 → PInt := rad2W L1667Cert

theorem L1667W_le : ∀ i, (L1667Cert.wq i).toQ ≤ (L1667W i).toQ := rad2W_le _

theorem L1667W_nonneg : ∀ i, 0 ≤ (L1667Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1667Wq i).toQ := by fin_cases i <;> norm_num [L1667Wq, QR.toQ]
  exact h

theorem L1667Shape : L1667Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1667Hlo : ∀ i, ((L1667Lo i).toQ : ℝ) ≤ ((L1667Cq i).toQ : ℝ) := by
  intro i
  have h : (L1667Lo i).toQ ≤ (L1667Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1667Hhi : ∀ i, ((L1667Cq i).toQ : ℝ) ≤ ((L1667Hi i).toQ : ℝ) := by
  intro i
  have h : (L1667Cq i).toQ ≤ (L1667Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1667Hwlo : ∀ i, ((L1667Cq i).toQ : ℝ) - ((L1667Lo i).toQ : ℝ) ≤ ((L1667Wq i).toQ : ℝ) := by
  intro i
  have h : (L1667Cq i).toQ - (L1667Lo i).toQ ≤ (L1667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1667Hwhi : ∀ i, ((L1667Hi i).toQ : ℝ) - ((L1667Cq i).toQ : ℝ) ≤ ((L1667Wq i).toQ : ℝ) := by
  intro i
  have h : (L1667Hi i).toQ - (L1667Cq i).toQ ≤ (L1667Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1667Ctx : NLCtx L1667Cert :=
  mkCtx L1667Cert L1667Hlo L1667Hhi L1667Hwlo L1667Hwhi

/-- **The packed terminal accepts `L1667`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1667Term : pCheckTerm L1667W L1667Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1667TermPos : ∀ x ∈ L1667Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1667Ctx) L1667W_le L1667W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1667Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1667Shape pshapes_len)
    L1667Shape hpos hfoldPS L1667Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1667Bank {x : Fin 6 → ℝ} (hx : x ∈ L1667Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1667TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1668 -/

def L1668Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1668Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1668Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1668Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1668Cert : NLICert6 := mkRad2Cert L1668Lo L1668Hi L1668Cq L1668Wq

def L1668W : Fin 6 → PInt := rad2W L1668Cert

theorem L1668W_le : ∀ i, (L1668Cert.wq i).toQ ≤ (L1668W i).toQ := rad2W_le _

theorem L1668W_nonneg : ∀ i, 0 ≤ (L1668Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1668Wq i).toQ := by fin_cases i <;> norm_num [L1668Wq, QR.toQ]
  exact h

theorem L1668Shape : L1668Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1668Hlo : ∀ i, ((L1668Lo i).toQ : ℝ) ≤ ((L1668Cq i).toQ : ℝ) := by
  intro i
  have h : (L1668Lo i).toQ ≤ (L1668Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1668Hhi : ∀ i, ((L1668Cq i).toQ : ℝ) ≤ ((L1668Hi i).toQ : ℝ) := by
  intro i
  have h : (L1668Cq i).toQ ≤ (L1668Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1668Hwlo : ∀ i, ((L1668Cq i).toQ : ℝ) - ((L1668Lo i).toQ : ℝ) ≤ ((L1668Wq i).toQ : ℝ) := by
  intro i
  have h : (L1668Cq i).toQ - (L1668Lo i).toQ ≤ (L1668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1668Hwhi : ∀ i, ((L1668Hi i).toQ : ℝ) - ((L1668Cq i).toQ : ℝ) ≤ ((L1668Wq i).toQ : ℝ) := by
  intro i
  have h : (L1668Hi i).toQ - (L1668Cq i).toQ ≤ (L1668Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1668Ctx : NLCtx L1668Cert :=
  mkCtx L1668Cert L1668Hlo L1668Hhi L1668Hwlo L1668Hwhi

/-- **The packed terminal accepts `L1668`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1668Term : pCheckTerm L1668W L1668Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1668TermPos : ∀ x ∈ L1668Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1668Ctx) L1668W_le L1668W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1668Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1668Shape pshapes_len)
    L1668Shape hpos hfoldPS L1668Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1668Bank {x : Fin 6 → ℝ} (hx : x ∈ L1668Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1668TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1669 -/

def L1669Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1669Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1669Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1669Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1669Cert : NLICert6 := mkRad2Cert L1669Lo L1669Hi L1669Cq L1669Wq

def L1669W : Fin 6 → PInt := rad2W L1669Cert

theorem L1669W_le : ∀ i, (L1669Cert.wq i).toQ ≤ (L1669W i).toQ := rad2W_le _

theorem L1669W_nonneg : ∀ i, 0 ≤ (L1669Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1669Wq i).toQ := by fin_cases i <;> norm_num [L1669Wq, QR.toQ]
  exact h

theorem L1669Shape : L1669Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1669Hlo : ∀ i, ((L1669Lo i).toQ : ℝ) ≤ ((L1669Cq i).toQ : ℝ) := by
  intro i
  have h : (L1669Lo i).toQ ≤ (L1669Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1669Hhi : ∀ i, ((L1669Cq i).toQ : ℝ) ≤ ((L1669Hi i).toQ : ℝ) := by
  intro i
  have h : (L1669Cq i).toQ ≤ (L1669Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1669Hwlo : ∀ i, ((L1669Cq i).toQ : ℝ) - ((L1669Lo i).toQ : ℝ) ≤ ((L1669Wq i).toQ : ℝ) := by
  intro i
  have h : (L1669Cq i).toQ - (L1669Lo i).toQ ≤ (L1669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1669Hwhi : ∀ i, ((L1669Hi i).toQ : ℝ) - ((L1669Cq i).toQ : ℝ) ≤ ((L1669Wq i).toQ : ℝ) := by
  intro i
  have h : (L1669Hi i).toQ - (L1669Cq i).toQ ≤ (L1669Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1669Ctx : NLCtx L1669Cert :=
  mkCtx L1669Cert L1669Hlo L1669Hhi L1669Hwlo L1669Hwhi

/-- **The packed terminal accepts `L1669`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1669Term : pCheckTerm L1669W L1669Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1669TermPos : ∀ x ∈ L1669Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1669Ctx) L1669W_le L1669W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1669Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1669Shape pshapes_len)
    L1669Shape hpos hfoldPS L1669Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1669Bank {x : Fin 6 → ℝ} (hx : x ∈ L1669Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1669TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1670 -/

def L1670Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1670Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1670Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1670Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1670Cert : NLICert6 := mkRad2Cert L1670Lo L1670Hi L1670Cq L1670Wq

def L1670W : Fin 6 → PInt := rad2W L1670Cert

theorem L1670W_le : ∀ i, (L1670Cert.wq i).toQ ≤ (L1670W i).toQ := rad2W_le _

theorem L1670W_nonneg : ∀ i, 0 ≤ (L1670Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1670Wq i).toQ := by fin_cases i <;> norm_num [L1670Wq, QR.toQ]
  exact h

theorem L1670Shape : L1670Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1670Hlo : ∀ i, ((L1670Lo i).toQ : ℝ) ≤ ((L1670Cq i).toQ : ℝ) := by
  intro i
  have h : (L1670Lo i).toQ ≤ (L1670Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1670Hhi : ∀ i, ((L1670Cq i).toQ : ℝ) ≤ ((L1670Hi i).toQ : ℝ) := by
  intro i
  have h : (L1670Cq i).toQ ≤ (L1670Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1670Hwlo : ∀ i, ((L1670Cq i).toQ : ℝ) - ((L1670Lo i).toQ : ℝ) ≤ ((L1670Wq i).toQ : ℝ) := by
  intro i
  have h : (L1670Cq i).toQ - (L1670Lo i).toQ ≤ (L1670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1670Hwhi : ∀ i, ((L1670Hi i).toQ : ℝ) - ((L1670Cq i).toQ : ℝ) ≤ ((L1670Wq i).toQ : ℝ) := by
  intro i
  have h : (L1670Hi i).toQ - (L1670Cq i).toQ ≤ (L1670Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1670Ctx : NLCtx L1670Cert :=
  mkCtx L1670Cert L1670Hlo L1670Hhi L1670Hwlo L1670Hwhi

/-- **The packed terminal accepts `L1670`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1670Term : pCheckTerm L1670W L1670Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1670TermPos : ∀ x ∈ L1670Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1670Ctx) L1670W_le L1670W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1670Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1670Shape pshapes_len)
    L1670Shape hpos hfoldPS L1670Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1670Bank {x : Fin 6 → ℝ} (hx : x ∈ L1670Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1670TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1671 -/

def L1671Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1671Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1671Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1671Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1671Cert : NLICert6 := mkRad2Cert L1671Lo L1671Hi L1671Cq L1671Wq

def L1671W : Fin 6 → PInt := rad2W L1671Cert

theorem L1671W_le : ∀ i, (L1671Cert.wq i).toQ ≤ (L1671W i).toQ := rad2W_le _

theorem L1671W_nonneg : ∀ i, 0 ≤ (L1671Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1671Wq i).toQ := by fin_cases i <;> norm_num [L1671Wq, QR.toQ]
  exact h

theorem L1671Shape : L1671Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1671Hlo : ∀ i, ((L1671Lo i).toQ : ℝ) ≤ ((L1671Cq i).toQ : ℝ) := by
  intro i
  have h : (L1671Lo i).toQ ≤ (L1671Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1671Hhi : ∀ i, ((L1671Cq i).toQ : ℝ) ≤ ((L1671Hi i).toQ : ℝ) := by
  intro i
  have h : (L1671Cq i).toQ ≤ (L1671Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1671Hwlo : ∀ i, ((L1671Cq i).toQ : ℝ) - ((L1671Lo i).toQ : ℝ) ≤ ((L1671Wq i).toQ : ℝ) := by
  intro i
  have h : (L1671Cq i).toQ - (L1671Lo i).toQ ≤ (L1671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1671Hwhi : ∀ i, ((L1671Hi i).toQ : ℝ) - ((L1671Cq i).toQ : ℝ) ≤ ((L1671Wq i).toQ : ℝ) := by
  intro i
  have h : (L1671Hi i).toQ - (L1671Cq i).toQ ≤ (L1671Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1671Ctx : NLCtx L1671Cert :=
  mkCtx L1671Cert L1671Hlo L1671Hhi L1671Hwlo L1671Hwhi

/-- **The packed terminal accepts `L1671`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1671Term : pCheckTerm L1671W L1671Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1671TermPos : ∀ x ∈ L1671Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1671Ctx) L1671W_le L1671W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1671Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1671Shape pshapes_len)
    L1671Shape hpos hfoldPS L1671Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1671Bank {x : Fin 6 → ℝ} (hx : x ∈ L1671Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1671TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1672 -/

def L1672Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1672Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1672Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1672Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1672Cert : NLICert6 := mkRad2Cert L1672Lo L1672Hi L1672Cq L1672Wq

def L1672W : Fin 6 → PInt := rad2W L1672Cert

theorem L1672W_le : ∀ i, (L1672Cert.wq i).toQ ≤ (L1672W i).toQ := rad2W_le _

theorem L1672W_nonneg : ∀ i, 0 ≤ (L1672Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1672Wq i).toQ := by fin_cases i <;> norm_num [L1672Wq, QR.toQ]
  exact h

theorem L1672Shape : L1672Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1672Hlo : ∀ i, ((L1672Lo i).toQ : ℝ) ≤ ((L1672Cq i).toQ : ℝ) := by
  intro i
  have h : (L1672Lo i).toQ ≤ (L1672Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1672Hhi : ∀ i, ((L1672Cq i).toQ : ℝ) ≤ ((L1672Hi i).toQ : ℝ) := by
  intro i
  have h : (L1672Cq i).toQ ≤ (L1672Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1672Hwlo : ∀ i, ((L1672Cq i).toQ : ℝ) - ((L1672Lo i).toQ : ℝ) ≤ ((L1672Wq i).toQ : ℝ) := by
  intro i
  have h : (L1672Cq i).toQ - (L1672Lo i).toQ ≤ (L1672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1672Hwhi : ∀ i, ((L1672Hi i).toQ : ℝ) - ((L1672Cq i).toQ : ℝ) ≤ ((L1672Wq i).toQ : ℝ) := by
  intro i
  have h : (L1672Hi i).toQ - (L1672Cq i).toQ ≤ (L1672Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1672Ctx : NLCtx L1672Cert :=
  mkCtx L1672Cert L1672Hlo L1672Hhi L1672Hwlo L1672Hwhi

/-- **The packed terminal accepts `L1672`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1672Term : pCheckTerm L1672W L1672Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1672TermPos : ∀ x ∈ L1672Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1672Ctx) L1672W_le L1672W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1672Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1672Shape pshapes_len)
    L1672Shape hpos hfoldPS L1672Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1672Bank {x : Fin 6 → ℝ} (hx : x ∈ L1672Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1672TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1673 -/

def L1673Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1673Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1673Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1673Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1673Cert : NLICert6 := mkRad2Cert L1673Lo L1673Hi L1673Cq L1673Wq

def L1673W : Fin 6 → PInt := rad2W L1673Cert

theorem L1673W_le : ∀ i, (L1673Cert.wq i).toQ ≤ (L1673W i).toQ := rad2W_le _

theorem L1673W_nonneg : ∀ i, 0 ≤ (L1673Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1673Wq i).toQ := by fin_cases i <;> norm_num [L1673Wq, QR.toQ]
  exact h

theorem L1673Shape : L1673Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1673Hlo : ∀ i, ((L1673Lo i).toQ : ℝ) ≤ ((L1673Cq i).toQ : ℝ) := by
  intro i
  have h : (L1673Lo i).toQ ≤ (L1673Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1673Hhi : ∀ i, ((L1673Cq i).toQ : ℝ) ≤ ((L1673Hi i).toQ : ℝ) := by
  intro i
  have h : (L1673Cq i).toQ ≤ (L1673Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1673Hwlo : ∀ i, ((L1673Cq i).toQ : ℝ) - ((L1673Lo i).toQ : ℝ) ≤ ((L1673Wq i).toQ : ℝ) := by
  intro i
  have h : (L1673Cq i).toQ - (L1673Lo i).toQ ≤ (L1673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1673Hwhi : ∀ i, ((L1673Hi i).toQ : ℝ) - ((L1673Cq i).toQ : ℝ) ≤ ((L1673Wq i).toQ : ℝ) := by
  intro i
  have h : (L1673Hi i).toQ - (L1673Cq i).toQ ≤ (L1673Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1673Ctx : NLCtx L1673Cert :=
  mkCtx L1673Cert L1673Hlo L1673Hhi L1673Hwlo L1673Hwhi

/-- **The packed terminal accepts `L1673`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1673Term : pCheckTerm L1673W L1673Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1673TermPos : ∀ x ∈ L1673Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1673Ctx) L1673W_le L1673W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1673Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1673Shape pshapes_len)
    L1673Shape hpos hfoldPS L1673Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1673Bank {x : Fin 6 → ℝ} (hx : x ∈ L1673Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1673TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1674 -/

def L1674Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L1674Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1674Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1674Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1674Cert : NLICert6 := mkRad2Cert L1674Lo L1674Hi L1674Cq L1674Wq

def L1674W : Fin 6 → PInt := rad2W L1674Cert

theorem L1674W_le : ∀ i, (L1674Cert.wq i).toQ ≤ (L1674W i).toQ := rad2W_le _

theorem L1674W_nonneg : ∀ i, 0 ≤ (L1674Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1674Wq i).toQ := by fin_cases i <;> norm_num [L1674Wq, QR.toQ]
  exact h

theorem L1674Shape : L1674Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1674Hlo : ∀ i, ((L1674Lo i).toQ : ℝ) ≤ ((L1674Cq i).toQ : ℝ) := by
  intro i
  have h : (L1674Lo i).toQ ≤ (L1674Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1674Hhi : ∀ i, ((L1674Cq i).toQ : ℝ) ≤ ((L1674Hi i).toQ : ℝ) := by
  intro i
  have h : (L1674Cq i).toQ ≤ (L1674Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1674Hwlo : ∀ i, ((L1674Cq i).toQ : ℝ) - ((L1674Lo i).toQ : ℝ) ≤ ((L1674Wq i).toQ : ℝ) := by
  intro i
  have h : (L1674Cq i).toQ - (L1674Lo i).toQ ≤ (L1674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1674Hwhi : ∀ i, ((L1674Hi i).toQ : ℝ) - ((L1674Cq i).toQ : ℝ) ≤ ((L1674Wq i).toQ : ℝ) := by
  intro i
  have h : (L1674Hi i).toQ - (L1674Cq i).toQ ≤ (L1674Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1674Ctx : NLCtx L1674Cert :=
  mkCtx L1674Cert L1674Hlo L1674Hhi L1674Hwlo L1674Hwhi

/-- **The packed terminal accepts `L1674`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1674Term : pCheckTerm L1674W L1674Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1674TermPos : ∀ x ∈ L1674Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1674Ctx) L1674W_le L1674W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1674Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1674Shape pshapes_len)
    L1674Shape hpos hfoldPS L1674Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1674Bank {x : Fin 6 → ℝ} (hx : x ∈ L1674Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1674TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1675 -/

def L1675Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1675Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1675Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1675Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1675Cert : NLICert6 := mkRad2Cert L1675Lo L1675Hi L1675Cq L1675Wq

def L1675W : Fin 6 → PInt := rad2W L1675Cert

theorem L1675W_le : ∀ i, (L1675Cert.wq i).toQ ≤ (L1675W i).toQ := rad2W_le _

theorem L1675W_nonneg : ∀ i, 0 ≤ (L1675Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1675Wq i).toQ := by fin_cases i <;> norm_num [L1675Wq, QR.toQ]
  exact h

theorem L1675Shape : L1675Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1675Hlo : ∀ i, ((L1675Lo i).toQ : ℝ) ≤ ((L1675Cq i).toQ : ℝ) := by
  intro i
  have h : (L1675Lo i).toQ ≤ (L1675Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1675Hhi : ∀ i, ((L1675Cq i).toQ : ℝ) ≤ ((L1675Hi i).toQ : ℝ) := by
  intro i
  have h : (L1675Cq i).toQ ≤ (L1675Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1675Hwlo : ∀ i, ((L1675Cq i).toQ : ℝ) - ((L1675Lo i).toQ : ℝ) ≤ ((L1675Wq i).toQ : ℝ) := by
  intro i
  have h : (L1675Cq i).toQ - (L1675Lo i).toQ ≤ (L1675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1675Hwhi : ∀ i, ((L1675Hi i).toQ : ℝ) - ((L1675Cq i).toQ : ℝ) ≤ ((L1675Wq i).toQ : ℝ) := by
  intro i
  have h : (L1675Hi i).toQ - (L1675Cq i).toQ ≤ (L1675Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1675Ctx : NLCtx L1675Cert :=
  mkCtx L1675Cert L1675Hlo L1675Hhi L1675Hwlo L1675Hwhi

/-- **The packed terminal accepts `L1675`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1675Term : pCheckTerm L1675W L1675Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1675TermPos : ∀ x ∈ L1675Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1675Ctx) L1675W_le L1675W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1675Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1675Shape pshapes_len)
    L1675Shape hpos hfoldPS L1675Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1675Bank {x : Fin 6 → ℝ} (hx : x ∈ L1675Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1675TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1676 -/

def L1676Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1676Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1676Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1676Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1676Cert : NLICert6 := mkRad2Cert L1676Lo L1676Hi L1676Cq L1676Wq

def L1676W : Fin 6 → PInt := rad2W L1676Cert

theorem L1676W_le : ∀ i, (L1676Cert.wq i).toQ ≤ (L1676W i).toQ := rad2W_le _

theorem L1676W_nonneg : ∀ i, 0 ≤ (L1676Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1676Wq i).toQ := by fin_cases i <;> norm_num [L1676Wq, QR.toQ]
  exact h

theorem L1676Shape : L1676Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1676Hlo : ∀ i, ((L1676Lo i).toQ : ℝ) ≤ ((L1676Cq i).toQ : ℝ) := by
  intro i
  have h : (L1676Lo i).toQ ≤ (L1676Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1676Hhi : ∀ i, ((L1676Cq i).toQ : ℝ) ≤ ((L1676Hi i).toQ : ℝ) := by
  intro i
  have h : (L1676Cq i).toQ ≤ (L1676Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1676Hwlo : ∀ i, ((L1676Cq i).toQ : ℝ) - ((L1676Lo i).toQ : ℝ) ≤ ((L1676Wq i).toQ : ℝ) := by
  intro i
  have h : (L1676Cq i).toQ - (L1676Lo i).toQ ≤ (L1676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1676Hwhi : ∀ i, ((L1676Hi i).toQ : ℝ) - ((L1676Cq i).toQ : ℝ) ≤ ((L1676Wq i).toQ : ℝ) := by
  intro i
  have h : (L1676Hi i).toQ - (L1676Cq i).toQ ≤ (L1676Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1676Ctx : NLCtx L1676Cert :=
  mkCtx L1676Cert L1676Hlo L1676Hhi L1676Hwlo L1676Hwhi

/-- **The packed terminal accepts `L1676`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1676Term : pCheckTerm L1676W L1676Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1676TermPos : ∀ x ∈ L1676Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1676Ctx) L1676W_le L1676W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1676Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1676Shape pshapes_len)
    L1676Shape hpos hfoldPS L1676Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1676Bank {x : Fin 6 → ℝ} (hx : x ∈ L1676Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1676TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1677 -/

def L1677Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1677Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1677Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1677Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1677Cert : NLICert6 := mkRad2Cert L1677Lo L1677Hi L1677Cq L1677Wq

def L1677W : Fin 6 → PInt := rad2W L1677Cert

theorem L1677W_le : ∀ i, (L1677Cert.wq i).toQ ≤ (L1677W i).toQ := rad2W_le _

theorem L1677W_nonneg : ∀ i, 0 ≤ (L1677Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1677Wq i).toQ := by fin_cases i <;> norm_num [L1677Wq, QR.toQ]
  exact h

theorem L1677Shape : L1677Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1677Hlo : ∀ i, ((L1677Lo i).toQ : ℝ) ≤ ((L1677Cq i).toQ : ℝ) := by
  intro i
  have h : (L1677Lo i).toQ ≤ (L1677Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1677Hhi : ∀ i, ((L1677Cq i).toQ : ℝ) ≤ ((L1677Hi i).toQ : ℝ) := by
  intro i
  have h : (L1677Cq i).toQ ≤ (L1677Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1677Hwlo : ∀ i, ((L1677Cq i).toQ : ℝ) - ((L1677Lo i).toQ : ℝ) ≤ ((L1677Wq i).toQ : ℝ) := by
  intro i
  have h : (L1677Cq i).toQ - (L1677Lo i).toQ ≤ (L1677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1677Hwhi : ∀ i, ((L1677Hi i).toQ : ℝ) - ((L1677Cq i).toQ : ℝ) ≤ ((L1677Wq i).toQ : ℝ) := by
  intro i
  have h : (L1677Hi i).toQ - (L1677Cq i).toQ ≤ (L1677Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1677Ctx : NLCtx L1677Cert :=
  mkCtx L1677Cert L1677Hlo L1677Hhi L1677Hwlo L1677Hwhi

/-- **The packed terminal accepts `L1677`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1677Term : pCheckTerm L1677W L1677Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1677TermPos : ∀ x ∈ L1677Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1677Ctx) L1677W_le L1677W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1677Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1677Shape pshapes_len)
    L1677Shape hpos hfoldPS L1677Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1677Bank {x : Fin 6 → ℝ} (hx : x ∈ L1677Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1677TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1678 -/

def L1678Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1678Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1678Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1678Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1678Cert : NLICert6 := mkRad2Cert L1678Lo L1678Hi L1678Cq L1678Wq

def L1678W : Fin 6 → PInt := rad2W L1678Cert

theorem L1678W_le : ∀ i, (L1678Cert.wq i).toQ ≤ (L1678W i).toQ := rad2W_le _

theorem L1678W_nonneg : ∀ i, 0 ≤ (L1678Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1678Wq i).toQ := by fin_cases i <;> norm_num [L1678Wq, QR.toQ]
  exact h

theorem L1678Shape : L1678Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1678Hlo : ∀ i, ((L1678Lo i).toQ : ℝ) ≤ ((L1678Cq i).toQ : ℝ) := by
  intro i
  have h : (L1678Lo i).toQ ≤ (L1678Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1678Hhi : ∀ i, ((L1678Cq i).toQ : ℝ) ≤ ((L1678Hi i).toQ : ℝ) := by
  intro i
  have h : (L1678Cq i).toQ ≤ (L1678Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1678Hwlo : ∀ i, ((L1678Cq i).toQ : ℝ) - ((L1678Lo i).toQ : ℝ) ≤ ((L1678Wq i).toQ : ℝ) := by
  intro i
  have h : (L1678Cq i).toQ - (L1678Lo i).toQ ≤ (L1678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1678Hwhi : ∀ i, ((L1678Hi i).toQ : ℝ) - ((L1678Cq i).toQ : ℝ) ≤ ((L1678Wq i).toQ : ℝ) := by
  intro i
  have h : (L1678Hi i).toQ - (L1678Cq i).toQ ≤ (L1678Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1678Ctx : NLCtx L1678Cert :=
  mkCtx L1678Cert L1678Hlo L1678Hhi L1678Hwlo L1678Hwhi

/-- **The packed terminal accepts `L1678`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1678Term : pCheckTerm L1678W L1678Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1678TermPos : ∀ x ∈ L1678Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1678Ctx) L1678W_le L1678W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1678Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1678Shape pshapes_len)
    L1678Shape hpos hfoldPS L1678Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1678Bank {x : Fin 6 → ℝ} (hx : x ∈ L1678Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1678TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1679 -/

def L1679Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1679Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1679Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1679Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1679Cert : NLICert6 := mkRad2Cert L1679Lo L1679Hi L1679Cq L1679Wq

def L1679W : Fin 6 → PInt := rad2W L1679Cert

theorem L1679W_le : ∀ i, (L1679Cert.wq i).toQ ≤ (L1679W i).toQ := rad2W_le _

theorem L1679W_nonneg : ∀ i, 0 ≤ (L1679Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1679Wq i).toQ := by fin_cases i <;> norm_num [L1679Wq, QR.toQ]
  exact h

theorem L1679Shape : L1679Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1679Hlo : ∀ i, ((L1679Lo i).toQ : ℝ) ≤ ((L1679Cq i).toQ : ℝ) := by
  intro i
  have h : (L1679Lo i).toQ ≤ (L1679Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1679Hhi : ∀ i, ((L1679Cq i).toQ : ℝ) ≤ ((L1679Hi i).toQ : ℝ) := by
  intro i
  have h : (L1679Cq i).toQ ≤ (L1679Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1679Hwlo : ∀ i, ((L1679Cq i).toQ : ℝ) - ((L1679Lo i).toQ : ℝ) ≤ ((L1679Wq i).toQ : ℝ) := by
  intro i
  have h : (L1679Cq i).toQ - (L1679Lo i).toQ ≤ (L1679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1679Hwhi : ∀ i, ((L1679Hi i).toQ : ℝ) - ((L1679Cq i).toQ : ℝ) ≤ ((L1679Wq i).toQ : ℝ) := by
  intro i
  have h : (L1679Hi i).toQ - (L1679Cq i).toQ ≤ (L1679Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1679Ctx : NLCtx L1679Cert :=
  mkCtx L1679Cert L1679Hlo L1679Hhi L1679Hwlo L1679Hwhi

/-- **The packed terminal accepts `L1679`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1679Term : pCheckTerm L1679W L1679Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1679TermPos : ∀ x ∈ L1679Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1679Ctx) L1679W_le L1679W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1679Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1679Shape pshapes_len)
    L1679Shape hpos hfoldPS L1679Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1679Bank {x : Fin 6 → ℝ} (hx : x ∈ L1679Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1679TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
