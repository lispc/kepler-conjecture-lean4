/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_065 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1040 -/

def L1040Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1040Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1040Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1040Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1040Cert : NLICert6 := mkRad2Cert L1040Lo L1040Hi L1040Cq L1040Wq

def L1040W : Fin 6 → PInt := rad2W L1040Cert

theorem L1040W_le : ∀ i, (L1040Cert.wq i).toQ ≤ (L1040W i).toQ := rad2W_le _

theorem L1040W_nonneg : ∀ i, 0 ≤ (L1040Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1040Wq i).toQ := by fin_cases i <;> norm_num [L1040Wq, QR.toQ]
  exact h

theorem L1040Shape : L1040Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1040Hlo : ∀ i, ((L1040Lo i).toQ : ℝ) ≤ ((L1040Cq i).toQ : ℝ) := by
  intro i
  have h : (L1040Lo i).toQ ≤ (L1040Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1040Hhi : ∀ i, ((L1040Cq i).toQ : ℝ) ≤ ((L1040Hi i).toQ : ℝ) := by
  intro i
  have h : (L1040Cq i).toQ ≤ (L1040Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1040Hwlo : ∀ i, ((L1040Cq i).toQ : ℝ) - ((L1040Lo i).toQ : ℝ) ≤ ((L1040Wq i).toQ : ℝ) := by
  intro i
  have h : (L1040Cq i).toQ - (L1040Lo i).toQ ≤ (L1040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1040Hwhi : ∀ i, ((L1040Hi i).toQ : ℝ) - ((L1040Cq i).toQ : ℝ) ≤ ((L1040Wq i).toQ : ℝ) := by
  intro i
  have h : (L1040Hi i).toQ - (L1040Cq i).toQ ≤ (L1040Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1040Ctx : NLCtx L1040Cert :=
  mkCtx L1040Cert L1040Hlo L1040Hhi L1040Hwlo L1040Hwhi

/-- **The packed terminal accepts `L1040`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1040Term : pCheckTerm L1040W L1040Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1040TermPos : ∀ x ∈ L1040Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1040Ctx) L1040W_le L1040W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1040Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1040Shape pshapes_len)
    L1040Shape hpos hfoldPS L1040Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1040Bank {x : Fin 6 → ℝ} (hx : x ∈ L1040Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1040TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1041 -/

def L1041Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1041Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1041Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1041Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1041Cert : NLICert6 := mkRad2Cert L1041Lo L1041Hi L1041Cq L1041Wq

def L1041W : Fin 6 → PInt := rad2W L1041Cert

theorem L1041W_le : ∀ i, (L1041Cert.wq i).toQ ≤ (L1041W i).toQ := rad2W_le _

theorem L1041W_nonneg : ∀ i, 0 ≤ (L1041Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1041Wq i).toQ := by fin_cases i <;> norm_num [L1041Wq, QR.toQ]
  exact h

theorem L1041Shape : L1041Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1041Hlo : ∀ i, ((L1041Lo i).toQ : ℝ) ≤ ((L1041Cq i).toQ : ℝ) := by
  intro i
  have h : (L1041Lo i).toQ ≤ (L1041Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1041Hhi : ∀ i, ((L1041Cq i).toQ : ℝ) ≤ ((L1041Hi i).toQ : ℝ) := by
  intro i
  have h : (L1041Cq i).toQ ≤ (L1041Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1041Hwlo : ∀ i, ((L1041Cq i).toQ : ℝ) - ((L1041Lo i).toQ : ℝ) ≤ ((L1041Wq i).toQ : ℝ) := by
  intro i
  have h : (L1041Cq i).toQ - (L1041Lo i).toQ ≤ (L1041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1041Hwhi : ∀ i, ((L1041Hi i).toQ : ℝ) - ((L1041Cq i).toQ : ℝ) ≤ ((L1041Wq i).toQ : ℝ) := by
  intro i
  have h : (L1041Hi i).toQ - (L1041Cq i).toQ ≤ (L1041Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1041Ctx : NLCtx L1041Cert :=
  mkCtx L1041Cert L1041Hlo L1041Hhi L1041Hwlo L1041Hwhi

/-- **The packed terminal accepts `L1041`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1041Term : pCheckTerm L1041W L1041Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1041TermPos : ∀ x ∈ L1041Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1041Ctx) L1041W_le L1041W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1041Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1041Shape pshapes_len)
    L1041Shape hpos hfoldPS L1041Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1041Bank {x : Fin 6 → ℝ} (hx : x ∈ L1041Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1041TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1042 -/

def L1042Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1042Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1042Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1042Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1042Cert : NLICert6 := mkRad2Cert L1042Lo L1042Hi L1042Cq L1042Wq

def L1042W : Fin 6 → PInt := rad2W L1042Cert

theorem L1042W_le : ∀ i, (L1042Cert.wq i).toQ ≤ (L1042W i).toQ := rad2W_le _

theorem L1042W_nonneg : ∀ i, 0 ≤ (L1042Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1042Wq i).toQ := by fin_cases i <;> norm_num [L1042Wq, QR.toQ]
  exact h

theorem L1042Shape : L1042Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1042Hlo : ∀ i, ((L1042Lo i).toQ : ℝ) ≤ ((L1042Cq i).toQ : ℝ) := by
  intro i
  have h : (L1042Lo i).toQ ≤ (L1042Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1042Hhi : ∀ i, ((L1042Cq i).toQ : ℝ) ≤ ((L1042Hi i).toQ : ℝ) := by
  intro i
  have h : (L1042Cq i).toQ ≤ (L1042Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1042Hwlo : ∀ i, ((L1042Cq i).toQ : ℝ) - ((L1042Lo i).toQ : ℝ) ≤ ((L1042Wq i).toQ : ℝ) := by
  intro i
  have h : (L1042Cq i).toQ - (L1042Lo i).toQ ≤ (L1042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1042Hwhi : ∀ i, ((L1042Hi i).toQ : ℝ) - ((L1042Cq i).toQ : ℝ) ≤ ((L1042Wq i).toQ : ℝ) := by
  intro i
  have h : (L1042Hi i).toQ - (L1042Cq i).toQ ≤ (L1042Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1042Ctx : NLCtx L1042Cert :=
  mkCtx L1042Cert L1042Hlo L1042Hhi L1042Hwlo L1042Hwhi

/-- **The packed terminal accepts `L1042`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1042Term : pCheckTerm L1042W L1042Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1042TermPos : ∀ x ∈ L1042Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1042Ctx) L1042W_le L1042W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1042Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1042Shape pshapes_len)
    L1042Shape hpos hfoldPS L1042Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1042Bank {x : Fin 6 → ℝ} (hx : x ∈ L1042Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1042TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1043 -/

def L1043Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1043Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1043Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1043Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1043Cert : NLICert6 := mkRad2Cert L1043Lo L1043Hi L1043Cq L1043Wq

def L1043W : Fin 6 → PInt := rad2W L1043Cert

theorem L1043W_le : ∀ i, (L1043Cert.wq i).toQ ≤ (L1043W i).toQ := rad2W_le _

theorem L1043W_nonneg : ∀ i, 0 ≤ (L1043Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1043Wq i).toQ := by fin_cases i <;> norm_num [L1043Wq, QR.toQ]
  exact h

theorem L1043Shape : L1043Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1043Hlo : ∀ i, ((L1043Lo i).toQ : ℝ) ≤ ((L1043Cq i).toQ : ℝ) := by
  intro i
  have h : (L1043Lo i).toQ ≤ (L1043Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1043Hhi : ∀ i, ((L1043Cq i).toQ : ℝ) ≤ ((L1043Hi i).toQ : ℝ) := by
  intro i
  have h : (L1043Cq i).toQ ≤ (L1043Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1043Hwlo : ∀ i, ((L1043Cq i).toQ : ℝ) - ((L1043Lo i).toQ : ℝ) ≤ ((L1043Wq i).toQ : ℝ) := by
  intro i
  have h : (L1043Cq i).toQ - (L1043Lo i).toQ ≤ (L1043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1043Hwhi : ∀ i, ((L1043Hi i).toQ : ℝ) - ((L1043Cq i).toQ : ℝ) ≤ ((L1043Wq i).toQ : ℝ) := by
  intro i
  have h : (L1043Hi i).toQ - (L1043Cq i).toQ ≤ (L1043Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1043Ctx : NLCtx L1043Cert :=
  mkCtx L1043Cert L1043Hlo L1043Hhi L1043Hwlo L1043Hwhi

/-- **The packed terminal accepts `L1043`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1043Term : pCheckTerm L1043W L1043Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1043TermPos : ∀ x ∈ L1043Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1043Ctx) L1043W_le L1043W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1043Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1043Shape pshapes_len)
    L1043Shape hpos hfoldPS L1043Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1043Bank {x : Fin 6 → ℝ} (hx : x ∈ L1043Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1043TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1044 -/

def L1044Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1044Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1044Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1044Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1044Cert : NLICert6 := mkRad2Cert L1044Lo L1044Hi L1044Cq L1044Wq

def L1044W : Fin 6 → PInt := rad2W L1044Cert

theorem L1044W_le : ∀ i, (L1044Cert.wq i).toQ ≤ (L1044W i).toQ := rad2W_le _

theorem L1044W_nonneg : ∀ i, 0 ≤ (L1044Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1044Wq i).toQ := by fin_cases i <;> norm_num [L1044Wq, QR.toQ]
  exact h

theorem L1044Shape : L1044Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1044Hlo : ∀ i, ((L1044Lo i).toQ : ℝ) ≤ ((L1044Cq i).toQ : ℝ) := by
  intro i
  have h : (L1044Lo i).toQ ≤ (L1044Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1044Hhi : ∀ i, ((L1044Cq i).toQ : ℝ) ≤ ((L1044Hi i).toQ : ℝ) := by
  intro i
  have h : (L1044Cq i).toQ ≤ (L1044Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1044Hwlo : ∀ i, ((L1044Cq i).toQ : ℝ) - ((L1044Lo i).toQ : ℝ) ≤ ((L1044Wq i).toQ : ℝ) := by
  intro i
  have h : (L1044Cq i).toQ - (L1044Lo i).toQ ≤ (L1044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1044Hwhi : ∀ i, ((L1044Hi i).toQ : ℝ) - ((L1044Cq i).toQ : ℝ) ≤ ((L1044Wq i).toQ : ℝ) := by
  intro i
  have h : (L1044Hi i).toQ - (L1044Cq i).toQ ≤ (L1044Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1044Ctx : NLCtx L1044Cert :=
  mkCtx L1044Cert L1044Hlo L1044Hhi L1044Hwlo L1044Hwhi

/-- **The packed terminal accepts `L1044`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1044Term : pCheckTerm L1044W L1044Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1044TermPos : ∀ x ∈ L1044Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1044Ctx) L1044W_le L1044W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1044Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1044Shape pshapes_len)
    L1044Shape hpos hfoldPS L1044Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1044Bank {x : Fin 6 → ℝ} (hx : x ∈ L1044Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1044TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1045 -/

def L1045Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1045Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1045Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1045Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1045Cert : NLICert6 := mkRad2Cert L1045Lo L1045Hi L1045Cq L1045Wq

def L1045W : Fin 6 → PInt := rad2W L1045Cert

theorem L1045W_le : ∀ i, (L1045Cert.wq i).toQ ≤ (L1045W i).toQ := rad2W_le _

theorem L1045W_nonneg : ∀ i, 0 ≤ (L1045Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1045Wq i).toQ := by fin_cases i <;> norm_num [L1045Wq, QR.toQ]
  exact h

theorem L1045Shape : L1045Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1045Hlo : ∀ i, ((L1045Lo i).toQ : ℝ) ≤ ((L1045Cq i).toQ : ℝ) := by
  intro i
  have h : (L1045Lo i).toQ ≤ (L1045Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1045Hhi : ∀ i, ((L1045Cq i).toQ : ℝ) ≤ ((L1045Hi i).toQ : ℝ) := by
  intro i
  have h : (L1045Cq i).toQ ≤ (L1045Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1045Hwlo : ∀ i, ((L1045Cq i).toQ : ℝ) - ((L1045Lo i).toQ : ℝ) ≤ ((L1045Wq i).toQ : ℝ) := by
  intro i
  have h : (L1045Cq i).toQ - (L1045Lo i).toQ ≤ (L1045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1045Hwhi : ∀ i, ((L1045Hi i).toQ : ℝ) - ((L1045Cq i).toQ : ℝ) ≤ ((L1045Wq i).toQ : ℝ) := by
  intro i
  have h : (L1045Hi i).toQ - (L1045Cq i).toQ ≤ (L1045Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1045Ctx : NLCtx L1045Cert :=
  mkCtx L1045Cert L1045Hlo L1045Hhi L1045Hwlo L1045Hwhi

/-- **The packed terminal accepts `L1045`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1045Term : pCheckTerm L1045W L1045Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1045TermPos : ∀ x ∈ L1045Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1045Ctx) L1045W_le L1045W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1045Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1045Shape pshapes_len)
    L1045Shape hpos hfoldPS L1045Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1045Bank {x : Fin 6 → ℝ} (hx : x ∈ L1045Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1045TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1046 -/

def L1046Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1046Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1046Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1046Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1046Cert : NLICert6 := mkRad2Cert L1046Lo L1046Hi L1046Cq L1046Wq

def L1046W : Fin 6 → PInt := rad2W L1046Cert

theorem L1046W_le : ∀ i, (L1046Cert.wq i).toQ ≤ (L1046W i).toQ := rad2W_le _

theorem L1046W_nonneg : ∀ i, 0 ≤ (L1046Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1046Wq i).toQ := by fin_cases i <;> norm_num [L1046Wq, QR.toQ]
  exact h

theorem L1046Shape : L1046Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1046Hlo : ∀ i, ((L1046Lo i).toQ : ℝ) ≤ ((L1046Cq i).toQ : ℝ) := by
  intro i
  have h : (L1046Lo i).toQ ≤ (L1046Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1046Hhi : ∀ i, ((L1046Cq i).toQ : ℝ) ≤ ((L1046Hi i).toQ : ℝ) := by
  intro i
  have h : (L1046Cq i).toQ ≤ (L1046Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1046Hwlo : ∀ i, ((L1046Cq i).toQ : ℝ) - ((L1046Lo i).toQ : ℝ) ≤ ((L1046Wq i).toQ : ℝ) := by
  intro i
  have h : (L1046Cq i).toQ - (L1046Lo i).toQ ≤ (L1046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1046Hwhi : ∀ i, ((L1046Hi i).toQ : ℝ) - ((L1046Cq i).toQ : ℝ) ≤ ((L1046Wq i).toQ : ℝ) := by
  intro i
  have h : (L1046Hi i).toQ - (L1046Cq i).toQ ≤ (L1046Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1046Ctx : NLCtx L1046Cert :=
  mkCtx L1046Cert L1046Hlo L1046Hhi L1046Hwlo L1046Hwhi

/-- **The packed terminal accepts `L1046`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1046Term : pCheckTerm L1046W L1046Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1046TermPos : ∀ x ∈ L1046Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1046Ctx) L1046W_le L1046W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1046Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1046Shape pshapes_len)
    L1046Shape hpos hfoldPS L1046Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1046Bank {x : Fin 6 → ℝ} (hx : x ∈ L1046Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1046TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1047 -/

def L1047Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1047Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1047Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1047Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1047Cert : NLICert6 := mkRad2Cert L1047Lo L1047Hi L1047Cq L1047Wq

def L1047W : Fin 6 → PInt := rad2W L1047Cert

theorem L1047W_le : ∀ i, (L1047Cert.wq i).toQ ≤ (L1047W i).toQ := rad2W_le _

theorem L1047W_nonneg : ∀ i, 0 ≤ (L1047Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1047Wq i).toQ := by fin_cases i <;> norm_num [L1047Wq, QR.toQ]
  exact h

theorem L1047Shape : L1047Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1047Hlo : ∀ i, ((L1047Lo i).toQ : ℝ) ≤ ((L1047Cq i).toQ : ℝ) := by
  intro i
  have h : (L1047Lo i).toQ ≤ (L1047Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1047Hhi : ∀ i, ((L1047Cq i).toQ : ℝ) ≤ ((L1047Hi i).toQ : ℝ) := by
  intro i
  have h : (L1047Cq i).toQ ≤ (L1047Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1047Hwlo : ∀ i, ((L1047Cq i).toQ : ℝ) - ((L1047Lo i).toQ : ℝ) ≤ ((L1047Wq i).toQ : ℝ) := by
  intro i
  have h : (L1047Cq i).toQ - (L1047Lo i).toQ ≤ (L1047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1047Hwhi : ∀ i, ((L1047Hi i).toQ : ℝ) - ((L1047Cq i).toQ : ℝ) ≤ ((L1047Wq i).toQ : ℝ) := by
  intro i
  have h : (L1047Hi i).toQ - (L1047Cq i).toQ ≤ (L1047Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1047Ctx : NLCtx L1047Cert :=
  mkCtx L1047Cert L1047Hlo L1047Hhi L1047Hwlo L1047Hwhi

/-- **The packed terminal accepts `L1047`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1047Term : pCheckTerm L1047W L1047Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1047TermPos : ∀ x ∈ L1047Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1047Ctx) L1047W_le L1047W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1047Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1047Shape pshapes_len)
    L1047Shape hpos hfoldPS L1047Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1047Bank {x : Fin 6 → ℝ} (hx : x ∈ L1047Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1047TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1048 -/

def L1048Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1048Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1048Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1048Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1048Cert : NLICert6 := mkRad2Cert L1048Lo L1048Hi L1048Cq L1048Wq

def L1048W : Fin 6 → PInt := rad2W L1048Cert

theorem L1048W_le : ∀ i, (L1048Cert.wq i).toQ ≤ (L1048W i).toQ := rad2W_le _

theorem L1048W_nonneg : ∀ i, 0 ≤ (L1048Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1048Wq i).toQ := by fin_cases i <;> norm_num [L1048Wq, QR.toQ]
  exact h

theorem L1048Shape : L1048Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1048Hlo : ∀ i, ((L1048Lo i).toQ : ℝ) ≤ ((L1048Cq i).toQ : ℝ) := by
  intro i
  have h : (L1048Lo i).toQ ≤ (L1048Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1048Hhi : ∀ i, ((L1048Cq i).toQ : ℝ) ≤ ((L1048Hi i).toQ : ℝ) := by
  intro i
  have h : (L1048Cq i).toQ ≤ (L1048Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1048Hwlo : ∀ i, ((L1048Cq i).toQ : ℝ) - ((L1048Lo i).toQ : ℝ) ≤ ((L1048Wq i).toQ : ℝ) := by
  intro i
  have h : (L1048Cq i).toQ - (L1048Lo i).toQ ≤ (L1048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1048Hwhi : ∀ i, ((L1048Hi i).toQ : ℝ) - ((L1048Cq i).toQ : ℝ) ≤ ((L1048Wq i).toQ : ℝ) := by
  intro i
  have h : (L1048Hi i).toQ - (L1048Cq i).toQ ≤ (L1048Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1048Ctx : NLCtx L1048Cert :=
  mkCtx L1048Cert L1048Hlo L1048Hhi L1048Hwlo L1048Hwhi

/-- **The packed terminal accepts `L1048`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1048Term : pCheckTerm L1048W L1048Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1048TermPos : ∀ x ∈ L1048Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1048Ctx) L1048W_le L1048W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1048Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1048Shape pshapes_len)
    L1048Shape hpos hfoldPS L1048Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1048Bank {x : Fin 6 → ℝ} (hx : x ∈ L1048Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1048TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1049 -/

def L1049Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1049Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1049Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1049Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1049Cert : NLICert6 := mkRad2Cert L1049Lo L1049Hi L1049Cq L1049Wq

def L1049W : Fin 6 → PInt := rad2W L1049Cert

theorem L1049W_le : ∀ i, (L1049Cert.wq i).toQ ≤ (L1049W i).toQ := rad2W_le _

theorem L1049W_nonneg : ∀ i, 0 ≤ (L1049Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1049Wq i).toQ := by fin_cases i <;> norm_num [L1049Wq, QR.toQ]
  exact h

theorem L1049Shape : L1049Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1049Hlo : ∀ i, ((L1049Lo i).toQ : ℝ) ≤ ((L1049Cq i).toQ : ℝ) := by
  intro i
  have h : (L1049Lo i).toQ ≤ (L1049Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1049Hhi : ∀ i, ((L1049Cq i).toQ : ℝ) ≤ ((L1049Hi i).toQ : ℝ) := by
  intro i
  have h : (L1049Cq i).toQ ≤ (L1049Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1049Hwlo : ∀ i, ((L1049Cq i).toQ : ℝ) - ((L1049Lo i).toQ : ℝ) ≤ ((L1049Wq i).toQ : ℝ) := by
  intro i
  have h : (L1049Cq i).toQ - (L1049Lo i).toQ ≤ (L1049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1049Hwhi : ∀ i, ((L1049Hi i).toQ : ℝ) - ((L1049Cq i).toQ : ℝ) ≤ ((L1049Wq i).toQ : ℝ) := by
  intro i
  have h : (L1049Hi i).toQ - (L1049Cq i).toQ ≤ (L1049Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1049Ctx : NLCtx L1049Cert :=
  mkCtx L1049Cert L1049Hlo L1049Hhi L1049Hwlo L1049Hwhi

/-- **The packed terminal accepts `L1049`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1049Term : pCheckTerm L1049W L1049Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1049TermPos : ∀ x ∈ L1049Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1049Ctx) L1049W_le L1049W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1049Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1049Shape pshapes_len)
    L1049Shape hpos hfoldPS L1049Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1049Bank {x : Fin 6 → ℝ} (hx : x ∈ L1049Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1049TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1050 -/

def L1050Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1050Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1050Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1050Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1050Cert : NLICert6 := mkRad2Cert L1050Lo L1050Hi L1050Cq L1050Wq

def L1050W : Fin 6 → PInt := rad2W L1050Cert

theorem L1050W_le : ∀ i, (L1050Cert.wq i).toQ ≤ (L1050W i).toQ := rad2W_le _

theorem L1050W_nonneg : ∀ i, 0 ≤ (L1050Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1050Wq i).toQ := by fin_cases i <;> norm_num [L1050Wq, QR.toQ]
  exact h

theorem L1050Shape : L1050Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1050Hlo : ∀ i, ((L1050Lo i).toQ : ℝ) ≤ ((L1050Cq i).toQ : ℝ) := by
  intro i
  have h : (L1050Lo i).toQ ≤ (L1050Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1050Hhi : ∀ i, ((L1050Cq i).toQ : ℝ) ≤ ((L1050Hi i).toQ : ℝ) := by
  intro i
  have h : (L1050Cq i).toQ ≤ (L1050Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1050Hwlo : ∀ i, ((L1050Cq i).toQ : ℝ) - ((L1050Lo i).toQ : ℝ) ≤ ((L1050Wq i).toQ : ℝ) := by
  intro i
  have h : (L1050Cq i).toQ - (L1050Lo i).toQ ≤ (L1050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1050Hwhi : ∀ i, ((L1050Hi i).toQ : ℝ) - ((L1050Cq i).toQ : ℝ) ≤ ((L1050Wq i).toQ : ℝ) := by
  intro i
  have h : (L1050Hi i).toQ - (L1050Cq i).toQ ≤ (L1050Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1050Ctx : NLCtx L1050Cert :=
  mkCtx L1050Cert L1050Hlo L1050Hhi L1050Hwlo L1050Hwhi

/-- **The packed terminal accepts `L1050`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1050Term : pCheckTerm L1050W L1050Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1050TermPos : ∀ x ∈ L1050Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1050Ctx) L1050W_le L1050W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1050Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1050Shape pshapes_len)
    L1050Shape hpos hfoldPS L1050Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1050Bank {x : Fin 6 → ℝ} (hx : x ∈ L1050Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1050TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1051 -/

def L1051Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1051Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1051Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1051Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1051Cert : NLICert6 := mkRad2Cert L1051Lo L1051Hi L1051Cq L1051Wq

def L1051W : Fin 6 → PInt := rad2W L1051Cert

theorem L1051W_le : ∀ i, (L1051Cert.wq i).toQ ≤ (L1051W i).toQ := rad2W_le _

theorem L1051W_nonneg : ∀ i, 0 ≤ (L1051Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1051Wq i).toQ := by fin_cases i <;> norm_num [L1051Wq, QR.toQ]
  exact h

theorem L1051Shape : L1051Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1051Hlo : ∀ i, ((L1051Lo i).toQ : ℝ) ≤ ((L1051Cq i).toQ : ℝ) := by
  intro i
  have h : (L1051Lo i).toQ ≤ (L1051Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1051Hhi : ∀ i, ((L1051Cq i).toQ : ℝ) ≤ ((L1051Hi i).toQ : ℝ) := by
  intro i
  have h : (L1051Cq i).toQ ≤ (L1051Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1051Hwlo : ∀ i, ((L1051Cq i).toQ : ℝ) - ((L1051Lo i).toQ : ℝ) ≤ ((L1051Wq i).toQ : ℝ) := by
  intro i
  have h : (L1051Cq i).toQ - (L1051Lo i).toQ ≤ (L1051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1051Hwhi : ∀ i, ((L1051Hi i).toQ : ℝ) - ((L1051Cq i).toQ : ℝ) ≤ ((L1051Wq i).toQ : ℝ) := by
  intro i
  have h : (L1051Hi i).toQ - (L1051Cq i).toQ ≤ (L1051Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1051Ctx : NLCtx L1051Cert :=
  mkCtx L1051Cert L1051Hlo L1051Hhi L1051Hwlo L1051Hwhi

/-- **The packed terminal accepts `L1051`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1051Term : pCheckTerm L1051W L1051Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1051TermPos : ∀ x ∈ L1051Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1051Ctx) L1051W_le L1051W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1051Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1051Shape pshapes_len)
    L1051Shape hpos hfoldPS L1051Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1051Bank {x : Fin 6 → ℝ} (hx : x ∈ L1051Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1051TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1052 -/

def L1052Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1052Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1052Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(41289 : Int), 15999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1052Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1052Cert : NLICert6 := mkRad2Cert L1052Lo L1052Hi L1052Cq L1052Wq

def L1052W : Fin 6 → PInt := rad2W L1052Cert

theorem L1052W_le : ∀ i, (L1052Cert.wq i).toQ ≤ (L1052W i).toQ := rad2W_le _

theorem L1052W_nonneg : ∀ i, 0 ≤ (L1052Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1052Wq i).toQ := by fin_cases i <;> norm_num [L1052Wq, QR.toQ]
  exact h

theorem L1052Shape : L1052Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1052Hlo : ∀ i, ((L1052Lo i).toQ : ℝ) ≤ ((L1052Cq i).toQ : ℝ) := by
  intro i
  have h : (L1052Lo i).toQ ≤ (L1052Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1052Hhi : ∀ i, ((L1052Cq i).toQ : ℝ) ≤ ((L1052Hi i).toQ : ℝ) := by
  intro i
  have h : (L1052Cq i).toQ ≤ (L1052Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1052Hwlo : ∀ i, ((L1052Cq i).toQ : ℝ) - ((L1052Lo i).toQ : ℝ) ≤ ((L1052Wq i).toQ : ℝ) := by
  intro i
  have h : (L1052Cq i).toQ - (L1052Lo i).toQ ≤ (L1052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1052Hwhi : ∀ i, ((L1052Hi i).toQ : ℝ) - ((L1052Cq i).toQ : ℝ) ≤ ((L1052Wq i).toQ : ℝ) := by
  intro i
  have h : (L1052Hi i).toQ - (L1052Cq i).toQ ≤ (L1052Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1052Ctx : NLCtx L1052Cert :=
  mkCtx L1052Cert L1052Hlo L1052Hhi L1052Hwlo L1052Hwhi

/-- **The packed terminal accepts `L1052`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1052Term : pCheckTerm L1052W L1052Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1052TermPos : ∀ x ∈ L1052Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1052Ctx) L1052W_le L1052W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1052Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1052Shape pshapes_len)
    L1052Shape hpos hfoldPS L1052Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1052Bank {x : Fin 6 → ℝ} (hx : x ∈ L1052Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1052TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1053 -/

def L1053Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(104159 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1053Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1053Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(202897 : Int), 99999⟩, ⟨(210191 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1053Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1053Cert : NLICert6 := mkRad2Cert L1053Lo L1053Hi L1053Cq L1053Wq

def L1053W : Fin 6 → PInt := rad2W L1053Cert

theorem L1053W_le : ∀ i, (L1053Cert.wq i).toQ ≤ (L1053W i).toQ := rad2W_le _

theorem L1053W_nonneg : ∀ i, 0 ≤ (L1053Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1053Wq i).toQ := by fin_cases i <;> norm_num [L1053Wq, QR.toQ]
  exact h

theorem L1053Shape : L1053Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1053Hlo : ∀ i, ((L1053Lo i).toQ : ℝ) ≤ ((L1053Cq i).toQ : ℝ) := by
  intro i
  have h : (L1053Lo i).toQ ≤ (L1053Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1053Hhi : ∀ i, ((L1053Cq i).toQ : ℝ) ≤ ((L1053Hi i).toQ : ℝ) := by
  intro i
  have h : (L1053Cq i).toQ ≤ (L1053Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1053Hwlo : ∀ i, ((L1053Cq i).toQ : ℝ) - ((L1053Lo i).toQ : ℝ) ≤ ((L1053Wq i).toQ : ℝ) := by
  intro i
  have h : (L1053Cq i).toQ - (L1053Lo i).toQ ≤ (L1053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1053Hwhi : ∀ i, ((L1053Hi i).toQ : ℝ) - ((L1053Cq i).toQ : ℝ) ≤ ((L1053Wq i).toQ : ℝ) := by
  intro i
  have h : (L1053Hi i).toQ - (L1053Cq i).toQ ≤ (L1053Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1053Ctx : NLCtx L1053Cert :=
  mkCtx L1053Cert L1053Hlo L1053Hhi L1053Hwlo L1053Hwhi

/-- **The packed terminal accepts `L1053`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1053Term : pCheckTerm L1053W L1053Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1053TermPos : ∀ x ∈ L1053Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1053Ctx) L1053W_le L1053W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1053Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1053Shape pshapes_len)
    L1053Shape hpos hfoldPS L1053Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1053Bank {x : Fin 6 → ℝ} (hx : x ∈ L1053Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1053TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1054 -/

def L1054Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1054Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1054Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1054Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1054Cert : NLICert6 := mkRad2Cert L1054Lo L1054Hi L1054Cq L1054Wq

def L1054W : Fin 6 → PInt := rad2W L1054Cert

theorem L1054W_le : ∀ i, (L1054Cert.wq i).toQ ≤ (L1054W i).toQ := rad2W_le _

theorem L1054W_nonneg : ∀ i, 0 ≤ (L1054Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1054Wq i).toQ := by fin_cases i <;> norm_num [L1054Wq, QR.toQ]
  exact h

theorem L1054Shape : L1054Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1054Hlo : ∀ i, ((L1054Lo i).toQ : ℝ) ≤ ((L1054Cq i).toQ : ℝ) := by
  intro i
  have h : (L1054Lo i).toQ ≤ (L1054Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1054Hhi : ∀ i, ((L1054Cq i).toQ : ℝ) ≤ ((L1054Hi i).toQ : ℝ) := by
  intro i
  have h : (L1054Cq i).toQ ≤ (L1054Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1054Hwlo : ∀ i, ((L1054Cq i).toQ : ℝ) - ((L1054Lo i).toQ : ℝ) ≤ ((L1054Wq i).toQ : ℝ) := by
  intro i
  have h : (L1054Cq i).toQ - (L1054Lo i).toQ ≤ (L1054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1054Hwhi : ∀ i, ((L1054Hi i).toQ : ℝ) - ((L1054Cq i).toQ : ℝ) ≤ ((L1054Wq i).toQ : ℝ) := by
  intro i
  have h : (L1054Hi i).toQ - (L1054Cq i).toQ ≤ (L1054Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1054Ctx : NLCtx L1054Cert :=
  mkCtx L1054Cert L1054Hlo L1054Hhi L1054Hwlo L1054Hwhi

/-- **The packed terminal accepts `L1054`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1054Term : pCheckTerm L1054W L1054Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1054TermPos : ∀ x ∈ L1054Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1054Ctx) L1054W_le L1054W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1054Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1054Shape pshapes_len)
    L1054Shape hpos hfoldPS L1054Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1054Bank {x : Fin 6 → ℝ} (hx : x ∈ L1054Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1054TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1055 -/

def L1055Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1055Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(52897 : Int), 24999⟩]
def L1055Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L1055Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1055Cert : NLICert6 := mkRad2Cert L1055Lo L1055Hi L1055Cq L1055Wq

def L1055W : Fin 6 → PInt := rad2W L1055Cert

theorem L1055W_le : ∀ i, (L1055Cert.wq i).toQ ≤ (L1055W i).toQ := rad2W_le _

theorem L1055W_nonneg : ∀ i, 0 ≤ (L1055Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1055Wq i).toQ := by fin_cases i <;> norm_num [L1055Wq, QR.toQ]
  exact h

theorem L1055Shape : L1055Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1055Hlo : ∀ i, ((L1055Lo i).toQ : ℝ) ≤ ((L1055Cq i).toQ : ℝ) := by
  intro i
  have h : (L1055Lo i).toQ ≤ (L1055Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1055Hhi : ∀ i, ((L1055Cq i).toQ : ℝ) ≤ ((L1055Hi i).toQ : ℝ) := by
  intro i
  have h : (L1055Cq i).toQ ≤ (L1055Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1055Hwlo : ∀ i, ((L1055Cq i).toQ : ℝ) - ((L1055Lo i).toQ : ℝ) ≤ ((L1055Wq i).toQ : ℝ) := by
  intro i
  have h : (L1055Cq i).toQ - (L1055Lo i).toQ ≤ (L1055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1055Hwhi : ∀ i, ((L1055Hi i).toQ : ℝ) - ((L1055Cq i).toQ : ℝ) ≤ ((L1055Wq i).toQ : ℝ) := by
  intro i
  have h : (L1055Hi i).toQ - (L1055Cq i).toQ ≤ (L1055Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1055Ctx : NLCtx L1055Cert :=
  mkCtx L1055Cert L1055Hlo L1055Hhi L1055Hwlo L1055Hwhi

/-- **The packed terminal accepts `L1055`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1055Term : pCheckTerm L1055W L1055Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1055TermPos : ∀ x ∈ L1055Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1055Ctx) L1055W_le L1055W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1055Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1055Shape pshapes_len)
    L1055Shape hpos hfoldPS L1055Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1055Bank {x : Fin 6 → ℝ} (hx : x ∈ L1055Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1055TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
