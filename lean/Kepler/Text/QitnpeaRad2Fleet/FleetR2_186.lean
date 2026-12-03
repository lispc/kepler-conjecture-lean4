/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_186 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2976 -/

def L2976Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2976Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2976Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2976Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2976Cert : NLICert6 := mkRad2Cert L2976Lo L2976Hi L2976Cq L2976Wq

def L2976W : Fin 6 → PInt := rad2W L2976Cert

theorem L2976W_le : ∀ i, (L2976Cert.wq i).toQ ≤ (L2976W i).toQ := rad2W_le _

theorem L2976W_nonneg : ∀ i, 0 ≤ (L2976Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2976Wq i).toQ := by fin_cases i <;> norm_num [L2976Wq, QR.toQ]
  exact h

theorem L2976Shape : L2976Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2976Hlo : ∀ i, ((L2976Lo i).toQ : ℝ) ≤ ((L2976Cq i).toQ : ℝ) := by
  intro i
  have h : (L2976Lo i).toQ ≤ (L2976Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2976Hhi : ∀ i, ((L2976Cq i).toQ : ℝ) ≤ ((L2976Hi i).toQ : ℝ) := by
  intro i
  have h : (L2976Cq i).toQ ≤ (L2976Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2976Hwlo : ∀ i, ((L2976Cq i).toQ : ℝ) - ((L2976Lo i).toQ : ℝ) ≤ ((L2976Wq i).toQ : ℝ) := by
  intro i
  have h : (L2976Cq i).toQ - (L2976Lo i).toQ ≤ (L2976Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2976Hwhi : ∀ i, ((L2976Hi i).toQ : ℝ) - ((L2976Cq i).toQ : ℝ) ≤ ((L2976Wq i).toQ : ℝ) := by
  intro i
  have h : (L2976Hi i).toQ - (L2976Cq i).toQ ≤ (L2976Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2976Ctx : NLCtx L2976Cert :=
  mkCtx L2976Cert L2976Hlo L2976Hhi L2976Hwlo L2976Hwhi

/-- **The packed terminal accepts `L2976`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2976Term : pCheckTerm L2976W L2976Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2976TermPos : ∀ x ∈ L2976Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2976Ctx) L2976W_le L2976W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2976Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2976Shape pshapes_len)
    L2976Shape hpos hfoldPS L2976Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2976Bank {x : Fin 6 → ℝ} (hx : x ∈ L2976Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2976TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2977 -/

def L2977Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2977Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2977Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2977Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2977Cert : NLICert6 := mkRad2Cert L2977Lo L2977Hi L2977Cq L2977Wq

def L2977W : Fin 6 → PInt := rad2W L2977Cert

theorem L2977W_le : ∀ i, (L2977Cert.wq i).toQ ≤ (L2977W i).toQ := rad2W_le _

theorem L2977W_nonneg : ∀ i, 0 ≤ (L2977Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2977Wq i).toQ := by fin_cases i <;> norm_num [L2977Wq, QR.toQ]
  exact h

theorem L2977Shape : L2977Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2977Hlo : ∀ i, ((L2977Lo i).toQ : ℝ) ≤ ((L2977Cq i).toQ : ℝ) := by
  intro i
  have h : (L2977Lo i).toQ ≤ (L2977Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2977Hhi : ∀ i, ((L2977Cq i).toQ : ℝ) ≤ ((L2977Hi i).toQ : ℝ) := by
  intro i
  have h : (L2977Cq i).toQ ≤ (L2977Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2977Hwlo : ∀ i, ((L2977Cq i).toQ : ℝ) - ((L2977Lo i).toQ : ℝ) ≤ ((L2977Wq i).toQ : ℝ) := by
  intro i
  have h : (L2977Cq i).toQ - (L2977Lo i).toQ ≤ (L2977Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2977Hwhi : ∀ i, ((L2977Hi i).toQ : ℝ) - ((L2977Cq i).toQ : ℝ) ≤ ((L2977Wq i).toQ : ℝ) := by
  intro i
  have h : (L2977Hi i).toQ - (L2977Cq i).toQ ≤ (L2977Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2977Ctx : NLCtx L2977Cert :=
  mkCtx L2977Cert L2977Hlo L2977Hhi L2977Hwlo L2977Hwhi

/-- **The packed terminal accepts `L2977`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2977Term : pCheckTerm L2977W L2977Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2977TermPos : ∀ x ∈ L2977Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2977Ctx) L2977W_le L2977W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2977Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2977Shape pshapes_len)
    L2977Shape hpos hfoldPS L2977Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2977Bank {x : Fin 6 → ℝ} (hx : x ∈ L2977Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2977TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2978 -/

def L2978Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2978Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2978Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2978Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2978Cert : NLICert6 := mkRad2Cert L2978Lo L2978Hi L2978Cq L2978Wq

def L2978W : Fin 6 → PInt := rad2W L2978Cert

theorem L2978W_le : ∀ i, (L2978Cert.wq i).toQ ≤ (L2978W i).toQ := rad2W_le _

theorem L2978W_nonneg : ∀ i, 0 ≤ (L2978Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2978Wq i).toQ := by fin_cases i <;> norm_num [L2978Wq, QR.toQ]
  exact h

theorem L2978Shape : L2978Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2978Hlo : ∀ i, ((L2978Lo i).toQ : ℝ) ≤ ((L2978Cq i).toQ : ℝ) := by
  intro i
  have h : (L2978Lo i).toQ ≤ (L2978Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2978Hhi : ∀ i, ((L2978Cq i).toQ : ℝ) ≤ ((L2978Hi i).toQ : ℝ) := by
  intro i
  have h : (L2978Cq i).toQ ≤ (L2978Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2978Hwlo : ∀ i, ((L2978Cq i).toQ : ℝ) - ((L2978Lo i).toQ : ℝ) ≤ ((L2978Wq i).toQ : ℝ) := by
  intro i
  have h : (L2978Cq i).toQ - (L2978Lo i).toQ ≤ (L2978Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2978Hwhi : ∀ i, ((L2978Hi i).toQ : ℝ) - ((L2978Cq i).toQ : ℝ) ≤ ((L2978Wq i).toQ : ℝ) := by
  intro i
  have h : (L2978Hi i).toQ - (L2978Cq i).toQ ≤ (L2978Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2978Ctx : NLCtx L2978Cert :=
  mkCtx L2978Cert L2978Hlo L2978Hhi L2978Hwlo L2978Hwhi

/-- **The packed terminal accepts `L2978`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2978Term : pCheckTerm L2978W L2978Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2978TermPos : ∀ x ∈ L2978Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2978Ctx) L2978W_le L2978W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2978Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2978Shape pshapes_len)
    L2978Shape hpos hfoldPS L2978Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2978Bank {x : Fin 6 → ℝ} (hx : x ∈ L2978Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2978TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2979 -/

def L2979Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2979Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2979Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2979Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2979Cert : NLICert6 := mkRad2Cert L2979Lo L2979Hi L2979Cq L2979Wq

def L2979W : Fin 6 → PInt := rad2W L2979Cert

theorem L2979W_le : ∀ i, (L2979Cert.wq i).toQ ≤ (L2979W i).toQ := rad2W_le _

theorem L2979W_nonneg : ∀ i, 0 ≤ (L2979Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2979Wq i).toQ := by fin_cases i <;> norm_num [L2979Wq, QR.toQ]
  exact h

theorem L2979Shape : L2979Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2979Hlo : ∀ i, ((L2979Lo i).toQ : ℝ) ≤ ((L2979Cq i).toQ : ℝ) := by
  intro i
  have h : (L2979Lo i).toQ ≤ (L2979Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2979Hhi : ∀ i, ((L2979Cq i).toQ : ℝ) ≤ ((L2979Hi i).toQ : ℝ) := by
  intro i
  have h : (L2979Cq i).toQ ≤ (L2979Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2979Hwlo : ∀ i, ((L2979Cq i).toQ : ℝ) - ((L2979Lo i).toQ : ℝ) ≤ ((L2979Wq i).toQ : ℝ) := by
  intro i
  have h : (L2979Cq i).toQ - (L2979Lo i).toQ ≤ (L2979Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2979Hwhi : ∀ i, ((L2979Hi i).toQ : ℝ) - ((L2979Cq i).toQ : ℝ) ≤ ((L2979Wq i).toQ : ℝ) := by
  intro i
  have h : (L2979Hi i).toQ - (L2979Cq i).toQ ≤ (L2979Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2979Ctx : NLCtx L2979Cert :=
  mkCtx L2979Cert L2979Hlo L2979Hhi L2979Hwlo L2979Hwhi

/-- **The packed terminal accepts `L2979`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2979Term : pCheckTerm L2979W L2979Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2979TermPos : ∀ x ∈ L2979Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2979Ctx) L2979W_le L2979W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2979Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2979Shape pshapes_len)
    L2979Shape hpos hfoldPS L2979Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2979Bank {x : Fin 6 → ℝ} (hx : x ∈ L2979Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2979TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2980 -/

def L2980Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2980Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2980Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2980Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2980Cert : NLICert6 := mkRad2Cert L2980Lo L2980Hi L2980Cq L2980Wq

def L2980W : Fin 6 → PInt := rad2W L2980Cert

theorem L2980W_le : ∀ i, (L2980Cert.wq i).toQ ≤ (L2980W i).toQ := rad2W_le _

theorem L2980W_nonneg : ∀ i, 0 ≤ (L2980Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2980Wq i).toQ := by fin_cases i <;> norm_num [L2980Wq, QR.toQ]
  exact h

theorem L2980Shape : L2980Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2980Hlo : ∀ i, ((L2980Lo i).toQ : ℝ) ≤ ((L2980Cq i).toQ : ℝ) := by
  intro i
  have h : (L2980Lo i).toQ ≤ (L2980Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2980Hhi : ∀ i, ((L2980Cq i).toQ : ℝ) ≤ ((L2980Hi i).toQ : ℝ) := by
  intro i
  have h : (L2980Cq i).toQ ≤ (L2980Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2980Hwlo : ∀ i, ((L2980Cq i).toQ : ℝ) - ((L2980Lo i).toQ : ℝ) ≤ ((L2980Wq i).toQ : ℝ) := by
  intro i
  have h : (L2980Cq i).toQ - (L2980Lo i).toQ ≤ (L2980Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2980Hwhi : ∀ i, ((L2980Hi i).toQ : ℝ) - ((L2980Cq i).toQ : ℝ) ≤ ((L2980Wq i).toQ : ℝ) := by
  intro i
  have h : (L2980Hi i).toQ - (L2980Cq i).toQ ≤ (L2980Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2980Ctx : NLCtx L2980Cert :=
  mkCtx L2980Cert L2980Hlo L2980Hhi L2980Hwlo L2980Hwhi

/-- **The packed terminal accepts `L2980`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2980Term : pCheckTerm L2980W L2980Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2980TermPos : ∀ x ∈ L2980Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2980Ctx) L2980W_le L2980W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2980Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2980Shape pshapes_len)
    L2980Shape hpos hfoldPS L2980Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2980Bank {x : Fin 6 → ℝ} (hx : x ∈ L2980Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2980TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2981 -/

def L2981Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2981Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2981Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2981Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2981Cert : NLICert6 := mkRad2Cert L2981Lo L2981Hi L2981Cq L2981Wq

def L2981W : Fin 6 → PInt := rad2W L2981Cert

theorem L2981W_le : ∀ i, (L2981Cert.wq i).toQ ≤ (L2981W i).toQ := rad2W_le _

theorem L2981W_nonneg : ∀ i, 0 ≤ (L2981Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2981Wq i).toQ := by fin_cases i <;> norm_num [L2981Wq, QR.toQ]
  exact h

theorem L2981Shape : L2981Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2981Hlo : ∀ i, ((L2981Lo i).toQ : ℝ) ≤ ((L2981Cq i).toQ : ℝ) := by
  intro i
  have h : (L2981Lo i).toQ ≤ (L2981Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2981Hhi : ∀ i, ((L2981Cq i).toQ : ℝ) ≤ ((L2981Hi i).toQ : ℝ) := by
  intro i
  have h : (L2981Cq i).toQ ≤ (L2981Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2981Hwlo : ∀ i, ((L2981Cq i).toQ : ℝ) - ((L2981Lo i).toQ : ℝ) ≤ ((L2981Wq i).toQ : ℝ) := by
  intro i
  have h : (L2981Cq i).toQ - (L2981Lo i).toQ ≤ (L2981Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2981Hwhi : ∀ i, ((L2981Hi i).toQ : ℝ) - ((L2981Cq i).toQ : ℝ) ≤ ((L2981Wq i).toQ : ℝ) := by
  intro i
  have h : (L2981Hi i).toQ - (L2981Cq i).toQ ≤ (L2981Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2981Ctx : NLCtx L2981Cert :=
  mkCtx L2981Cert L2981Hlo L2981Hhi L2981Hwlo L2981Hwhi

/-- **The packed terminal accepts `L2981`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2981Term : pCheckTerm L2981W L2981Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2981TermPos : ∀ x ∈ L2981Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2981Ctx) L2981W_le L2981W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2981Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2981Shape pshapes_len)
    L2981Shape hpos hfoldPS L2981Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2981Bank {x : Fin 6 → ℝ} (hx : x ∈ L2981Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2981TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2982 -/

def L2982Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2982Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2982Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2982Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2982Cert : NLICert6 := mkRad2Cert L2982Lo L2982Hi L2982Cq L2982Wq

def L2982W : Fin 6 → PInt := rad2W L2982Cert

theorem L2982W_le : ∀ i, (L2982Cert.wq i).toQ ≤ (L2982W i).toQ := rad2W_le _

theorem L2982W_nonneg : ∀ i, 0 ≤ (L2982Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2982Wq i).toQ := by fin_cases i <;> norm_num [L2982Wq, QR.toQ]
  exact h

theorem L2982Shape : L2982Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2982Hlo : ∀ i, ((L2982Lo i).toQ : ℝ) ≤ ((L2982Cq i).toQ : ℝ) := by
  intro i
  have h : (L2982Lo i).toQ ≤ (L2982Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2982Hhi : ∀ i, ((L2982Cq i).toQ : ℝ) ≤ ((L2982Hi i).toQ : ℝ) := by
  intro i
  have h : (L2982Cq i).toQ ≤ (L2982Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2982Hwlo : ∀ i, ((L2982Cq i).toQ : ℝ) - ((L2982Lo i).toQ : ℝ) ≤ ((L2982Wq i).toQ : ℝ) := by
  intro i
  have h : (L2982Cq i).toQ - (L2982Lo i).toQ ≤ (L2982Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2982Hwhi : ∀ i, ((L2982Hi i).toQ : ℝ) - ((L2982Cq i).toQ : ℝ) ≤ ((L2982Wq i).toQ : ℝ) := by
  intro i
  have h : (L2982Hi i).toQ - (L2982Cq i).toQ ≤ (L2982Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2982Ctx : NLCtx L2982Cert :=
  mkCtx L2982Cert L2982Hlo L2982Hhi L2982Hwlo L2982Hwhi

/-- **The packed terminal accepts `L2982`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2982Term : pCheckTerm L2982W L2982Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2982TermPos : ∀ x ∈ L2982Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2982Ctx) L2982W_le L2982W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2982Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2982Shape pshapes_len)
    L2982Shape hpos hfoldPS L2982Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2982Bank {x : Fin 6 → ℝ} (hx : x ∈ L2982Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2982TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2983 -/

def L2983Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2983Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2983Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2983Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2983Cert : NLICert6 := mkRad2Cert L2983Lo L2983Hi L2983Cq L2983Wq

def L2983W : Fin 6 → PInt := rad2W L2983Cert

theorem L2983W_le : ∀ i, (L2983Cert.wq i).toQ ≤ (L2983W i).toQ := rad2W_le _

theorem L2983W_nonneg : ∀ i, 0 ≤ (L2983Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2983Wq i).toQ := by fin_cases i <;> norm_num [L2983Wq, QR.toQ]
  exact h

theorem L2983Shape : L2983Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2983Hlo : ∀ i, ((L2983Lo i).toQ : ℝ) ≤ ((L2983Cq i).toQ : ℝ) := by
  intro i
  have h : (L2983Lo i).toQ ≤ (L2983Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2983Hhi : ∀ i, ((L2983Cq i).toQ : ℝ) ≤ ((L2983Hi i).toQ : ℝ) := by
  intro i
  have h : (L2983Cq i).toQ ≤ (L2983Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2983Hwlo : ∀ i, ((L2983Cq i).toQ : ℝ) - ((L2983Lo i).toQ : ℝ) ≤ ((L2983Wq i).toQ : ℝ) := by
  intro i
  have h : (L2983Cq i).toQ - (L2983Lo i).toQ ≤ (L2983Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2983Hwhi : ∀ i, ((L2983Hi i).toQ : ℝ) - ((L2983Cq i).toQ : ℝ) ≤ ((L2983Wq i).toQ : ℝ) := by
  intro i
  have h : (L2983Hi i).toQ - (L2983Cq i).toQ ≤ (L2983Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2983Ctx : NLCtx L2983Cert :=
  mkCtx L2983Cert L2983Hlo L2983Hhi L2983Hwlo L2983Hwhi

/-- **The packed terminal accepts `L2983`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2983Term : pCheckTerm L2983W L2983Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2983TermPos : ∀ x ∈ L2983Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2983Ctx) L2983W_le L2983W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2983Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2983Shape pshapes_len)
    L2983Shape hpos hfoldPS L2983Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2983Bank {x : Fin 6 → ℝ} (hx : x ∈ L2983Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2983TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2984 -/

def L2984Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2984Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2984Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2984Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2984Cert : NLICert6 := mkRad2Cert L2984Lo L2984Hi L2984Cq L2984Wq

def L2984W : Fin 6 → PInt := rad2W L2984Cert

theorem L2984W_le : ∀ i, (L2984Cert.wq i).toQ ≤ (L2984W i).toQ := rad2W_le _

theorem L2984W_nonneg : ∀ i, 0 ≤ (L2984Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2984Wq i).toQ := by fin_cases i <;> norm_num [L2984Wq, QR.toQ]
  exact h

theorem L2984Shape : L2984Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2984Hlo : ∀ i, ((L2984Lo i).toQ : ℝ) ≤ ((L2984Cq i).toQ : ℝ) := by
  intro i
  have h : (L2984Lo i).toQ ≤ (L2984Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2984Hhi : ∀ i, ((L2984Cq i).toQ : ℝ) ≤ ((L2984Hi i).toQ : ℝ) := by
  intro i
  have h : (L2984Cq i).toQ ≤ (L2984Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2984Hwlo : ∀ i, ((L2984Cq i).toQ : ℝ) - ((L2984Lo i).toQ : ℝ) ≤ ((L2984Wq i).toQ : ℝ) := by
  intro i
  have h : (L2984Cq i).toQ - (L2984Lo i).toQ ≤ (L2984Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2984Hwhi : ∀ i, ((L2984Hi i).toQ : ℝ) - ((L2984Cq i).toQ : ℝ) ≤ ((L2984Wq i).toQ : ℝ) := by
  intro i
  have h : (L2984Hi i).toQ - (L2984Cq i).toQ ≤ (L2984Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2984Ctx : NLCtx L2984Cert :=
  mkCtx L2984Cert L2984Hlo L2984Hhi L2984Hwlo L2984Hwhi

/-- **The packed terminal accepts `L2984`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2984Term : pCheckTerm L2984W L2984Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2984TermPos : ∀ x ∈ L2984Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2984Ctx) L2984W_le L2984W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2984Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2984Shape pshapes_len)
    L2984Shape hpos hfoldPS L2984Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2984Bank {x : Fin 6 → ℝ} (hx : x ∈ L2984Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2984TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2985 -/

def L2985Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2985Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2985Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2985Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2985Cert : NLICert6 := mkRad2Cert L2985Lo L2985Hi L2985Cq L2985Wq

def L2985W : Fin 6 → PInt := rad2W L2985Cert

theorem L2985W_le : ∀ i, (L2985Cert.wq i).toQ ≤ (L2985W i).toQ := rad2W_le _

theorem L2985W_nonneg : ∀ i, 0 ≤ (L2985Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2985Wq i).toQ := by fin_cases i <;> norm_num [L2985Wq, QR.toQ]
  exact h

theorem L2985Shape : L2985Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2985Hlo : ∀ i, ((L2985Lo i).toQ : ℝ) ≤ ((L2985Cq i).toQ : ℝ) := by
  intro i
  have h : (L2985Lo i).toQ ≤ (L2985Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2985Hhi : ∀ i, ((L2985Cq i).toQ : ℝ) ≤ ((L2985Hi i).toQ : ℝ) := by
  intro i
  have h : (L2985Cq i).toQ ≤ (L2985Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2985Hwlo : ∀ i, ((L2985Cq i).toQ : ℝ) - ((L2985Lo i).toQ : ℝ) ≤ ((L2985Wq i).toQ : ℝ) := by
  intro i
  have h : (L2985Cq i).toQ - (L2985Lo i).toQ ≤ (L2985Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2985Hwhi : ∀ i, ((L2985Hi i).toQ : ℝ) - ((L2985Cq i).toQ : ℝ) ≤ ((L2985Wq i).toQ : ℝ) := by
  intro i
  have h : (L2985Hi i).toQ - (L2985Cq i).toQ ≤ (L2985Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2985Ctx : NLCtx L2985Cert :=
  mkCtx L2985Cert L2985Hlo L2985Hhi L2985Hwlo L2985Hwhi

/-- **The packed terminal accepts `L2985`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2985Term : pCheckTerm L2985W L2985Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2985TermPos : ∀ x ∈ L2985Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2985Ctx) L2985W_le L2985W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2985Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2985Shape pshapes_len)
    L2985Shape hpos hfoldPS L2985Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2985Bank {x : Fin 6 → ℝ} (hx : x ∈ L2985Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2985TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2986 -/

def L2986Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2986Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2986Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2986Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2986Cert : NLICert6 := mkRad2Cert L2986Lo L2986Hi L2986Cq L2986Wq

def L2986W : Fin 6 → PInt := rad2W L2986Cert

theorem L2986W_le : ∀ i, (L2986Cert.wq i).toQ ≤ (L2986W i).toQ := rad2W_le _

theorem L2986W_nonneg : ∀ i, 0 ≤ (L2986Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2986Wq i).toQ := by fin_cases i <;> norm_num [L2986Wq, QR.toQ]
  exact h

theorem L2986Shape : L2986Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2986Hlo : ∀ i, ((L2986Lo i).toQ : ℝ) ≤ ((L2986Cq i).toQ : ℝ) := by
  intro i
  have h : (L2986Lo i).toQ ≤ (L2986Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2986Hhi : ∀ i, ((L2986Cq i).toQ : ℝ) ≤ ((L2986Hi i).toQ : ℝ) := by
  intro i
  have h : (L2986Cq i).toQ ≤ (L2986Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2986Hwlo : ∀ i, ((L2986Cq i).toQ : ℝ) - ((L2986Lo i).toQ : ℝ) ≤ ((L2986Wq i).toQ : ℝ) := by
  intro i
  have h : (L2986Cq i).toQ - (L2986Lo i).toQ ≤ (L2986Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2986Hwhi : ∀ i, ((L2986Hi i).toQ : ℝ) - ((L2986Cq i).toQ : ℝ) ≤ ((L2986Wq i).toQ : ℝ) := by
  intro i
  have h : (L2986Hi i).toQ - (L2986Cq i).toQ ≤ (L2986Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2986Ctx : NLCtx L2986Cert :=
  mkCtx L2986Cert L2986Hlo L2986Hhi L2986Hwlo L2986Hwhi

/-- **The packed terminal accepts `L2986`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2986Term : pCheckTerm L2986W L2986Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2986TermPos : ∀ x ∈ L2986Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2986Ctx) L2986W_le L2986W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2986Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2986Shape pshapes_len)
    L2986Shape hpos hfoldPS L2986Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2986Bank {x : Fin 6 → ℝ} (hx : x ∈ L2986Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2986TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2987 -/

def L2987Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2987Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2987Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2987Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2987Cert : NLICert6 := mkRad2Cert L2987Lo L2987Hi L2987Cq L2987Wq

def L2987W : Fin 6 → PInt := rad2W L2987Cert

theorem L2987W_le : ∀ i, (L2987Cert.wq i).toQ ≤ (L2987W i).toQ := rad2W_le _

theorem L2987W_nonneg : ∀ i, 0 ≤ (L2987Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2987Wq i).toQ := by fin_cases i <;> norm_num [L2987Wq, QR.toQ]
  exact h

theorem L2987Shape : L2987Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2987Hlo : ∀ i, ((L2987Lo i).toQ : ℝ) ≤ ((L2987Cq i).toQ : ℝ) := by
  intro i
  have h : (L2987Lo i).toQ ≤ (L2987Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2987Hhi : ∀ i, ((L2987Cq i).toQ : ℝ) ≤ ((L2987Hi i).toQ : ℝ) := by
  intro i
  have h : (L2987Cq i).toQ ≤ (L2987Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2987Hwlo : ∀ i, ((L2987Cq i).toQ : ℝ) - ((L2987Lo i).toQ : ℝ) ≤ ((L2987Wq i).toQ : ℝ) := by
  intro i
  have h : (L2987Cq i).toQ - (L2987Lo i).toQ ≤ (L2987Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2987Hwhi : ∀ i, ((L2987Hi i).toQ : ℝ) - ((L2987Cq i).toQ : ℝ) ≤ ((L2987Wq i).toQ : ℝ) := by
  intro i
  have h : (L2987Hi i).toQ - (L2987Cq i).toQ ≤ (L2987Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2987Ctx : NLCtx L2987Cert :=
  mkCtx L2987Cert L2987Hlo L2987Hhi L2987Hwlo L2987Hwhi

/-- **The packed terminal accepts `L2987`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2987Term : pCheckTerm L2987W L2987Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2987TermPos : ∀ x ∈ L2987Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2987Ctx) L2987W_le L2987W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2987Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2987Shape pshapes_len)
    L2987Shape hpos hfoldPS L2987Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2987Bank {x : Fin 6 → ℝ} (hx : x ∈ L2987Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2987TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2988 -/

def L2988Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(2 : Int), 0⟩]
def L2988Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(22897 : Int), 9999⟩, ⟨(102897 : Int), 49999⟩]
def L2988Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2988Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2988Cert : NLICert6 := mkRad2Cert L2988Lo L2988Hi L2988Cq L2988Wq

def L2988W : Fin 6 → PInt := rad2W L2988Cert

theorem L2988W_le : ∀ i, (L2988Cert.wq i).toQ ≤ (L2988W i).toQ := rad2W_le _

theorem L2988W_nonneg : ∀ i, 0 ≤ (L2988Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2988Wq i).toQ := by fin_cases i <;> norm_num [L2988Wq, QR.toQ]
  exact h

theorem L2988Shape : L2988Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2988Hlo : ∀ i, ((L2988Lo i).toQ : ℝ) ≤ ((L2988Cq i).toQ : ℝ) := by
  intro i
  have h : (L2988Lo i).toQ ≤ (L2988Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2988Hhi : ∀ i, ((L2988Cq i).toQ : ℝ) ≤ ((L2988Hi i).toQ : ℝ) := by
  intro i
  have h : (L2988Cq i).toQ ≤ (L2988Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2988Hwlo : ∀ i, ((L2988Cq i).toQ : ℝ) - ((L2988Lo i).toQ : ℝ) ≤ ((L2988Wq i).toQ : ℝ) := by
  intro i
  have h : (L2988Cq i).toQ - (L2988Lo i).toQ ≤ (L2988Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2988Hwhi : ∀ i, ((L2988Hi i).toQ : ℝ) - ((L2988Cq i).toQ : ℝ) ≤ ((L2988Wq i).toQ : ℝ) := by
  intro i
  have h : (L2988Hi i).toQ - (L2988Cq i).toQ ≤ (L2988Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2988Ctx : NLCtx L2988Cert :=
  mkCtx L2988Cert L2988Hlo L2988Hhi L2988Hwlo L2988Hwhi

/-- **The packed terminal accepts `L2988`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2988Term : pCheckTerm L2988W L2988Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2988TermPos : ∀ x ∈ L2988Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2988Ctx) L2988W_le L2988W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2988Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2988Shape pshapes_len)
    L2988Shape hpos hfoldPS L2988Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2988Bank {x : Fin 6 → ℝ} (hx : x ∈ L2988Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2988TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2989 -/

def L2989Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2989Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2989Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2989Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2989Cert : NLICert6 := mkRad2Cert L2989Lo L2989Hi L2989Cq L2989Wq

def L2989W : Fin 6 → PInt := rad2W L2989Cert

theorem L2989W_le : ∀ i, (L2989Cert.wq i).toQ ≤ (L2989W i).toQ := rad2W_le _

theorem L2989W_nonneg : ∀ i, 0 ≤ (L2989Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2989Wq i).toQ := by fin_cases i <;> norm_num [L2989Wq, QR.toQ]
  exact h

theorem L2989Shape : L2989Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2989Hlo : ∀ i, ((L2989Lo i).toQ : ℝ) ≤ ((L2989Cq i).toQ : ℝ) := by
  intro i
  have h : (L2989Lo i).toQ ≤ (L2989Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2989Hhi : ∀ i, ((L2989Cq i).toQ : ℝ) ≤ ((L2989Hi i).toQ : ℝ) := by
  intro i
  have h : (L2989Cq i).toQ ≤ (L2989Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2989Hwlo : ∀ i, ((L2989Cq i).toQ : ℝ) - ((L2989Lo i).toQ : ℝ) ≤ ((L2989Wq i).toQ : ℝ) := by
  intro i
  have h : (L2989Cq i).toQ - (L2989Lo i).toQ ≤ (L2989Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2989Hwhi : ∀ i, ((L2989Hi i).toQ : ℝ) - ((L2989Cq i).toQ : ℝ) ≤ ((L2989Wq i).toQ : ℝ) := by
  intro i
  have h : (L2989Hi i).toQ - (L2989Cq i).toQ ≤ (L2989Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2989Ctx : NLCtx L2989Cert :=
  mkCtx L2989Cert L2989Hlo L2989Hhi L2989Hwlo L2989Hwhi

/-- **The packed terminal accepts `L2989`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2989Term : pCheckTerm L2989W L2989Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2989TermPos : ∀ x ∈ L2989Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2989Ctx) L2989W_le L2989W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2989Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2989Shape pshapes_len)
    L2989Shape hpos hfoldPS L2989Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2989Bank {x : Fin 6 → ℝ} (hx : x ∈ L2989Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2989TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2990 -/

def L2990Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(22897 : Int), 9999⟩, ⟨(2 : Int), 0⟩]
def L2990Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(58691 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L2990Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(231867 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L2990Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2990Cert : NLICert6 := mkRad2Cert L2990Lo L2990Hi L2990Cq L2990Wq

def L2990W : Fin 6 → PInt := rad2W L2990Cert

theorem L2990W_le : ∀ i, (L2990Cert.wq i).toQ ≤ (L2990W i).toQ := rad2W_le _

theorem L2990W_nonneg : ∀ i, 0 ≤ (L2990Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2990Wq i).toQ := by fin_cases i <;> norm_num [L2990Wq, QR.toQ]
  exact h

theorem L2990Shape : L2990Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2990Hlo : ∀ i, ((L2990Lo i).toQ : ℝ) ≤ ((L2990Cq i).toQ : ℝ) := by
  intro i
  have h : (L2990Lo i).toQ ≤ (L2990Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2990Hhi : ∀ i, ((L2990Cq i).toQ : ℝ) ≤ ((L2990Hi i).toQ : ℝ) := by
  intro i
  have h : (L2990Cq i).toQ ≤ (L2990Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2990Hwlo : ∀ i, ((L2990Cq i).toQ : ℝ) - ((L2990Lo i).toQ : ℝ) ≤ ((L2990Wq i).toQ : ℝ) := by
  intro i
  have h : (L2990Cq i).toQ - (L2990Lo i).toQ ≤ (L2990Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2990Hwhi : ∀ i, ((L2990Hi i).toQ : ℝ) - ((L2990Cq i).toQ : ℝ) ≤ ((L2990Wq i).toQ : ℝ) := by
  intro i
  have h : (L2990Hi i).toQ - (L2990Cq i).toQ ≤ (L2990Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2990Ctx : NLCtx L2990Cert :=
  mkCtx L2990Cert L2990Hlo L2990Hhi L2990Hwlo L2990Hwhi

/-- **The packed terminal accepts `L2990`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2990Term : pCheckTerm L2990W L2990Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2990TermPos : ∀ x ∈ L2990Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2990Ctx) L2990W_le L2990W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2990Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2990Shape pshapes_len)
    L2990Shape hpos hfoldPS L2990Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2990Bank {x : Fin 6 → ℝ} (hx : x ∈ L2990Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2990TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2991 -/

def L2991Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L2991Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(22897 : Int), 9999⟩, ⟨(52897 : Int), 24999⟩]
def L2991Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(226073 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L2991Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2991Cert : NLICert6 := mkRad2Cert L2991Lo L2991Hi L2991Cq L2991Wq

def L2991W : Fin 6 → PInt := rad2W L2991Cert

theorem L2991W_le : ∀ i, (L2991Cert.wq i).toQ ≤ (L2991W i).toQ := rad2W_le _

theorem L2991W_nonneg : ∀ i, 0 ≤ (L2991Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2991Wq i).toQ := by fin_cases i <;> norm_num [L2991Wq, QR.toQ]
  exact h

theorem L2991Shape : L2991Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2991Hlo : ∀ i, ((L2991Lo i).toQ : ℝ) ≤ ((L2991Cq i).toQ : ℝ) := by
  intro i
  have h : (L2991Lo i).toQ ≤ (L2991Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2991Hhi : ∀ i, ((L2991Cq i).toQ : ℝ) ≤ ((L2991Hi i).toQ : ℝ) := by
  intro i
  have h : (L2991Cq i).toQ ≤ (L2991Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2991Hwlo : ∀ i, ((L2991Cq i).toQ : ℝ) - ((L2991Lo i).toQ : ℝ) ≤ ((L2991Wq i).toQ : ℝ) := by
  intro i
  have h : (L2991Cq i).toQ - (L2991Lo i).toQ ≤ (L2991Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2991Hwhi : ∀ i, ((L2991Hi i).toQ : ℝ) - ((L2991Cq i).toQ : ℝ) ≤ ((L2991Wq i).toQ : ℝ) := by
  intro i
  have h : (L2991Hi i).toQ - (L2991Cq i).toQ ≤ (L2991Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2991Ctx : NLCtx L2991Cert :=
  mkCtx L2991Cert L2991Hlo L2991Hhi L2991Hwlo L2991Hwhi

/-- **The packed terminal accepts `L2991`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2991Term : pCheckTerm L2991W L2991Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2991TermPos : ∀ x ∈ L2991Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2991Ctx) L2991W_le L2991W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2991Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2991Shape pshapes_len)
    L2991Shape hpos hfoldPS L2991Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2991Bank {x : Fin 6 → ℝ} (hx : x ∈ L2991Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2991TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
