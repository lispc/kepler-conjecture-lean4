/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_107 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1712 -/

def L1712Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1712Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1712Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1712Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1712Cert : NLICert6 := mkRad2Cert L1712Lo L1712Hi L1712Cq L1712Wq

def L1712W : Fin 6 → PInt := rad2W L1712Cert

theorem L1712W_le : ∀ i, (L1712Cert.wq i).toQ ≤ (L1712W i).toQ := rad2W_le _

theorem L1712W_nonneg : ∀ i, 0 ≤ (L1712Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1712Wq i).toQ := by fin_cases i <;> norm_num [L1712Wq, QR.toQ]
  exact h

theorem L1712Shape : L1712Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1712Hlo : ∀ i, ((L1712Lo i).toQ : ℝ) ≤ ((L1712Cq i).toQ : ℝ) := by
  intro i
  have h : (L1712Lo i).toQ ≤ (L1712Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1712Hhi : ∀ i, ((L1712Cq i).toQ : ℝ) ≤ ((L1712Hi i).toQ : ℝ) := by
  intro i
  have h : (L1712Cq i).toQ ≤ (L1712Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1712Hwlo : ∀ i, ((L1712Cq i).toQ : ℝ) - ((L1712Lo i).toQ : ℝ) ≤ ((L1712Wq i).toQ : ℝ) := by
  intro i
  have h : (L1712Cq i).toQ - (L1712Lo i).toQ ≤ (L1712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1712Hwhi : ∀ i, ((L1712Hi i).toQ : ℝ) - ((L1712Cq i).toQ : ℝ) ≤ ((L1712Wq i).toQ : ℝ) := by
  intro i
  have h : (L1712Hi i).toQ - (L1712Cq i).toQ ≤ (L1712Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1712Ctx : NLCtx L1712Cert :=
  mkCtx L1712Cert L1712Hlo L1712Hhi L1712Hwlo L1712Hwhi

/-- **The packed terminal accepts `L1712`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1712Term : pCheckTerm L1712W L1712Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1712TermPos : ∀ x ∈ L1712Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1712Ctx) L1712W_le L1712W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1712Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1712Shape pshapes_len)
    L1712Shape hpos hfoldPS L1712Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1712Bank {x : Fin 6 → ℝ} (hx : x ∈ L1712Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1712TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1713 -/

def L1713Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1713Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1713Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1713Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1713Cert : NLICert6 := mkRad2Cert L1713Lo L1713Hi L1713Cq L1713Wq

def L1713W : Fin 6 → PInt := rad2W L1713Cert

theorem L1713W_le : ∀ i, (L1713Cert.wq i).toQ ≤ (L1713W i).toQ := rad2W_le _

theorem L1713W_nonneg : ∀ i, 0 ≤ (L1713Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1713Wq i).toQ := by fin_cases i <;> norm_num [L1713Wq, QR.toQ]
  exact h

theorem L1713Shape : L1713Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1713Hlo : ∀ i, ((L1713Lo i).toQ : ℝ) ≤ ((L1713Cq i).toQ : ℝ) := by
  intro i
  have h : (L1713Lo i).toQ ≤ (L1713Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1713Hhi : ∀ i, ((L1713Cq i).toQ : ℝ) ≤ ((L1713Hi i).toQ : ℝ) := by
  intro i
  have h : (L1713Cq i).toQ ≤ (L1713Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1713Hwlo : ∀ i, ((L1713Cq i).toQ : ℝ) - ((L1713Lo i).toQ : ℝ) ≤ ((L1713Wq i).toQ : ℝ) := by
  intro i
  have h : (L1713Cq i).toQ - (L1713Lo i).toQ ≤ (L1713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1713Hwhi : ∀ i, ((L1713Hi i).toQ : ℝ) - ((L1713Cq i).toQ : ℝ) ≤ ((L1713Wq i).toQ : ℝ) := by
  intro i
  have h : (L1713Hi i).toQ - (L1713Cq i).toQ ≤ (L1713Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1713Ctx : NLCtx L1713Cert :=
  mkCtx L1713Cert L1713Hlo L1713Hhi L1713Hwlo L1713Hwhi

/-- **The packed terminal accepts `L1713`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1713Term : pCheckTerm L1713W L1713Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1713TermPos : ∀ x ∈ L1713Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1713Ctx) L1713W_le L1713W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1713Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1713Shape pshapes_len)
    L1713Shape hpos hfoldPS L1713Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1713Bank {x : Fin 6 → ℝ} (hx : x ∈ L1713Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1713TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1714 -/

def L1714Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1714Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1714Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1714Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1714Cert : NLICert6 := mkRad2Cert L1714Lo L1714Hi L1714Cq L1714Wq

def L1714W : Fin 6 → PInt := rad2W L1714Cert

theorem L1714W_le : ∀ i, (L1714Cert.wq i).toQ ≤ (L1714W i).toQ := rad2W_le _

theorem L1714W_nonneg : ∀ i, 0 ≤ (L1714Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1714Wq i).toQ := by fin_cases i <;> norm_num [L1714Wq, QR.toQ]
  exact h

theorem L1714Shape : L1714Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1714Hlo : ∀ i, ((L1714Lo i).toQ : ℝ) ≤ ((L1714Cq i).toQ : ℝ) := by
  intro i
  have h : (L1714Lo i).toQ ≤ (L1714Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1714Hhi : ∀ i, ((L1714Cq i).toQ : ℝ) ≤ ((L1714Hi i).toQ : ℝ) := by
  intro i
  have h : (L1714Cq i).toQ ≤ (L1714Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1714Hwlo : ∀ i, ((L1714Cq i).toQ : ℝ) - ((L1714Lo i).toQ : ℝ) ≤ ((L1714Wq i).toQ : ℝ) := by
  intro i
  have h : (L1714Cq i).toQ - (L1714Lo i).toQ ≤ (L1714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1714Hwhi : ∀ i, ((L1714Hi i).toQ : ℝ) - ((L1714Cq i).toQ : ℝ) ≤ ((L1714Wq i).toQ : ℝ) := by
  intro i
  have h : (L1714Hi i).toQ - (L1714Cq i).toQ ≤ (L1714Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1714Ctx : NLCtx L1714Cert :=
  mkCtx L1714Cert L1714Hlo L1714Hhi L1714Hwlo L1714Hwhi

/-- **The packed terminal accepts `L1714`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1714Term : pCheckTerm L1714W L1714Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1714TermPos : ∀ x ∈ L1714Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1714Ctx) L1714W_le L1714W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1714Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1714Shape pshapes_len)
    L1714Shape hpos hfoldPS L1714Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1714Bank {x : Fin 6 → ℝ} (hx : x ∈ L1714Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1714TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1715 -/

def L1715Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1715Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1715Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1715Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1715Cert : NLICert6 := mkRad2Cert L1715Lo L1715Hi L1715Cq L1715Wq

def L1715W : Fin 6 → PInt := rad2W L1715Cert

theorem L1715W_le : ∀ i, (L1715Cert.wq i).toQ ≤ (L1715W i).toQ := rad2W_le _

theorem L1715W_nonneg : ∀ i, 0 ≤ (L1715Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1715Wq i).toQ := by fin_cases i <;> norm_num [L1715Wq, QR.toQ]
  exact h

theorem L1715Shape : L1715Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1715Hlo : ∀ i, ((L1715Lo i).toQ : ℝ) ≤ ((L1715Cq i).toQ : ℝ) := by
  intro i
  have h : (L1715Lo i).toQ ≤ (L1715Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1715Hhi : ∀ i, ((L1715Cq i).toQ : ℝ) ≤ ((L1715Hi i).toQ : ℝ) := by
  intro i
  have h : (L1715Cq i).toQ ≤ (L1715Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1715Hwlo : ∀ i, ((L1715Cq i).toQ : ℝ) - ((L1715Lo i).toQ : ℝ) ≤ ((L1715Wq i).toQ : ℝ) := by
  intro i
  have h : (L1715Cq i).toQ - (L1715Lo i).toQ ≤ (L1715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1715Hwhi : ∀ i, ((L1715Hi i).toQ : ℝ) - ((L1715Cq i).toQ : ℝ) ≤ ((L1715Wq i).toQ : ℝ) := by
  intro i
  have h : (L1715Hi i).toQ - (L1715Cq i).toQ ≤ (L1715Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1715Ctx : NLCtx L1715Cert :=
  mkCtx L1715Cert L1715Hlo L1715Hhi L1715Hwlo L1715Hwhi

/-- **The packed terminal accepts `L1715`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1715Term : pCheckTerm L1715W L1715Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1715TermPos : ∀ x ∈ L1715Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1715Ctx) L1715W_le L1715W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1715Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1715Shape pshapes_len)
    L1715Shape hpos hfoldPS L1715Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1715Bank {x : Fin 6 → ℝ} (hx : x ∈ L1715Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1715TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1716 -/

def L1716Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1716Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1716Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1716Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1716Cert : NLICert6 := mkRad2Cert L1716Lo L1716Hi L1716Cq L1716Wq

def L1716W : Fin 6 → PInt := rad2W L1716Cert

theorem L1716W_le : ∀ i, (L1716Cert.wq i).toQ ≤ (L1716W i).toQ := rad2W_le _

theorem L1716W_nonneg : ∀ i, 0 ≤ (L1716Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1716Wq i).toQ := by fin_cases i <;> norm_num [L1716Wq, QR.toQ]
  exact h

theorem L1716Shape : L1716Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1716Hlo : ∀ i, ((L1716Lo i).toQ : ℝ) ≤ ((L1716Cq i).toQ : ℝ) := by
  intro i
  have h : (L1716Lo i).toQ ≤ (L1716Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1716Hhi : ∀ i, ((L1716Cq i).toQ : ℝ) ≤ ((L1716Hi i).toQ : ℝ) := by
  intro i
  have h : (L1716Cq i).toQ ≤ (L1716Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1716Hwlo : ∀ i, ((L1716Cq i).toQ : ℝ) - ((L1716Lo i).toQ : ℝ) ≤ ((L1716Wq i).toQ : ℝ) := by
  intro i
  have h : (L1716Cq i).toQ - (L1716Lo i).toQ ≤ (L1716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1716Hwhi : ∀ i, ((L1716Hi i).toQ : ℝ) - ((L1716Cq i).toQ : ℝ) ≤ ((L1716Wq i).toQ : ℝ) := by
  intro i
  have h : (L1716Hi i).toQ - (L1716Cq i).toQ ≤ (L1716Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1716Ctx : NLCtx L1716Cert :=
  mkCtx L1716Cert L1716Hlo L1716Hhi L1716Hwlo L1716Hwhi

/-- **The packed terminal accepts `L1716`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1716Term : pCheckTerm L1716W L1716Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1716TermPos : ∀ x ∈ L1716Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1716Ctx) L1716W_le L1716W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1716Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1716Shape pshapes_len)
    L1716Shape hpos hfoldPS L1716Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1716Bank {x : Fin 6 → ℝ} (hx : x ∈ L1716Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1716TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1717 -/

def L1717Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1717Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1717Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1717Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1717Cert : NLICert6 := mkRad2Cert L1717Lo L1717Hi L1717Cq L1717Wq

def L1717W : Fin 6 → PInt := rad2W L1717Cert

theorem L1717W_le : ∀ i, (L1717Cert.wq i).toQ ≤ (L1717W i).toQ := rad2W_le _

theorem L1717W_nonneg : ∀ i, 0 ≤ (L1717Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1717Wq i).toQ := by fin_cases i <;> norm_num [L1717Wq, QR.toQ]
  exact h

theorem L1717Shape : L1717Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1717Hlo : ∀ i, ((L1717Lo i).toQ : ℝ) ≤ ((L1717Cq i).toQ : ℝ) := by
  intro i
  have h : (L1717Lo i).toQ ≤ (L1717Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1717Hhi : ∀ i, ((L1717Cq i).toQ : ℝ) ≤ ((L1717Hi i).toQ : ℝ) := by
  intro i
  have h : (L1717Cq i).toQ ≤ (L1717Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1717Hwlo : ∀ i, ((L1717Cq i).toQ : ℝ) - ((L1717Lo i).toQ : ℝ) ≤ ((L1717Wq i).toQ : ℝ) := by
  intro i
  have h : (L1717Cq i).toQ - (L1717Lo i).toQ ≤ (L1717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1717Hwhi : ∀ i, ((L1717Hi i).toQ : ℝ) - ((L1717Cq i).toQ : ℝ) ≤ ((L1717Wq i).toQ : ℝ) := by
  intro i
  have h : (L1717Hi i).toQ - (L1717Cq i).toQ ≤ (L1717Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1717Ctx : NLCtx L1717Cert :=
  mkCtx L1717Cert L1717Hlo L1717Hhi L1717Hwlo L1717Hwhi

/-- **The packed terminal accepts `L1717`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1717Term : pCheckTerm L1717W L1717Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1717TermPos : ∀ x ∈ L1717Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1717Ctx) L1717W_le L1717W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1717Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1717Shape pshapes_len)
    L1717Shape hpos hfoldPS L1717Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1717Bank {x : Fin 6 → ℝ} (hx : x ∈ L1717Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1717TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1718 -/

def L1718Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1718Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1718Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1718Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1718Cert : NLICert6 := mkRad2Cert L1718Lo L1718Hi L1718Cq L1718Wq

def L1718W : Fin 6 → PInt := rad2W L1718Cert

theorem L1718W_le : ∀ i, (L1718Cert.wq i).toQ ≤ (L1718W i).toQ := rad2W_le _

theorem L1718W_nonneg : ∀ i, 0 ≤ (L1718Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1718Wq i).toQ := by fin_cases i <;> norm_num [L1718Wq, QR.toQ]
  exact h

theorem L1718Shape : L1718Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1718Hlo : ∀ i, ((L1718Lo i).toQ : ℝ) ≤ ((L1718Cq i).toQ : ℝ) := by
  intro i
  have h : (L1718Lo i).toQ ≤ (L1718Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1718Hhi : ∀ i, ((L1718Cq i).toQ : ℝ) ≤ ((L1718Hi i).toQ : ℝ) := by
  intro i
  have h : (L1718Cq i).toQ ≤ (L1718Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1718Hwlo : ∀ i, ((L1718Cq i).toQ : ℝ) - ((L1718Lo i).toQ : ℝ) ≤ ((L1718Wq i).toQ : ℝ) := by
  intro i
  have h : (L1718Cq i).toQ - (L1718Lo i).toQ ≤ (L1718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1718Hwhi : ∀ i, ((L1718Hi i).toQ : ℝ) - ((L1718Cq i).toQ : ℝ) ≤ ((L1718Wq i).toQ : ℝ) := by
  intro i
  have h : (L1718Hi i).toQ - (L1718Cq i).toQ ≤ (L1718Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1718Ctx : NLCtx L1718Cert :=
  mkCtx L1718Cert L1718Hlo L1718Hhi L1718Hwlo L1718Hwhi

/-- **The packed terminal accepts `L1718`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1718Term : pCheckTerm L1718W L1718Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1718TermPos : ∀ x ∈ L1718Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1718Ctx) L1718W_le L1718W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1718Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1718Shape pshapes_len)
    L1718Shape hpos hfoldPS L1718Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1718Bank {x : Fin 6 → ℝ} (hx : x ∈ L1718Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1718TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1719 -/

def L1719Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1719Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1719Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1719Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1719Cert : NLICert6 := mkRad2Cert L1719Lo L1719Hi L1719Cq L1719Wq

def L1719W : Fin 6 → PInt := rad2W L1719Cert

theorem L1719W_le : ∀ i, (L1719Cert.wq i).toQ ≤ (L1719W i).toQ := rad2W_le _

theorem L1719W_nonneg : ∀ i, 0 ≤ (L1719Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1719Wq i).toQ := by fin_cases i <;> norm_num [L1719Wq, QR.toQ]
  exact h

theorem L1719Shape : L1719Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1719Hlo : ∀ i, ((L1719Lo i).toQ : ℝ) ≤ ((L1719Cq i).toQ : ℝ) := by
  intro i
  have h : (L1719Lo i).toQ ≤ (L1719Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1719Hhi : ∀ i, ((L1719Cq i).toQ : ℝ) ≤ ((L1719Hi i).toQ : ℝ) := by
  intro i
  have h : (L1719Cq i).toQ ≤ (L1719Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1719Hwlo : ∀ i, ((L1719Cq i).toQ : ℝ) - ((L1719Lo i).toQ : ℝ) ≤ ((L1719Wq i).toQ : ℝ) := by
  intro i
  have h : (L1719Cq i).toQ - (L1719Lo i).toQ ≤ (L1719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1719Hwhi : ∀ i, ((L1719Hi i).toQ : ℝ) - ((L1719Cq i).toQ : ℝ) ≤ ((L1719Wq i).toQ : ℝ) := by
  intro i
  have h : (L1719Hi i).toQ - (L1719Cq i).toQ ≤ (L1719Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1719Ctx : NLCtx L1719Cert :=
  mkCtx L1719Cert L1719Hlo L1719Hhi L1719Hwlo L1719Hwhi

/-- **The packed terminal accepts `L1719`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1719Term : pCheckTerm L1719W L1719Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1719TermPos : ∀ x ∈ L1719Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1719Ctx) L1719W_le L1719W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1719Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1719Shape pshapes_len)
    L1719Shape hpos hfoldPS L1719Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1719Bank {x : Fin 6 → ℝ} (hx : x ∈ L1719Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1719TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1720 -/

def L1720Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1720Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1720Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1720Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1720Cert : NLICert6 := mkRad2Cert L1720Lo L1720Hi L1720Cq L1720Wq

def L1720W : Fin 6 → PInt := rad2W L1720Cert

theorem L1720W_le : ∀ i, (L1720Cert.wq i).toQ ≤ (L1720W i).toQ := rad2W_le _

theorem L1720W_nonneg : ∀ i, 0 ≤ (L1720Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1720Wq i).toQ := by fin_cases i <;> norm_num [L1720Wq, QR.toQ]
  exact h

theorem L1720Shape : L1720Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1720Hlo : ∀ i, ((L1720Lo i).toQ : ℝ) ≤ ((L1720Cq i).toQ : ℝ) := by
  intro i
  have h : (L1720Lo i).toQ ≤ (L1720Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1720Hhi : ∀ i, ((L1720Cq i).toQ : ℝ) ≤ ((L1720Hi i).toQ : ℝ) := by
  intro i
  have h : (L1720Cq i).toQ ≤ (L1720Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1720Hwlo : ∀ i, ((L1720Cq i).toQ : ℝ) - ((L1720Lo i).toQ : ℝ) ≤ ((L1720Wq i).toQ : ℝ) := by
  intro i
  have h : (L1720Cq i).toQ - (L1720Lo i).toQ ≤ (L1720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1720Hwhi : ∀ i, ((L1720Hi i).toQ : ℝ) - ((L1720Cq i).toQ : ℝ) ≤ ((L1720Wq i).toQ : ℝ) := by
  intro i
  have h : (L1720Hi i).toQ - (L1720Cq i).toQ ≤ (L1720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1720Ctx : NLCtx L1720Cert :=
  mkCtx L1720Cert L1720Hlo L1720Hhi L1720Hwlo L1720Hwhi

/-- **The packed terminal accepts `L1720`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1720Term : pCheckTerm L1720W L1720Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1720TermPos : ∀ x ∈ L1720Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1720Ctx) L1720W_le L1720W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1720Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1720Shape pshapes_len)
    L1720Shape hpos hfoldPS L1720Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1720Bank {x : Fin 6 → ℝ} (hx : x ∈ L1720Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1720TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1721 -/

def L1721Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1721Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1721Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1721Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1721Cert : NLICert6 := mkRad2Cert L1721Lo L1721Hi L1721Cq L1721Wq

def L1721W : Fin 6 → PInt := rad2W L1721Cert

theorem L1721W_le : ∀ i, (L1721Cert.wq i).toQ ≤ (L1721W i).toQ := rad2W_le _

theorem L1721W_nonneg : ∀ i, 0 ≤ (L1721Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1721Wq i).toQ := by fin_cases i <;> norm_num [L1721Wq, QR.toQ]
  exact h

theorem L1721Shape : L1721Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1721Hlo : ∀ i, ((L1721Lo i).toQ : ℝ) ≤ ((L1721Cq i).toQ : ℝ) := by
  intro i
  have h : (L1721Lo i).toQ ≤ (L1721Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1721Hhi : ∀ i, ((L1721Cq i).toQ : ℝ) ≤ ((L1721Hi i).toQ : ℝ) := by
  intro i
  have h : (L1721Cq i).toQ ≤ (L1721Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1721Hwlo : ∀ i, ((L1721Cq i).toQ : ℝ) - ((L1721Lo i).toQ : ℝ) ≤ ((L1721Wq i).toQ : ℝ) := by
  intro i
  have h : (L1721Cq i).toQ - (L1721Lo i).toQ ≤ (L1721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1721Hwhi : ∀ i, ((L1721Hi i).toQ : ℝ) - ((L1721Cq i).toQ : ℝ) ≤ ((L1721Wq i).toQ : ℝ) := by
  intro i
  have h : (L1721Hi i).toQ - (L1721Cq i).toQ ≤ (L1721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1721Ctx : NLCtx L1721Cert :=
  mkCtx L1721Cert L1721Hlo L1721Hhi L1721Hwlo L1721Hwhi

/-- **The packed terminal accepts `L1721`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1721Term : pCheckTerm L1721W L1721Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1721TermPos : ∀ x ∈ L1721Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1721Ctx) L1721W_le L1721W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1721Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1721Shape pshapes_len)
    L1721Shape hpos hfoldPS L1721Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1721Bank {x : Fin 6 → ℝ} (hx : x ∈ L1721Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1721TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1722 -/

def L1722Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1722Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1722Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1722Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1722Cert : NLICert6 := mkRad2Cert L1722Lo L1722Hi L1722Cq L1722Wq

def L1722W : Fin 6 → PInt := rad2W L1722Cert

theorem L1722W_le : ∀ i, (L1722Cert.wq i).toQ ≤ (L1722W i).toQ := rad2W_le _

theorem L1722W_nonneg : ∀ i, 0 ≤ (L1722Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1722Wq i).toQ := by fin_cases i <;> norm_num [L1722Wq, QR.toQ]
  exact h

theorem L1722Shape : L1722Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1722Hlo : ∀ i, ((L1722Lo i).toQ : ℝ) ≤ ((L1722Cq i).toQ : ℝ) := by
  intro i
  have h : (L1722Lo i).toQ ≤ (L1722Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1722Hhi : ∀ i, ((L1722Cq i).toQ : ℝ) ≤ ((L1722Hi i).toQ : ℝ) := by
  intro i
  have h : (L1722Cq i).toQ ≤ (L1722Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1722Hwlo : ∀ i, ((L1722Cq i).toQ : ℝ) - ((L1722Lo i).toQ : ℝ) ≤ ((L1722Wq i).toQ : ℝ) := by
  intro i
  have h : (L1722Cq i).toQ - (L1722Lo i).toQ ≤ (L1722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1722Hwhi : ∀ i, ((L1722Hi i).toQ : ℝ) - ((L1722Cq i).toQ : ℝ) ≤ ((L1722Wq i).toQ : ℝ) := by
  intro i
  have h : (L1722Hi i).toQ - (L1722Cq i).toQ ≤ (L1722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1722Ctx : NLCtx L1722Cert :=
  mkCtx L1722Cert L1722Hlo L1722Hhi L1722Hwlo L1722Hwhi

/-- **The packed terminal accepts `L1722`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1722Term : pCheckTerm L1722W L1722Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1722TermPos : ∀ x ∈ L1722Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1722Ctx) L1722W_le L1722W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1722Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1722Shape pshapes_len)
    L1722Shape hpos hfoldPS L1722Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1722Bank {x : Fin 6 → ℝ} (hx : x ∈ L1722Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1722TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1723 -/

def L1723Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1723Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1723Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1723Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1723Cert : NLICert6 := mkRad2Cert L1723Lo L1723Hi L1723Cq L1723Wq

def L1723W : Fin 6 → PInt := rad2W L1723Cert

theorem L1723W_le : ∀ i, (L1723Cert.wq i).toQ ≤ (L1723W i).toQ := rad2W_le _

theorem L1723W_nonneg : ∀ i, 0 ≤ (L1723Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1723Wq i).toQ := by fin_cases i <;> norm_num [L1723Wq, QR.toQ]
  exact h

theorem L1723Shape : L1723Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1723Hlo : ∀ i, ((L1723Lo i).toQ : ℝ) ≤ ((L1723Cq i).toQ : ℝ) := by
  intro i
  have h : (L1723Lo i).toQ ≤ (L1723Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1723Hhi : ∀ i, ((L1723Cq i).toQ : ℝ) ≤ ((L1723Hi i).toQ : ℝ) := by
  intro i
  have h : (L1723Cq i).toQ ≤ (L1723Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1723Hwlo : ∀ i, ((L1723Cq i).toQ : ℝ) - ((L1723Lo i).toQ : ℝ) ≤ ((L1723Wq i).toQ : ℝ) := by
  intro i
  have h : (L1723Cq i).toQ - (L1723Lo i).toQ ≤ (L1723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1723Hwhi : ∀ i, ((L1723Hi i).toQ : ℝ) - ((L1723Cq i).toQ : ℝ) ≤ ((L1723Wq i).toQ : ℝ) := by
  intro i
  have h : (L1723Hi i).toQ - (L1723Cq i).toQ ≤ (L1723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1723Ctx : NLCtx L1723Cert :=
  mkCtx L1723Cert L1723Hlo L1723Hhi L1723Hwlo L1723Hwhi

/-- **The packed terminal accepts `L1723`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1723Term : pCheckTerm L1723W L1723Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1723TermPos : ∀ x ∈ L1723Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1723Ctx) L1723W_le L1723W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1723Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1723Shape pshapes_len)
    L1723Shape hpos hfoldPS L1723Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1723Bank {x : Fin 6 → ℝ} (hx : x ∈ L1723Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1723TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1724 -/

def L1724Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1724Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1724Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1724Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1724Cert : NLICert6 := mkRad2Cert L1724Lo L1724Hi L1724Cq L1724Wq

def L1724W : Fin 6 → PInt := rad2W L1724Cert

theorem L1724W_le : ∀ i, (L1724Cert.wq i).toQ ≤ (L1724W i).toQ := rad2W_le _

theorem L1724W_nonneg : ∀ i, 0 ≤ (L1724Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1724Wq i).toQ := by fin_cases i <;> norm_num [L1724Wq, QR.toQ]
  exact h

theorem L1724Shape : L1724Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1724Hlo : ∀ i, ((L1724Lo i).toQ : ℝ) ≤ ((L1724Cq i).toQ : ℝ) := by
  intro i
  have h : (L1724Lo i).toQ ≤ (L1724Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1724Hhi : ∀ i, ((L1724Cq i).toQ : ℝ) ≤ ((L1724Hi i).toQ : ℝ) := by
  intro i
  have h : (L1724Cq i).toQ ≤ (L1724Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1724Hwlo : ∀ i, ((L1724Cq i).toQ : ℝ) - ((L1724Lo i).toQ : ℝ) ≤ ((L1724Wq i).toQ : ℝ) := by
  intro i
  have h : (L1724Cq i).toQ - (L1724Lo i).toQ ≤ (L1724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1724Hwhi : ∀ i, ((L1724Hi i).toQ : ℝ) - ((L1724Cq i).toQ : ℝ) ≤ ((L1724Wq i).toQ : ℝ) := by
  intro i
  have h : (L1724Hi i).toQ - (L1724Cq i).toQ ≤ (L1724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1724Ctx : NLCtx L1724Cert :=
  mkCtx L1724Cert L1724Hlo L1724Hhi L1724Hwlo L1724Hwhi

/-- **The packed terminal accepts `L1724`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1724Term : pCheckTerm L1724W L1724Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1724TermPos : ∀ x ∈ L1724Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1724Ctx) L1724W_le L1724W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1724Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1724Shape pshapes_len)
    L1724Shape hpos hfoldPS L1724Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1724Bank {x : Fin 6 → ℝ} (hx : x ∈ L1724Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1724TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1725 -/

def L1725Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1725Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1725Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(208691 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1725Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1725Cert : NLICert6 := mkRad2Cert L1725Lo L1725Hi L1725Cq L1725Wq

def L1725W : Fin 6 → PInt := rad2W L1725Cert

theorem L1725W_le : ∀ i, (L1725Cert.wq i).toQ ≤ (L1725W i).toQ := rad2W_le _

theorem L1725W_nonneg : ∀ i, 0 ≤ (L1725Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1725Wq i).toQ := by fin_cases i <;> norm_num [L1725Wq, QR.toQ]
  exact h

theorem L1725Shape : L1725Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1725Hlo : ∀ i, ((L1725Lo i).toQ : ℝ) ≤ ((L1725Cq i).toQ : ℝ) := by
  intro i
  have h : (L1725Lo i).toQ ≤ (L1725Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1725Hhi : ∀ i, ((L1725Cq i).toQ : ℝ) ≤ ((L1725Hi i).toQ : ℝ) := by
  intro i
  have h : (L1725Cq i).toQ ≤ (L1725Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1725Hwlo : ∀ i, ((L1725Cq i).toQ : ℝ) - ((L1725Lo i).toQ : ℝ) ≤ ((L1725Wq i).toQ : ℝ) := by
  intro i
  have h : (L1725Cq i).toQ - (L1725Lo i).toQ ≤ (L1725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1725Hwhi : ∀ i, ((L1725Hi i).toQ : ℝ) - ((L1725Cq i).toQ : ℝ) ≤ ((L1725Wq i).toQ : ℝ) := by
  intro i
  have h : (L1725Hi i).toQ - (L1725Cq i).toQ ≤ (L1725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1725Ctx : NLCtx L1725Cert :=
  mkCtx L1725Cert L1725Hlo L1725Hhi L1725Hwlo L1725Hwhi

/-- **The packed terminal accepts `L1725`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1725Term : pCheckTerm L1725W L1725Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1725TermPos : ∀ x ∈ L1725Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1725Ctx) L1725W_le L1725W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1725Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1725Shape pshapes_len)
    L1725Shape hpos hfoldPS L1725Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1725Bank {x : Fin 6 → ℝ} (hx : x ∈ L1725Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1725TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1726 -/

def L1726Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1726Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1726Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1726Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1726Cert : NLICert6 := mkRad2Cert L1726Lo L1726Hi L1726Cq L1726Wq

def L1726W : Fin 6 → PInt := rad2W L1726Cert

theorem L1726W_le : ∀ i, (L1726Cert.wq i).toQ ≤ (L1726W i).toQ := rad2W_le _

theorem L1726W_nonneg : ∀ i, 0 ≤ (L1726Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1726Wq i).toQ := by fin_cases i <;> norm_num [L1726Wq, QR.toQ]
  exact h

theorem L1726Shape : L1726Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1726Hlo : ∀ i, ((L1726Lo i).toQ : ℝ) ≤ ((L1726Cq i).toQ : ℝ) := by
  intro i
  have h : (L1726Lo i).toQ ≤ (L1726Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1726Hhi : ∀ i, ((L1726Cq i).toQ : ℝ) ≤ ((L1726Hi i).toQ : ℝ) := by
  intro i
  have h : (L1726Cq i).toQ ≤ (L1726Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1726Hwlo : ∀ i, ((L1726Cq i).toQ : ℝ) - ((L1726Lo i).toQ : ℝ) ≤ ((L1726Wq i).toQ : ℝ) := by
  intro i
  have h : (L1726Cq i).toQ - (L1726Lo i).toQ ≤ (L1726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1726Hwhi : ∀ i, ((L1726Hi i).toQ : ℝ) - ((L1726Cq i).toQ : ℝ) ≤ ((L1726Wq i).toQ : ℝ) := by
  intro i
  have h : (L1726Hi i).toQ - (L1726Cq i).toQ ≤ (L1726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1726Ctx : NLCtx L1726Cert :=
  mkCtx L1726Cert L1726Hlo L1726Hhi L1726Hwlo L1726Hwhi

/-- **The packed terminal accepts `L1726`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1726Term : pCheckTerm L1726W L1726Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1726TermPos : ∀ x ∈ L1726Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1726Ctx) L1726W_le L1726W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1726Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1726Shape pshapes_len)
    L1726Shape hpos hfoldPS L1726Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1726Bank {x : Fin 6 → ℝ} (hx : x ∈ L1726Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1726TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1727 -/

def L1727Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(2 : Int), 0⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1727Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(102897 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1727Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(202897 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1727Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1727Cert : NLICert6 := mkRad2Cert L1727Lo L1727Hi L1727Cq L1727Wq

def L1727W : Fin 6 → PInt := rad2W L1727Cert

theorem L1727W_le : ∀ i, (L1727Cert.wq i).toQ ≤ (L1727W i).toQ := rad2W_le _

theorem L1727W_nonneg : ∀ i, 0 ≤ (L1727Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1727Wq i).toQ := by fin_cases i <;> norm_num [L1727Wq, QR.toQ]
  exact h

theorem L1727Shape : L1727Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1727Hlo : ∀ i, ((L1727Lo i).toQ : ℝ) ≤ ((L1727Cq i).toQ : ℝ) := by
  intro i
  have h : (L1727Lo i).toQ ≤ (L1727Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1727Hhi : ∀ i, ((L1727Cq i).toQ : ℝ) ≤ ((L1727Hi i).toQ : ℝ) := by
  intro i
  have h : (L1727Cq i).toQ ≤ (L1727Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1727Hwlo : ∀ i, ((L1727Cq i).toQ : ℝ) - ((L1727Lo i).toQ : ℝ) ≤ ((L1727Wq i).toQ : ℝ) := by
  intro i
  have h : (L1727Cq i).toQ - (L1727Lo i).toQ ≤ (L1727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1727Hwhi : ∀ i, ((L1727Hi i).toQ : ℝ) - ((L1727Cq i).toQ : ℝ) ≤ ((L1727Wq i).toQ : ℝ) := by
  intro i
  have h : (L1727Hi i).toQ - (L1727Cq i).toQ ≤ (L1727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1727Ctx : NLCtx L1727Cert :=
  mkCtx L1727Cert L1727Hlo L1727Hhi L1727Hwlo L1727Hwhi

/-- **The packed terminal accepts `L1727`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1727Term : pCheckTerm L1727W L1727Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1727TermPos : ∀ x ∈ L1727Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1727Ctx) L1727W_le L1727W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1727Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1727Shape pshapes_len)
    L1727Shape hpos hfoldPS L1727Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1727Bank {x : Fin 6 → ℝ} (hx : x ∈ L1727Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1727TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
