/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_133 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2128 -/

def L2128Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2128Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2128Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2128Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2128Cert : NLICert6 := mkRad2Cert L2128Lo L2128Hi L2128Cq L2128Wq

def L2128W : Fin 6 → PInt := rad2W L2128Cert

theorem L2128W_le : ∀ i, (L2128Cert.wq i).toQ ≤ (L2128W i).toQ := rad2W_le _

theorem L2128W_nonneg : ∀ i, 0 ≤ (L2128Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2128Wq i).toQ := by fin_cases i <;> norm_num [L2128Wq, QR.toQ]
  exact h

theorem L2128Shape : L2128Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2128Hlo : ∀ i, ((L2128Lo i).toQ : ℝ) ≤ ((L2128Cq i).toQ : ℝ) := by
  intro i
  have h : (L2128Lo i).toQ ≤ (L2128Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2128Hhi : ∀ i, ((L2128Cq i).toQ : ℝ) ≤ ((L2128Hi i).toQ : ℝ) := by
  intro i
  have h : (L2128Cq i).toQ ≤ (L2128Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2128Hwlo : ∀ i, ((L2128Cq i).toQ : ℝ) - ((L2128Lo i).toQ : ℝ) ≤ ((L2128Wq i).toQ : ℝ) := by
  intro i
  have h : (L2128Cq i).toQ - (L2128Lo i).toQ ≤ (L2128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2128Hwhi : ∀ i, ((L2128Hi i).toQ : ℝ) - ((L2128Cq i).toQ : ℝ) ≤ ((L2128Wq i).toQ : ℝ) := by
  intro i
  have h : (L2128Hi i).toQ - (L2128Cq i).toQ ≤ (L2128Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2128Ctx : NLCtx L2128Cert :=
  mkCtx L2128Cert L2128Hlo L2128Hhi L2128Hwlo L2128Hwhi

/-- **The packed terminal accepts `L2128`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2128Term : pCheckTerm L2128W L2128Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2128TermPos : ∀ x ∈ L2128Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2128Ctx) L2128W_le L2128W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2128Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2128Shape pshapes_len)
    L2128Shape hpos hfoldPS L2128Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2128Bank {x : Fin 6 → ℝ} (hx : x ∈ L2128Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2128TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2129 -/

def L2129Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2129Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2129Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2129Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2129Cert : NLICert6 := mkRad2Cert L2129Lo L2129Hi L2129Cq L2129Wq

def L2129W : Fin 6 → PInt := rad2W L2129Cert

theorem L2129W_le : ∀ i, (L2129Cert.wq i).toQ ≤ (L2129W i).toQ := rad2W_le _

theorem L2129W_nonneg : ∀ i, 0 ≤ (L2129Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2129Wq i).toQ := by fin_cases i <;> norm_num [L2129Wq, QR.toQ]
  exact h

theorem L2129Shape : L2129Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2129Hlo : ∀ i, ((L2129Lo i).toQ : ℝ) ≤ ((L2129Cq i).toQ : ℝ) := by
  intro i
  have h : (L2129Lo i).toQ ≤ (L2129Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2129Hhi : ∀ i, ((L2129Cq i).toQ : ℝ) ≤ ((L2129Hi i).toQ : ℝ) := by
  intro i
  have h : (L2129Cq i).toQ ≤ (L2129Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2129Hwlo : ∀ i, ((L2129Cq i).toQ : ℝ) - ((L2129Lo i).toQ : ℝ) ≤ ((L2129Wq i).toQ : ℝ) := by
  intro i
  have h : (L2129Cq i).toQ - (L2129Lo i).toQ ≤ (L2129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2129Hwhi : ∀ i, ((L2129Hi i).toQ : ℝ) - ((L2129Cq i).toQ : ℝ) ≤ ((L2129Wq i).toQ : ℝ) := by
  intro i
  have h : (L2129Hi i).toQ - (L2129Cq i).toQ ≤ (L2129Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2129Ctx : NLCtx L2129Cert :=
  mkCtx L2129Cert L2129Hlo L2129Hhi L2129Hwlo L2129Hwhi

/-- **The packed terminal accepts `L2129`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2129Term : pCheckTerm L2129W L2129Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2129TermPos : ∀ x ∈ L2129Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2129Ctx) L2129W_le L2129W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2129Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2129Shape pshapes_len)
    L2129Shape hpos hfoldPS L2129Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2129Bank {x : Fin 6 → ℝ} (hx : x ∈ L2129Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2129TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2130 -/

def L2130Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2130Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2130Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2130Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2130Cert : NLICert6 := mkRad2Cert L2130Lo L2130Hi L2130Cq L2130Wq

def L2130W : Fin 6 → PInt := rad2W L2130Cert

theorem L2130W_le : ∀ i, (L2130Cert.wq i).toQ ≤ (L2130W i).toQ := rad2W_le _

theorem L2130W_nonneg : ∀ i, 0 ≤ (L2130Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2130Wq i).toQ := by fin_cases i <;> norm_num [L2130Wq, QR.toQ]
  exact h

theorem L2130Shape : L2130Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2130Hlo : ∀ i, ((L2130Lo i).toQ : ℝ) ≤ ((L2130Cq i).toQ : ℝ) := by
  intro i
  have h : (L2130Lo i).toQ ≤ (L2130Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2130Hhi : ∀ i, ((L2130Cq i).toQ : ℝ) ≤ ((L2130Hi i).toQ : ℝ) := by
  intro i
  have h : (L2130Cq i).toQ ≤ (L2130Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2130Hwlo : ∀ i, ((L2130Cq i).toQ : ℝ) - ((L2130Lo i).toQ : ℝ) ≤ ((L2130Wq i).toQ : ℝ) := by
  intro i
  have h : (L2130Cq i).toQ - (L2130Lo i).toQ ≤ (L2130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2130Hwhi : ∀ i, ((L2130Hi i).toQ : ℝ) - ((L2130Cq i).toQ : ℝ) ≤ ((L2130Wq i).toQ : ℝ) := by
  intro i
  have h : (L2130Hi i).toQ - (L2130Cq i).toQ ≤ (L2130Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2130Ctx : NLCtx L2130Cert :=
  mkCtx L2130Cert L2130Hlo L2130Hhi L2130Hwlo L2130Hwhi

/-- **The packed terminal accepts `L2130`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2130Term : pCheckTerm L2130W L2130Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2130TermPos : ∀ x ∈ L2130Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2130Ctx) L2130W_le L2130W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2130Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2130Shape pshapes_len)
    L2130Shape hpos hfoldPS L2130Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2130Bank {x : Fin 6 → ℝ} (hx : x ∈ L2130Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2130TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2131 -/

def L2131Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2131Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2131Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2131Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2131Cert : NLICert6 := mkRad2Cert L2131Lo L2131Hi L2131Cq L2131Wq

def L2131W : Fin 6 → PInt := rad2W L2131Cert

theorem L2131W_le : ∀ i, (L2131Cert.wq i).toQ ≤ (L2131W i).toQ := rad2W_le _

theorem L2131W_nonneg : ∀ i, 0 ≤ (L2131Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2131Wq i).toQ := by fin_cases i <;> norm_num [L2131Wq, QR.toQ]
  exact h

theorem L2131Shape : L2131Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2131Hlo : ∀ i, ((L2131Lo i).toQ : ℝ) ≤ ((L2131Cq i).toQ : ℝ) := by
  intro i
  have h : (L2131Lo i).toQ ≤ (L2131Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2131Hhi : ∀ i, ((L2131Cq i).toQ : ℝ) ≤ ((L2131Hi i).toQ : ℝ) := by
  intro i
  have h : (L2131Cq i).toQ ≤ (L2131Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2131Hwlo : ∀ i, ((L2131Cq i).toQ : ℝ) - ((L2131Lo i).toQ : ℝ) ≤ ((L2131Wq i).toQ : ℝ) := by
  intro i
  have h : (L2131Cq i).toQ - (L2131Lo i).toQ ≤ (L2131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2131Hwhi : ∀ i, ((L2131Hi i).toQ : ℝ) - ((L2131Cq i).toQ : ℝ) ≤ ((L2131Wq i).toQ : ℝ) := by
  intro i
  have h : (L2131Hi i).toQ - (L2131Cq i).toQ ≤ (L2131Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2131Ctx : NLCtx L2131Cert :=
  mkCtx L2131Cert L2131Hlo L2131Hhi L2131Hwlo L2131Hwhi

/-- **The packed terminal accepts `L2131`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2131Term : pCheckTerm L2131W L2131Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2131TermPos : ∀ x ∈ L2131Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2131Ctx) L2131W_le L2131W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2131Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2131Shape pshapes_len)
    L2131Shape hpos hfoldPS L2131Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2131Bank {x : Fin 6 → ℝ} (hx : x ∈ L2131Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2131TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2132 -/

def L2132Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2132Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2132Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2132Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2132Cert : NLICert6 := mkRad2Cert L2132Lo L2132Hi L2132Cq L2132Wq

def L2132W : Fin 6 → PInt := rad2W L2132Cert

theorem L2132W_le : ∀ i, (L2132Cert.wq i).toQ ≤ (L2132W i).toQ := rad2W_le _

theorem L2132W_nonneg : ∀ i, 0 ≤ (L2132Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2132Wq i).toQ := by fin_cases i <;> norm_num [L2132Wq, QR.toQ]
  exact h

theorem L2132Shape : L2132Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2132Hlo : ∀ i, ((L2132Lo i).toQ : ℝ) ≤ ((L2132Cq i).toQ : ℝ) := by
  intro i
  have h : (L2132Lo i).toQ ≤ (L2132Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2132Hhi : ∀ i, ((L2132Cq i).toQ : ℝ) ≤ ((L2132Hi i).toQ : ℝ) := by
  intro i
  have h : (L2132Cq i).toQ ≤ (L2132Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2132Hwlo : ∀ i, ((L2132Cq i).toQ : ℝ) - ((L2132Lo i).toQ : ℝ) ≤ ((L2132Wq i).toQ : ℝ) := by
  intro i
  have h : (L2132Cq i).toQ - (L2132Lo i).toQ ≤ (L2132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2132Hwhi : ∀ i, ((L2132Hi i).toQ : ℝ) - ((L2132Cq i).toQ : ℝ) ≤ ((L2132Wq i).toQ : ℝ) := by
  intro i
  have h : (L2132Hi i).toQ - (L2132Cq i).toQ ≤ (L2132Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2132Ctx : NLCtx L2132Cert :=
  mkCtx L2132Cert L2132Hlo L2132Hhi L2132Hwlo L2132Hwhi

/-- **The packed terminal accepts `L2132`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2132Term : pCheckTerm L2132W L2132Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2132TermPos : ∀ x ∈ L2132Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2132Ctx) L2132W_le L2132W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2132Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2132Shape pshapes_len)
    L2132Shape hpos hfoldPS L2132Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2132Bank {x : Fin 6 → ℝ} (hx : x ∈ L2132Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2132TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2133 -/

def L2133Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2133Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(120279 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2133Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(237661 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2133Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2133Cert : NLICert6 := mkRad2Cert L2133Lo L2133Hi L2133Cq L2133Wq

def L2133W : Fin 6 → PInt := rad2W L2133Cert

theorem L2133W_le : ∀ i, (L2133Cert.wq i).toQ ≤ (L2133W i).toQ := rad2W_le _

theorem L2133W_nonneg : ∀ i, 0 ≤ (L2133Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2133Wq i).toQ := by fin_cases i <;> norm_num [L2133Wq, QR.toQ]
  exact h

theorem L2133Shape : L2133Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2133Hlo : ∀ i, ((L2133Lo i).toQ : ℝ) ≤ ((L2133Cq i).toQ : ℝ) := by
  intro i
  have h : (L2133Lo i).toQ ≤ (L2133Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2133Hhi : ∀ i, ((L2133Cq i).toQ : ℝ) ≤ ((L2133Hi i).toQ : ℝ) := by
  intro i
  have h : (L2133Cq i).toQ ≤ (L2133Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2133Hwlo : ∀ i, ((L2133Cq i).toQ : ℝ) - ((L2133Lo i).toQ : ℝ) ≤ ((L2133Wq i).toQ : ℝ) := by
  intro i
  have h : (L2133Cq i).toQ - (L2133Lo i).toQ ≤ (L2133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2133Hwhi : ∀ i, ((L2133Hi i).toQ : ℝ) - ((L2133Cq i).toQ : ℝ) ≤ ((L2133Wq i).toQ : ℝ) := by
  intro i
  have h : (L2133Hi i).toQ - (L2133Cq i).toQ ≤ (L2133Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2133Ctx : NLCtx L2133Cert :=
  mkCtx L2133Cert L2133Hlo L2133Hhi L2133Hwlo L2133Hwhi

/-- **The packed terminal accepts `L2133`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2133Term : pCheckTerm L2133W L2133Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2133TermPos : ∀ x ∈ L2133Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2133Ctx) L2133W_le L2133W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2133Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2133Shape pshapes_len)
    L2133Shape hpos hfoldPS L2133Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2133Bank {x : Fin 6 → ℝ} (hx : x ∈ L2133Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2133TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2134 -/

def L2134Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(120279 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2134Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2134Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(48691 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2134Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2134Cert : NLICert6 := mkRad2Cert L2134Lo L2134Hi L2134Cq L2134Wq

def L2134W : Fin 6 → PInt := rad2W L2134Cert

theorem L2134W_le : ∀ i, (L2134Cert.wq i).toQ ≤ (L2134W i).toQ := rad2W_le _

theorem L2134W_nonneg : ∀ i, 0 ≤ (L2134Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2134Wq i).toQ := by fin_cases i <;> norm_num [L2134Wq, QR.toQ]
  exact h

theorem L2134Shape : L2134Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2134Hlo : ∀ i, ((L2134Lo i).toQ : ℝ) ≤ ((L2134Cq i).toQ : ℝ) := by
  intro i
  have h : (L2134Lo i).toQ ≤ (L2134Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2134Hhi : ∀ i, ((L2134Cq i).toQ : ℝ) ≤ ((L2134Hi i).toQ : ℝ) := by
  intro i
  have h : (L2134Cq i).toQ ≤ (L2134Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2134Hwlo : ∀ i, ((L2134Cq i).toQ : ℝ) - ((L2134Lo i).toQ : ℝ) ≤ ((L2134Wq i).toQ : ℝ) := by
  intro i
  have h : (L2134Cq i).toQ - (L2134Lo i).toQ ≤ (L2134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2134Hwhi : ∀ i, ((L2134Hi i).toQ : ℝ) - ((L2134Cq i).toQ : ℝ) ≤ ((L2134Wq i).toQ : ℝ) := by
  intro i
  have h : (L2134Hi i).toQ - (L2134Cq i).toQ ≤ (L2134Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2134Ctx : NLCtx L2134Cert :=
  mkCtx L2134Cert L2134Hlo L2134Hhi L2134Hwlo L2134Hwhi

/-- **The packed terminal accepts `L2134`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2134Term : pCheckTerm L2134W L2134Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2134TermPos : ∀ x ∈ L2134Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2134Ctx) L2134W_le L2134W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2134Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2134Shape pshapes_len)
    L2134Shape hpos hfoldPS L2134Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2134Bank {x : Fin 6 → ℝ} (hx : x ∈ L2134Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2134TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2135 -/

def L2135Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2135Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2135Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2135Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2135Cert : NLICert6 := mkRad2Cert L2135Lo L2135Hi L2135Cq L2135Wq

def L2135W : Fin 6 → PInt := rad2W L2135Cert

theorem L2135W_le : ∀ i, (L2135Cert.wq i).toQ ≤ (L2135W i).toQ := rad2W_le _

theorem L2135W_nonneg : ∀ i, 0 ≤ (L2135Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2135Wq i).toQ := by fin_cases i <;> norm_num [L2135Wq, QR.toQ]
  exact h

theorem L2135Shape : L2135Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2135Hlo : ∀ i, ((L2135Lo i).toQ : ℝ) ≤ ((L2135Cq i).toQ : ℝ) := by
  intro i
  have h : (L2135Lo i).toQ ≤ (L2135Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2135Hhi : ∀ i, ((L2135Cq i).toQ : ℝ) ≤ ((L2135Hi i).toQ : ℝ) := by
  intro i
  have h : (L2135Cq i).toQ ≤ (L2135Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2135Hwlo : ∀ i, ((L2135Cq i).toQ : ℝ) - ((L2135Lo i).toQ : ℝ) ≤ ((L2135Wq i).toQ : ℝ) := by
  intro i
  have h : (L2135Cq i).toQ - (L2135Lo i).toQ ≤ (L2135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2135Hwhi : ∀ i, ((L2135Hi i).toQ : ℝ) - ((L2135Cq i).toQ : ℝ) ≤ ((L2135Wq i).toQ : ℝ) := by
  intro i
  have h : (L2135Hi i).toQ - (L2135Cq i).toQ ≤ (L2135Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2135Ctx : NLCtx L2135Cert :=
  mkCtx L2135Cert L2135Hlo L2135Hhi L2135Hwlo L2135Hwhi

/-- **The packed terminal accepts `L2135`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2135Term : pCheckTerm L2135W L2135Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2135TermPos : ∀ x ∈ L2135Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2135Ctx) L2135W_le L2135W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2135Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2135Shape pshapes_len)
    L2135Shape hpos hfoldPS L2135Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2135Bank {x : Fin 6 → ℝ} (hx : x ∈ L2135Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2135TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2136 -/

def L2136Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2136Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2136Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2136Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2136Cert : NLICert6 := mkRad2Cert L2136Lo L2136Hi L2136Cq L2136Wq

def L2136W : Fin 6 → PInt := rad2W L2136Cert

theorem L2136W_le : ∀ i, (L2136Cert.wq i).toQ ≤ (L2136W i).toQ := rad2W_le _

theorem L2136W_nonneg : ∀ i, 0 ≤ (L2136Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2136Wq i).toQ := by fin_cases i <;> norm_num [L2136Wq, QR.toQ]
  exact h

theorem L2136Shape : L2136Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2136Hlo : ∀ i, ((L2136Lo i).toQ : ℝ) ≤ ((L2136Cq i).toQ : ℝ) := by
  intro i
  have h : (L2136Lo i).toQ ≤ (L2136Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2136Hhi : ∀ i, ((L2136Cq i).toQ : ℝ) ≤ ((L2136Hi i).toQ : ℝ) := by
  intro i
  have h : (L2136Cq i).toQ ≤ (L2136Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2136Hwlo : ∀ i, ((L2136Cq i).toQ : ℝ) - ((L2136Lo i).toQ : ℝ) ≤ ((L2136Wq i).toQ : ℝ) := by
  intro i
  have h : (L2136Cq i).toQ - (L2136Lo i).toQ ≤ (L2136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2136Hwhi : ∀ i, ((L2136Hi i).toQ : ℝ) - ((L2136Cq i).toQ : ℝ) ≤ ((L2136Wq i).toQ : ℝ) := by
  intro i
  have h : (L2136Hi i).toQ - (L2136Cq i).toQ ≤ (L2136Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2136Ctx : NLCtx L2136Cert :=
  mkCtx L2136Cert L2136Hlo L2136Hhi L2136Hwlo L2136Hwhi

/-- **The packed terminal accepts `L2136`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2136Term : pCheckTerm L2136W L2136Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2136TermPos : ∀ x ∈ L2136Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2136Ctx) L2136W_le L2136W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2136Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2136Shape pshapes_len)
    L2136Shape hpos hfoldPS L2136Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2136Bank {x : Fin 6 → ℝ} (hx : x ∈ L2136Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2136TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2137 -/

def L2137Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2137Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2137Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2137Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2137Cert : NLICert6 := mkRad2Cert L2137Lo L2137Hi L2137Cq L2137Wq

def L2137W : Fin 6 → PInt := rad2W L2137Cert

theorem L2137W_le : ∀ i, (L2137Cert.wq i).toQ ≤ (L2137W i).toQ := rad2W_le _

theorem L2137W_nonneg : ∀ i, 0 ≤ (L2137Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2137Wq i).toQ := by fin_cases i <;> norm_num [L2137Wq, QR.toQ]
  exact h

theorem L2137Shape : L2137Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2137Hlo : ∀ i, ((L2137Lo i).toQ : ℝ) ≤ ((L2137Cq i).toQ : ℝ) := by
  intro i
  have h : (L2137Lo i).toQ ≤ (L2137Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2137Hhi : ∀ i, ((L2137Cq i).toQ : ℝ) ≤ ((L2137Hi i).toQ : ℝ) := by
  intro i
  have h : (L2137Cq i).toQ ≤ (L2137Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2137Hwlo : ∀ i, ((L2137Cq i).toQ : ℝ) - ((L2137Lo i).toQ : ℝ) ≤ ((L2137Wq i).toQ : ℝ) := by
  intro i
  have h : (L2137Cq i).toQ - (L2137Lo i).toQ ≤ (L2137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2137Hwhi : ∀ i, ((L2137Hi i).toQ : ℝ) - ((L2137Cq i).toQ : ℝ) ≤ ((L2137Wq i).toQ : ℝ) := by
  intro i
  have h : (L2137Hi i).toQ - (L2137Cq i).toQ ≤ (L2137Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2137Ctx : NLCtx L2137Cert :=
  mkCtx L2137Cert L2137Hlo L2137Hhi L2137Hwlo L2137Hwhi

/-- **The packed terminal accepts `L2137`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2137Term : pCheckTerm L2137W L2137Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2137TermPos : ∀ x ∈ L2137Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2137Ctx) L2137W_le L2137W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2137Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2137Shape pshapes_len)
    L2137Shape hpos hfoldPS L2137Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2137Bank {x : Fin 6 → ℝ} (hx : x ∈ L2137Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2137TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2138 -/

def L2138Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(52897 : Int), 24999⟩]
def L2138Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2138Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2138Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2138Cert : NLICert6 := mkRad2Cert L2138Lo L2138Hi L2138Cq L2138Wq

def L2138W : Fin 6 → PInt := rad2W L2138Cert

theorem L2138W_le : ∀ i, (L2138Cert.wq i).toQ ≤ (L2138W i).toQ := rad2W_le _

theorem L2138W_nonneg : ∀ i, 0 ≤ (L2138Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2138Wq i).toQ := by fin_cases i <;> norm_num [L2138Wq, QR.toQ]
  exact h

theorem L2138Shape : L2138Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2138Hlo : ∀ i, ((L2138Lo i).toQ : ℝ) ≤ ((L2138Cq i).toQ : ℝ) := by
  intro i
  have h : (L2138Lo i).toQ ≤ (L2138Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2138Hhi : ∀ i, ((L2138Cq i).toQ : ℝ) ≤ ((L2138Hi i).toQ : ℝ) := by
  intro i
  have h : (L2138Cq i).toQ ≤ (L2138Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2138Hwlo : ∀ i, ((L2138Cq i).toQ : ℝ) - ((L2138Lo i).toQ : ℝ) ≤ ((L2138Wq i).toQ : ℝ) := by
  intro i
  have h : (L2138Cq i).toQ - (L2138Lo i).toQ ≤ (L2138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2138Hwhi : ∀ i, ((L2138Hi i).toQ : ℝ) - ((L2138Cq i).toQ : ℝ) ≤ ((L2138Wq i).toQ : ℝ) := by
  intro i
  have h : (L2138Hi i).toQ - (L2138Cq i).toQ ≤ (L2138Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2138Ctx : NLCtx L2138Cert :=
  mkCtx L2138Cert L2138Hlo L2138Hhi L2138Hwlo L2138Hwhi

/-- **The packed terminal accepts `L2138`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2138Term : pCheckTerm L2138W L2138Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2138TermPos : ∀ x ∈ L2138Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2138Ctx) L2138W_le L2138W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2138Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2138Shape pshapes_len)
    L2138Shape hpos hfoldPS L2138Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2138Bank {x : Fin 6 → ℝ} (hx : x ∈ L2138Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2138TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2139 -/

def L2139Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(108691 : Int), 49999⟩]
def L2139Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2139Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2139Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2139Cert : NLICert6 := mkRad2Cert L2139Lo L2139Hi L2139Cq L2139Wq

def L2139W : Fin 6 → PInt := rad2W L2139Cert

theorem L2139W_le : ∀ i, (L2139Cert.wq i).toQ ≤ (L2139W i).toQ := rad2W_le _

theorem L2139W_nonneg : ∀ i, 0 ≤ (L2139Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2139Wq i).toQ := by fin_cases i <;> norm_num [L2139Wq, QR.toQ]
  exact h

theorem L2139Shape : L2139Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2139Hlo : ∀ i, ((L2139Lo i).toQ : ℝ) ≤ ((L2139Cq i).toQ : ℝ) := by
  intro i
  have h : (L2139Lo i).toQ ≤ (L2139Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2139Hhi : ∀ i, ((L2139Cq i).toQ : ℝ) ≤ ((L2139Hi i).toQ : ℝ) := by
  intro i
  have h : (L2139Cq i).toQ ≤ (L2139Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2139Hwlo : ∀ i, ((L2139Cq i).toQ : ℝ) - ((L2139Lo i).toQ : ℝ) ≤ ((L2139Wq i).toQ : ℝ) := by
  intro i
  have h : (L2139Cq i).toQ - (L2139Lo i).toQ ≤ (L2139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2139Hwhi : ∀ i, ((L2139Hi i).toQ : ℝ) - ((L2139Cq i).toQ : ℝ) ≤ ((L2139Wq i).toQ : ℝ) := by
  intro i
  have h : (L2139Hi i).toQ - (L2139Cq i).toQ ≤ (L2139Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2139Ctx : NLCtx L2139Cert :=
  mkCtx L2139Cert L2139Hlo L2139Hhi L2139Hwlo L2139Hwhi

/-- **The packed terminal accepts `L2139`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2139Term : pCheckTerm L2139W L2139Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2139TermPos : ∀ x ∈ L2139Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2139Ctx) L2139W_le L2139W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2139Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2139Shape pshapes_len)
    L2139Shape hpos hfoldPS L2139Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2139Bank {x : Fin 6 → ℝ} (hx : x ∈ L2139Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2139TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2140 -/

def L2140Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L2140Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L2140Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L2140Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2140Cert : NLICert6 := mkRad2Cert L2140Lo L2140Hi L2140Cq L2140Wq

def L2140W : Fin 6 → PInt := rad2W L2140Cert

theorem L2140W_le : ∀ i, (L2140Cert.wq i).toQ ≤ (L2140W i).toQ := rad2W_le _

theorem L2140W_nonneg : ∀ i, 0 ≤ (L2140Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2140Wq i).toQ := by fin_cases i <;> norm_num [L2140Wq, QR.toQ]
  exact h

theorem L2140Shape : L2140Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2140Hlo : ∀ i, ((L2140Lo i).toQ : ℝ) ≤ ((L2140Cq i).toQ : ℝ) := by
  intro i
  have h : (L2140Lo i).toQ ≤ (L2140Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2140Hhi : ∀ i, ((L2140Cq i).toQ : ℝ) ≤ ((L2140Hi i).toQ : ℝ) := by
  intro i
  have h : (L2140Cq i).toQ ≤ (L2140Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2140Hwlo : ∀ i, ((L2140Cq i).toQ : ℝ) - ((L2140Lo i).toQ : ℝ) ≤ ((L2140Wq i).toQ : ℝ) := by
  intro i
  have h : (L2140Cq i).toQ - (L2140Lo i).toQ ≤ (L2140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2140Hwhi : ∀ i, ((L2140Hi i).toQ : ℝ) - ((L2140Cq i).toQ : ℝ) ≤ ((L2140Wq i).toQ : ℝ) := by
  intro i
  have h : (L2140Hi i).toQ - (L2140Cq i).toQ ≤ (L2140Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2140Ctx : NLCtx L2140Cert :=
  mkCtx L2140Cert L2140Hlo L2140Hhi L2140Hwlo L2140Hwhi

/-- **The packed terminal accepts `L2140`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2140Term : pCheckTerm L2140W L2140Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2140TermPos : ∀ x ∈ L2140Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2140Ctx) L2140W_le L2140W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2140Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2140Shape pshapes_len)
    L2140Shape hpos hfoldPS L2140Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2140Bank {x : Fin 6 → ℝ} (hx : x ∈ L2140Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2140TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2141 -/

def L2141Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L2141Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(15397 : Int), 6249⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(27897 : Int), 12499⟩]
def L2141Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(120279 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L2141Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2141Cert : NLICert6 := mkRad2Cert L2141Lo L2141Hi L2141Cq L2141Wq

def L2141W : Fin 6 → PInt := rad2W L2141Cert

theorem L2141W_le : ∀ i, (L2141Cert.wq i).toQ ≤ (L2141W i).toQ := rad2W_le _

theorem L2141W_nonneg : ∀ i, 0 ≤ (L2141Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2141Wq i).toQ := by fin_cases i <;> norm_num [L2141Wq, QR.toQ]
  exact h

theorem L2141Shape : L2141Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2141Hlo : ∀ i, ((L2141Lo i).toQ : ℝ) ≤ ((L2141Cq i).toQ : ℝ) := by
  intro i
  have h : (L2141Lo i).toQ ≤ (L2141Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2141Hhi : ∀ i, ((L2141Cq i).toQ : ℝ) ≤ ((L2141Hi i).toQ : ℝ) := by
  intro i
  have h : (L2141Cq i).toQ ≤ (L2141Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2141Hwlo : ∀ i, ((L2141Cq i).toQ : ℝ) - ((L2141Lo i).toQ : ℝ) ≤ ((L2141Wq i).toQ : ℝ) := by
  intro i
  have h : (L2141Cq i).toQ - (L2141Lo i).toQ ≤ (L2141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2141Hwhi : ∀ i, ((L2141Hi i).toQ : ℝ) - ((L2141Cq i).toQ : ℝ) ≤ ((L2141Wq i).toQ : ℝ) := by
  intro i
  have h : (L2141Hi i).toQ - (L2141Cq i).toQ ≤ (L2141Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2141Ctx : NLCtx L2141Cert :=
  mkCtx L2141Cert L2141Hlo L2141Hhi L2141Hwlo L2141Hwhi

/-- **The packed terminal accepts `L2141`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2141Term : pCheckTerm L2141W L2141Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2141TermPos : ∀ x ∈ L2141Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2141Ctx) L2141W_le L2141W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2141Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2141Shape pshapes_len)
    L2141Shape hpos hfoldPS L2141Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2141Bank {x : Fin 6 → ℝ} (hx : x ∈ L2141Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2141TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2142 -/

def L2142Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2142Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2142Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2142Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2142Cert : NLICert6 := mkRad2Cert L2142Lo L2142Hi L2142Cq L2142Wq

def L2142W : Fin 6 → PInt := rad2W L2142Cert

theorem L2142W_le : ∀ i, (L2142Cert.wq i).toQ ≤ (L2142W i).toQ := rad2W_le _

theorem L2142W_nonneg : ∀ i, 0 ≤ (L2142Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2142Wq i).toQ := by fin_cases i <;> norm_num [L2142Wq, QR.toQ]
  exact h

theorem L2142Shape : L2142Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2142Hlo : ∀ i, ((L2142Lo i).toQ : ℝ) ≤ ((L2142Cq i).toQ : ℝ) := by
  intro i
  have h : (L2142Lo i).toQ ≤ (L2142Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2142Hhi : ∀ i, ((L2142Cq i).toQ : ℝ) ≤ ((L2142Hi i).toQ : ℝ) := by
  intro i
  have h : (L2142Cq i).toQ ≤ (L2142Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2142Hwlo : ∀ i, ((L2142Cq i).toQ : ℝ) - ((L2142Lo i).toQ : ℝ) ≤ ((L2142Wq i).toQ : ℝ) := by
  intro i
  have h : (L2142Cq i).toQ - (L2142Lo i).toQ ≤ (L2142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2142Hwhi : ∀ i, ((L2142Hi i).toQ : ℝ) - ((L2142Cq i).toQ : ℝ) ≤ ((L2142Wq i).toQ : ℝ) := by
  intro i
  have h : (L2142Hi i).toQ - (L2142Cq i).toQ ≤ (L2142Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2142Ctx : NLCtx L2142Cert :=
  mkCtx L2142Cert L2142Hlo L2142Hhi L2142Hwlo L2142Hwhi

/-- **The packed terminal accepts `L2142`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2142Term : pCheckTerm L2142W L2142Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2142TermPos : ∀ x ∈ L2142Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2142Ctx) L2142W_le L2142W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2142Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2142Shape pshapes_len)
    L2142Shape hpos hfoldPS L2142Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2142Bank {x : Fin 6 → ℝ} (hx : x ∈ L2142Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2142TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2143 -/

def L2143Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L2143Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L2143Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L2143Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2143Cert : NLICert6 := mkRad2Cert L2143Lo L2143Hi L2143Cq L2143Wq

def L2143W : Fin 6 → PInt := rad2W L2143Cert

theorem L2143W_le : ∀ i, (L2143Cert.wq i).toQ ≤ (L2143W i).toQ := rad2W_le _

theorem L2143W_nonneg : ∀ i, 0 ≤ (L2143Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2143Wq i).toQ := by fin_cases i <;> norm_num [L2143Wq, QR.toQ]
  exact h

theorem L2143Shape : L2143Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2143Hlo : ∀ i, ((L2143Lo i).toQ : ℝ) ≤ ((L2143Cq i).toQ : ℝ) := by
  intro i
  have h : (L2143Lo i).toQ ≤ (L2143Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2143Hhi : ∀ i, ((L2143Cq i).toQ : ℝ) ≤ ((L2143Hi i).toQ : ℝ) := by
  intro i
  have h : (L2143Cq i).toQ ≤ (L2143Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2143Hwlo : ∀ i, ((L2143Cq i).toQ : ℝ) - ((L2143Lo i).toQ : ℝ) ≤ ((L2143Wq i).toQ : ℝ) := by
  intro i
  have h : (L2143Cq i).toQ - (L2143Lo i).toQ ≤ (L2143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2143Hwhi : ∀ i, ((L2143Hi i).toQ : ℝ) - ((L2143Cq i).toQ : ℝ) ≤ ((L2143Wq i).toQ : ℝ) := by
  intro i
  have h : (L2143Hi i).toQ - (L2143Cq i).toQ ≤ (L2143Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2143Ctx : NLCtx L2143Cert :=
  mkCtx L2143Cert L2143Hlo L2143Hhi L2143Hwlo L2143Hwhi

/-- **The packed terminal accepts `L2143`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2143Term : pCheckTerm L2143W L2143Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2143TermPos : ∀ x ∈ L2143Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2143Ctx) L2143W_le L2143W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2143Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2143Shape pshapes_len)
    L2143Shape hpos hfoldPS L2143Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2143Bank {x : Fin 6 → ℝ} (hx : x ∈ L2143Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2143TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
