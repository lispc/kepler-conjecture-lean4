/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_171 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2736 -/

def L2736Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2736Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2736Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2736Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2736Cert : NLICert6 := mkRad2Cert L2736Lo L2736Hi L2736Cq L2736Wq

def L2736W : Fin 6 → PInt := rad2W L2736Cert

theorem L2736W_le : ∀ i, (L2736Cert.wq i).toQ ≤ (L2736W i).toQ := rad2W_le _

theorem L2736W_nonneg : ∀ i, 0 ≤ (L2736Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2736Wq i).toQ := by fin_cases i <;> norm_num [L2736Wq, QR.toQ]
  exact h

theorem L2736Shape : L2736Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2736Hlo : ∀ i, ((L2736Lo i).toQ : ℝ) ≤ ((L2736Cq i).toQ : ℝ) := by
  intro i
  have h : (L2736Lo i).toQ ≤ (L2736Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2736Hhi : ∀ i, ((L2736Cq i).toQ : ℝ) ≤ ((L2736Hi i).toQ : ℝ) := by
  intro i
  have h : (L2736Cq i).toQ ≤ (L2736Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2736Hwlo : ∀ i, ((L2736Cq i).toQ : ℝ) - ((L2736Lo i).toQ : ℝ) ≤ ((L2736Wq i).toQ : ℝ) := by
  intro i
  have h : (L2736Cq i).toQ - (L2736Lo i).toQ ≤ (L2736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2736Hwhi : ∀ i, ((L2736Hi i).toQ : ℝ) - ((L2736Cq i).toQ : ℝ) ≤ ((L2736Wq i).toQ : ℝ) := by
  intro i
  have h : (L2736Hi i).toQ - (L2736Cq i).toQ ≤ (L2736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2736Ctx : NLCtx L2736Cert :=
  mkCtx L2736Cert L2736Hlo L2736Hhi L2736Hwlo L2736Hwhi

/-- **The packed terminal accepts `L2736`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2736Term : pCheckTerm L2736W L2736Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2736TermPos : ∀ x ∈ L2736Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2736Ctx) L2736W_le L2736W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2736Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2736Shape pshapes_len)
    L2736Shape hpos hfoldPS L2736Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2736Bank {x : Fin 6 → ℝ} (hx : x ∈ L2736Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2736TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2737 -/

def L2737Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2737Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2737Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2737Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2737Cert : NLICert6 := mkRad2Cert L2737Lo L2737Hi L2737Cq L2737Wq

def L2737W : Fin 6 → PInt := rad2W L2737Cert

theorem L2737W_le : ∀ i, (L2737Cert.wq i).toQ ≤ (L2737W i).toQ := rad2W_le _

theorem L2737W_nonneg : ∀ i, 0 ≤ (L2737Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2737Wq i).toQ := by fin_cases i <;> norm_num [L2737Wq, QR.toQ]
  exact h

theorem L2737Shape : L2737Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2737Hlo : ∀ i, ((L2737Lo i).toQ : ℝ) ≤ ((L2737Cq i).toQ : ℝ) := by
  intro i
  have h : (L2737Lo i).toQ ≤ (L2737Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2737Hhi : ∀ i, ((L2737Cq i).toQ : ℝ) ≤ ((L2737Hi i).toQ : ℝ) := by
  intro i
  have h : (L2737Cq i).toQ ≤ (L2737Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2737Hwlo : ∀ i, ((L2737Cq i).toQ : ℝ) - ((L2737Lo i).toQ : ℝ) ≤ ((L2737Wq i).toQ : ℝ) := by
  intro i
  have h : (L2737Cq i).toQ - (L2737Lo i).toQ ≤ (L2737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2737Hwhi : ∀ i, ((L2737Hi i).toQ : ℝ) - ((L2737Cq i).toQ : ℝ) ≤ ((L2737Wq i).toQ : ℝ) := by
  intro i
  have h : (L2737Hi i).toQ - (L2737Cq i).toQ ≤ (L2737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2737Ctx : NLCtx L2737Cert :=
  mkCtx L2737Cert L2737Hlo L2737Hhi L2737Hwlo L2737Hwhi

/-- **The packed terminal accepts `L2737`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2737Term : pCheckTerm L2737W L2737Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2737TermPos : ∀ x ∈ L2737Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2737Ctx) L2737W_le L2737W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2737Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2737Shape pshapes_len)
    L2737Shape hpos hfoldPS L2737Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2737Bank {x : Fin 6 → ℝ} (hx : x ∈ L2737Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2737TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2738 -/

def L2738Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2738Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2738Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2738Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2738Cert : NLICert6 := mkRad2Cert L2738Lo L2738Hi L2738Cq L2738Wq

def L2738W : Fin 6 → PInt := rad2W L2738Cert

theorem L2738W_le : ∀ i, (L2738Cert.wq i).toQ ≤ (L2738W i).toQ := rad2W_le _

theorem L2738W_nonneg : ∀ i, 0 ≤ (L2738Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2738Wq i).toQ := by fin_cases i <;> norm_num [L2738Wq, QR.toQ]
  exact h

theorem L2738Shape : L2738Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2738Hlo : ∀ i, ((L2738Lo i).toQ : ℝ) ≤ ((L2738Cq i).toQ : ℝ) := by
  intro i
  have h : (L2738Lo i).toQ ≤ (L2738Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2738Hhi : ∀ i, ((L2738Cq i).toQ : ℝ) ≤ ((L2738Hi i).toQ : ℝ) := by
  intro i
  have h : (L2738Cq i).toQ ≤ (L2738Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2738Hwlo : ∀ i, ((L2738Cq i).toQ : ℝ) - ((L2738Lo i).toQ : ℝ) ≤ ((L2738Wq i).toQ : ℝ) := by
  intro i
  have h : (L2738Cq i).toQ - (L2738Lo i).toQ ≤ (L2738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2738Hwhi : ∀ i, ((L2738Hi i).toQ : ℝ) - ((L2738Cq i).toQ : ℝ) ≤ ((L2738Wq i).toQ : ℝ) := by
  intro i
  have h : (L2738Hi i).toQ - (L2738Cq i).toQ ≤ (L2738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2738Ctx : NLCtx L2738Cert :=
  mkCtx L2738Cert L2738Hlo L2738Hhi L2738Hwlo L2738Hwhi

/-- **The packed terminal accepts `L2738`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2738Term : pCheckTerm L2738W L2738Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2738TermPos : ∀ x ∈ L2738Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2738Ctx) L2738W_le L2738W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2738Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2738Shape pshapes_len)
    L2738Shape hpos hfoldPS L2738Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2738Bank {x : Fin 6 → ℝ} (hx : x ∈ L2738Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2738TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2739 -/

def L2739Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2739Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2739Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2739Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2739Cert : NLICert6 := mkRad2Cert L2739Lo L2739Hi L2739Cq L2739Wq

def L2739W : Fin 6 → PInt := rad2W L2739Cert

theorem L2739W_le : ∀ i, (L2739Cert.wq i).toQ ≤ (L2739W i).toQ := rad2W_le _

theorem L2739W_nonneg : ∀ i, 0 ≤ (L2739Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2739Wq i).toQ := by fin_cases i <;> norm_num [L2739Wq, QR.toQ]
  exact h

theorem L2739Shape : L2739Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2739Hlo : ∀ i, ((L2739Lo i).toQ : ℝ) ≤ ((L2739Cq i).toQ : ℝ) := by
  intro i
  have h : (L2739Lo i).toQ ≤ (L2739Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2739Hhi : ∀ i, ((L2739Cq i).toQ : ℝ) ≤ ((L2739Hi i).toQ : ℝ) := by
  intro i
  have h : (L2739Cq i).toQ ≤ (L2739Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2739Hwlo : ∀ i, ((L2739Cq i).toQ : ℝ) - ((L2739Lo i).toQ : ℝ) ≤ ((L2739Wq i).toQ : ℝ) := by
  intro i
  have h : (L2739Cq i).toQ - (L2739Lo i).toQ ≤ (L2739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2739Hwhi : ∀ i, ((L2739Hi i).toQ : ℝ) - ((L2739Cq i).toQ : ℝ) ≤ ((L2739Wq i).toQ : ℝ) := by
  intro i
  have h : (L2739Hi i).toQ - (L2739Cq i).toQ ≤ (L2739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2739Ctx : NLCtx L2739Cert :=
  mkCtx L2739Cert L2739Hlo L2739Hhi L2739Hwlo L2739Hwhi

/-- **The packed terminal accepts `L2739`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2739Term : pCheckTerm L2739W L2739Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2739TermPos : ∀ x ∈ L2739Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2739Ctx) L2739W_le L2739W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2739Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2739Shape pshapes_len)
    L2739Shape hpos hfoldPS L2739Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2739Bank {x : Fin 6 → ℝ} (hx : x ∈ L2739Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2739TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2740 -/

def L2740Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2740Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2740Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2740Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2740Cert : NLICert6 := mkRad2Cert L2740Lo L2740Hi L2740Cq L2740Wq

def L2740W : Fin 6 → PInt := rad2W L2740Cert

theorem L2740W_le : ∀ i, (L2740Cert.wq i).toQ ≤ (L2740W i).toQ := rad2W_le _

theorem L2740W_nonneg : ∀ i, 0 ≤ (L2740Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2740Wq i).toQ := by fin_cases i <;> norm_num [L2740Wq, QR.toQ]
  exact h

theorem L2740Shape : L2740Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2740Hlo : ∀ i, ((L2740Lo i).toQ : ℝ) ≤ ((L2740Cq i).toQ : ℝ) := by
  intro i
  have h : (L2740Lo i).toQ ≤ (L2740Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2740Hhi : ∀ i, ((L2740Cq i).toQ : ℝ) ≤ ((L2740Hi i).toQ : ℝ) := by
  intro i
  have h : (L2740Cq i).toQ ≤ (L2740Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2740Hwlo : ∀ i, ((L2740Cq i).toQ : ℝ) - ((L2740Lo i).toQ : ℝ) ≤ ((L2740Wq i).toQ : ℝ) := by
  intro i
  have h : (L2740Cq i).toQ - (L2740Lo i).toQ ≤ (L2740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2740Hwhi : ∀ i, ((L2740Hi i).toQ : ℝ) - ((L2740Cq i).toQ : ℝ) ≤ ((L2740Wq i).toQ : ℝ) := by
  intro i
  have h : (L2740Hi i).toQ - (L2740Cq i).toQ ≤ (L2740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2740Ctx : NLCtx L2740Cert :=
  mkCtx L2740Cert L2740Hlo L2740Hhi L2740Hwlo L2740Hwhi

/-- **The packed terminal accepts `L2740`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2740Term : pCheckTerm L2740W L2740Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2740TermPos : ∀ x ∈ L2740Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2740Ctx) L2740W_le L2740W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2740Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2740Shape pshapes_len)
    L2740Shape hpos hfoldPS L2740Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2740Bank {x : Fin 6 → ℝ} (hx : x ∈ L2740Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2740TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2741 -/

def L2741Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2741Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2741Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2741Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2741Cert : NLICert6 := mkRad2Cert L2741Lo L2741Hi L2741Cq L2741Wq

def L2741W : Fin 6 → PInt := rad2W L2741Cert

theorem L2741W_le : ∀ i, (L2741Cert.wq i).toQ ≤ (L2741W i).toQ := rad2W_le _

theorem L2741W_nonneg : ∀ i, 0 ≤ (L2741Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2741Wq i).toQ := by fin_cases i <;> norm_num [L2741Wq, QR.toQ]
  exact h

theorem L2741Shape : L2741Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2741Hlo : ∀ i, ((L2741Lo i).toQ : ℝ) ≤ ((L2741Cq i).toQ : ℝ) := by
  intro i
  have h : (L2741Lo i).toQ ≤ (L2741Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2741Hhi : ∀ i, ((L2741Cq i).toQ : ℝ) ≤ ((L2741Hi i).toQ : ℝ) := by
  intro i
  have h : (L2741Cq i).toQ ≤ (L2741Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2741Hwlo : ∀ i, ((L2741Cq i).toQ : ℝ) - ((L2741Lo i).toQ : ℝ) ≤ ((L2741Wq i).toQ : ℝ) := by
  intro i
  have h : (L2741Cq i).toQ - (L2741Lo i).toQ ≤ (L2741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2741Hwhi : ∀ i, ((L2741Hi i).toQ : ℝ) - ((L2741Cq i).toQ : ℝ) ≤ ((L2741Wq i).toQ : ℝ) := by
  intro i
  have h : (L2741Hi i).toQ - (L2741Cq i).toQ ≤ (L2741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2741Ctx : NLCtx L2741Cert :=
  mkCtx L2741Cert L2741Hlo L2741Hhi L2741Hwlo L2741Hwhi

/-- **The packed terminal accepts `L2741`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2741Term : pCheckTerm L2741W L2741Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2741TermPos : ∀ x ∈ L2741Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2741Ctx) L2741W_le L2741W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2741Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2741Shape pshapes_len)
    L2741Shape hpos hfoldPS L2741Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2741Bank {x : Fin 6 → ℝ} (hx : x ∈ L2741Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2741TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2742 -/

def L2742Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2742Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2742Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2742Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2742Cert : NLICert6 := mkRad2Cert L2742Lo L2742Hi L2742Cq L2742Wq

def L2742W : Fin 6 → PInt := rad2W L2742Cert

theorem L2742W_le : ∀ i, (L2742Cert.wq i).toQ ≤ (L2742W i).toQ := rad2W_le _

theorem L2742W_nonneg : ∀ i, 0 ≤ (L2742Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2742Wq i).toQ := by fin_cases i <;> norm_num [L2742Wq, QR.toQ]
  exact h

theorem L2742Shape : L2742Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2742Hlo : ∀ i, ((L2742Lo i).toQ : ℝ) ≤ ((L2742Cq i).toQ : ℝ) := by
  intro i
  have h : (L2742Lo i).toQ ≤ (L2742Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2742Hhi : ∀ i, ((L2742Cq i).toQ : ℝ) ≤ ((L2742Hi i).toQ : ℝ) := by
  intro i
  have h : (L2742Cq i).toQ ≤ (L2742Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2742Hwlo : ∀ i, ((L2742Cq i).toQ : ℝ) - ((L2742Lo i).toQ : ℝ) ≤ ((L2742Wq i).toQ : ℝ) := by
  intro i
  have h : (L2742Cq i).toQ - (L2742Lo i).toQ ≤ (L2742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2742Hwhi : ∀ i, ((L2742Hi i).toQ : ℝ) - ((L2742Cq i).toQ : ℝ) ≤ ((L2742Wq i).toQ : ℝ) := by
  intro i
  have h : (L2742Hi i).toQ - (L2742Cq i).toQ ≤ (L2742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2742Ctx : NLCtx L2742Cert :=
  mkCtx L2742Cert L2742Hlo L2742Hhi L2742Hwlo L2742Hwhi

/-- **The packed terminal accepts `L2742`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2742Term : pCheckTerm L2742W L2742Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2742TermPos : ∀ x ∈ L2742Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2742Ctx) L2742W_le L2742W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2742Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2742Shape pshapes_len)
    L2742Shape hpos hfoldPS L2742Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2742Bank {x : Fin 6 → ℝ} (hx : x ∈ L2742Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2742TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2743 -/

def L2743Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2743Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2743Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2743Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2743Cert : NLICert6 := mkRad2Cert L2743Lo L2743Hi L2743Cq L2743Wq

def L2743W : Fin 6 → PInt := rad2W L2743Cert

theorem L2743W_le : ∀ i, (L2743Cert.wq i).toQ ≤ (L2743W i).toQ := rad2W_le _

theorem L2743W_nonneg : ∀ i, 0 ≤ (L2743Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2743Wq i).toQ := by fin_cases i <;> norm_num [L2743Wq, QR.toQ]
  exact h

theorem L2743Shape : L2743Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2743Hlo : ∀ i, ((L2743Lo i).toQ : ℝ) ≤ ((L2743Cq i).toQ : ℝ) := by
  intro i
  have h : (L2743Lo i).toQ ≤ (L2743Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2743Hhi : ∀ i, ((L2743Cq i).toQ : ℝ) ≤ ((L2743Hi i).toQ : ℝ) := by
  intro i
  have h : (L2743Cq i).toQ ≤ (L2743Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2743Hwlo : ∀ i, ((L2743Cq i).toQ : ℝ) - ((L2743Lo i).toQ : ℝ) ≤ ((L2743Wq i).toQ : ℝ) := by
  intro i
  have h : (L2743Cq i).toQ - (L2743Lo i).toQ ≤ (L2743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2743Hwhi : ∀ i, ((L2743Hi i).toQ : ℝ) - ((L2743Cq i).toQ : ℝ) ≤ ((L2743Wq i).toQ : ℝ) := by
  intro i
  have h : (L2743Hi i).toQ - (L2743Cq i).toQ ≤ (L2743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2743Ctx : NLCtx L2743Cert :=
  mkCtx L2743Cert L2743Hlo L2743Hhi L2743Hwlo L2743Hwhi

/-- **The packed terminal accepts `L2743`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2743Term : pCheckTerm L2743W L2743Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2743TermPos : ∀ x ∈ L2743Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2743Ctx) L2743W_le L2743W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2743Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2743Shape pshapes_len)
    L2743Shape hpos hfoldPS L2743Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2743Bank {x : Fin 6 → ℝ} (hx : x ∈ L2743Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2743TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2744 -/

def L2744Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2744Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2744Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2744Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2744Cert : NLICert6 := mkRad2Cert L2744Lo L2744Hi L2744Cq L2744Wq

def L2744W : Fin 6 → PInt := rad2W L2744Cert

theorem L2744W_le : ∀ i, (L2744Cert.wq i).toQ ≤ (L2744W i).toQ := rad2W_le _

theorem L2744W_nonneg : ∀ i, 0 ≤ (L2744Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2744Wq i).toQ := by fin_cases i <;> norm_num [L2744Wq, QR.toQ]
  exact h

theorem L2744Shape : L2744Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2744Hlo : ∀ i, ((L2744Lo i).toQ : ℝ) ≤ ((L2744Cq i).toQ : ℝ) := by
  intro i
  have h : (L2744Lo i).toQ ≤ (L2744Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2744Hhi : ∀ i, ((L2744Cq i).toQ : ℝ) ≤ ((L2744Hi i).toQ : ℝ) := by
  intro i
  have h : (L2744Cq i).toQ ≤ (L2744Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2744Hwlo : ∀ i, ((L2744Cq i).toQ : ℝ) - ((L2744Lo i).toQ : ℝ) ≤ ((L2744Wq i).toQ : ℝ) := by
  intro i
  have h : (L2744Cq i).toQ - (L2744Lo i).toQ ≤ (L2744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2744Hwhi : ∀ i, ((L2744Hi i).toQ : ℝ) - ((L2744Cq i).toQ : ℝ) ≤ ((L2744Wq i).toQ : ℝ) := by
  intro i
  have h : (L2744Hi i).toQ - (L2744Cq i).toQ ≤ (L2744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2744Ctx : NLCtx L2744Cert :=
  mkCtx L2744Cert L2744Hlo L2744Hhi L2744Hwlo L2744Hwhi

/-- **The packed terminal accepts `L2744`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2744Term : pCheckTerm L2744W L2744Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2744TermPos : ∀ x ∈ L2744Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2744Ctx) L2744W_le L2744W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2744Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2744Shape pshapes_len)
    L2744Shape hpos hfoldPS L2744Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2744Bank {x : Fin 6 → ℝ} (hx : x ∈ L2744Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2744TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2745 -/

def L2745Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2745Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2745Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2745Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2745Cert : NLICert6 := mkRad2Cert L2745Lo L2745Hi L2745Cq L2745Wq

def L2745W : Fin 6 → PInt := rad2W L2745Cert

theorem L2745W_le : ∀ i, (L2745Cert.wq i).toQ ≤ (L2745W i).toQ := rad2W_le _

theorem L2745W_nonneg : ∀ i, 0 ≤ (L2745Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2745Wq i).toQ := by fin_cases i <;> norm_num [L2745Wq, QR.toQ]
  exact h

theorem L2745Shape : L2745Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2745Hlo : ∀ i, ((L2745Lo i).toQ : ℝ) ≤ ((L2745Cq i).toQ : ℝ) := by
  intro i
  have h : (L2745Lo i).toQ ≤ (L2745Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2745Hhi : ∀ i, ((L2745Cq i).toQ : ℝ) ≤ ((L2745Hi i).toQ : ℝ) := by
  intro i
  have h : (L2745Cq i).toQ ≤ (L2745Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2745Hwlo : ∀ i, ((L2745Cq i).toQ : ℝ) - ((L2745Lo i).toQ : ℝ) ≤ ((L2745Wq i).toQ : ℝ) := by
  intro i
  have h : (L2745Cq i).toQ - (L2745Lo i).toQ ≤ (L2745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2745Hwhi : ∀ i, ((L2745Hi i).toQ : ℝ) - ((L2745Cq i).toQ : ℝ) ≤ ((L2745Wq i).toQ : ℝ) := by
  intro i
  have h : (L2745Hi i).toQ - (L2745Cq i).toQ ≤ (L2745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2745Ctx : NLCtx L2745Cert :=
  mkCtx L2745Cert L2745Hlo L2745Hhi L2745Hwlo L2745Hwhi

/-- **The packed terminal accepts `L2745`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2745Term : pCheckTerm L2745W L2745Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2745TermPos : ∀ x ∈ L2745Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2745Ctx) L2745W_le L2745W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2745Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2745Shape pshapes_len)
    L2745Shape hpos hfoldPS L2745Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2745Bank {x : Fin 6 → ℝ} (hx : x ∈ L2745Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2745TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2746 -/

def L2746Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2746Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2746Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2746Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2746Cert : NLICert6 := mkRad2Cert L2746Lo L2746Hi L2746Cq L2746Wq

def L2746W : Fin 6 → PInt := rad2W L2746Cert

theorem L2746W_le : ∀ i, (L2746Cert.wq i).toQ ≤ (L2746W i).toQ := rad2W_le _

theorem L2746W_nonneg : ∀ i, 0 ≤ (L2746Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2746Wq i).toQ := by fin_cases i <;> norm_num [L2746Wq, QR.toQ]
  exact h

theorem L2746Shape : L2746Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2746Hlo : ∀ i, ((L2746Lo i).toQ : ℝ) ≤ ((L2746Cq i).toQ : ℝ) := by
  intro i
  have h : (L2746Lo i).toQ ≤ (L2746Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2746Hhi : ∀ i, ((L2746Cq i).toQ : ℝ) ≤ ((L2746Hi i).toQ : ℝ) := by
  intro i
  have h : (L2746Cq i).toQ ≤ (L2746Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2746Hwlo : ∀ i, ((L2746Cq i).toQ : ℝ) - ((L2746Lo i).toQ : ℝ) ≤ ((L2746Wq i).toQ : ℝ) := by
  intro i
  have h : (L2746Cq i).toQ - (L2746Lo i).toQ ≤ (L2746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2746Hwhi : ∀ i, ((L2746Hi i).toQ : ℝ) - ((L2746Cq i).toQ : ℝ) ≤ ((L2746Wq i).toQ : ℝ) := by
  intro i
  have h : (L2746Hi i).toQ - (L2746Cq i).toQ ≤ (L2746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2746Ctx : NLCtx L2746Cert :=
  mkCtx L2746Cert L2746Hlo L2746Hhi L2746Hwlo L2746Hwhi

/-- **The packed terminal accepts `L2746`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2746Term : pCheckTerm L2746W L2746Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2746TermPos : ∀ x ∈ L2746Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2746Ctx) L2746W_le L2746W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2746Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2746Shape pshapes_len)
    L2746Shape hpos hfoldPS L2746Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2746Bank {x : Fin 6 → ℝ} (hx : x ∈ L2746Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2746TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2747 -/

def L2747Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2747Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2747Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2747Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2747Cert : NLICert6 := mkRad2Cert L2747Lo L2747Hi L2747Cq L2747Wq

def L2747W : Fin 6 → PInt := rad2W L2747Cert

theorem L2747W_le : ∀ i, (L2747Cert.wq i).toQ ≤ (L2747W i).toQ := rad2W_le _

theorem L2747W_nonneg : ∀ i, 0 ≤ (L2747Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2747Wq i).toQ := by fin_cases i <;> norm_num [L2747Wq, QR.toQ]
  exact h

theorem L2747Shape : L2747Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2747Hlo : ∀ i, ((L2747Lo i).toQ : ℝ) ≤ ((L2747Cq i).toQ : ℝ) := by
  intro i
  have h : (L2747Lo i).toQ ≤ (L2747Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2747Hhi : ∀ i, ((L2747Cq i).toQ : ℝ) ≤ ((L2747Hi i).toQ : ℝ) := by
  intro i
  have h : (L2747Cq i).toQ ≤ (L2747Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2747Hwlo : ∀ i, ((L2747Cq i).toQ : ℝ) - ((L2747Lo i).toQ : ℝ) ≤ ((L2747Wq i).toQ : ℝ) := by
  intro i
  have h : (L2747Cq i).toQ - (L2747Lo i).toQ ≤ (L2747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2747Hwhi : ∀ i, ((L2747Hi i).toQ : ℝ) - ((L2747Cq i).toQ : ℝ) ≤ ((L2747Wq i).toQ : ℝ) := by
  intro i
  have h : (L2747Hi i).toQ - (L2747Cq i).toQ ≤ (L2747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2747Ctx : NLCtx L2747Cert :=
  mkCtx L2747Cert L2747Hlo L2747Hhi L2747Hwlo L2747Hwhi

/-- **The packed terminal accepts `L2747`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2747Term : pCheckTerm L2747W L2747Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2747TermPos : ∀ x ∈ L2747Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2747Ctx) L2747W_le L2747W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2747Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2747Shape pshapes_len)
    L2747Shape hpos hfoldPS L2747Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2747Bank {x : Fin 6 → ℝ} (hx : x ∈ L2747Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2747TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2748 -/

def L2748Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2748Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2748Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2748Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2748Cert : NLICert6 := mkRad2Cert L2748Lo L2748Hi L2748Cq L2748Wq

def L2748W : Fin 6 → PInt := rad2W L2748Cert

theorem L2748W_le : ∀ i, (L2748Cert.wq i).toQ ≤ (L2748W i).toQ := rad2W_le _

theorem L2748W_nonneg : ∀ i, 0 ≤ (L2748Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2748Wq i).toQ := by fin_cases i <;> norm_num [L2748Wq, QR.toQ]
  exact h

theorem L2748Shape : L2748Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2748Hlo : ∀ i, ((L2748Lo i).toQ : ℝ) ≤ ((L2748Cq i).toQ : ℝ) := by
  intro i
  have h : (L2748Lo i).toQ ≤ (L2748Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2748Hhi : ∀ i, ((L2748Cq i).toQ : ℝ) ≤ ((L2748Hi i).toQ : ℝ) := by
  intro i
  have h : (L2748Cq i).toQ ≤ (L2748Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2748Hwlo : ∀ i, ((L2748Cq i).toQ : ℝ) - ((L2748Lo i).toQ : ℝ) ≤ ((L2748Wq i).toQ : ℝ) := by
  intro i
  have h : (L2748Cq i).toQ - (L2748Lo i).toQ ≤ (L2748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2748Hwhi : ∀ i, ((L2748Hi i).toQ : ℝ) - ((L2748Cq i).toQ : ℝ) ≤ ((L2748Wq i).toQ : ℝ) := by
  intro i
  have h : (L2748Hi i).toQ - (L2748Cq i).toQ ≤ (L2748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2748Ctx : NLCtx L2748Cert :=
  mkCtx L2748Cert L2748Hlo L2748Hhi L2748Hwlo L2748Hwhi

/-- **The packed terminal accepts `L2748`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2748Term : pCheckTerm L2748W L2748Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2748TermPos : ∀ x ∈ L2748Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2748Ctx) L2748W_le L2748W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2748Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2748Shape pshapes_len)
    L2748Shape hpos hfoldPS L2748Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2748Bank {x : Fin 6 → ℝ} (hx : x ∈ L2748Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2748TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2749 -/

def L2749Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2749Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2749Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2749Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2749Cert : NLICert6 := mkRad2Cert L2749Lo L2749Hi L2749Cq L2749Wq

def L2749W : Fin 6 → PInt := rad2W L2749Cert

theorem L2749W_le : ∀ i, (L2749Cert.wq i).toQ ≤ (L2749W i).toQ := rad2W_le _

theorem L2749W_nonneg : ∀ i, 0 ≤ (L2749Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2749Wq i).toQ := by fin_cases i <;> norm_num [L2749Wq, QR.toQ]
  exact h

theorem L2749Shape : L2749Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2749Hlo : ∀ i, ((L2749Lo i).toQ : ℝ) ≤ ((L2749Cq i).toQ : ℝ) := by
  intro i
  have h : (L2749Lo i).toQ ≤ (L2749Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2749Hhi : ∀ i, ((L2749Cq i).toQ : ℝ) ≤ ((L2749Hi i).toQ : ℝ) := by
  intro i
  have h : (L2749Cq i).toQ ≤ (L2749Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2749Hwlo : ∀ i, ((L2749Cq i).toQ : ℝ) - ((L2749Lo i).toQ : ℝ) ≤ ((L2749Wq i).toQ : ℝ) := by
  intro i
  have h : (L2749Cq i).toQ - (L2749Lo i).toQ ≤ (L2749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2749Hwhi : ∀ i, ((L2749Hi i).toQ : ℝ) - ((L2749Cq i).toQ : ℝ) ≤ ((L2749Wq i).toQ : ℝ) := by
  intro i
  have h : (L2749Hi i).toQ - (L2749Cq i).toQ ≤ (L2749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2749Ctx : NLCtx L2749Cert :=
  mkCtx L2749Cert L2749Hlo L2749Hhi L2749Hwlo L2749Hwhi

/-- **The packed terminal accepts `L2749`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2749Term : pCheckTerm L2749W L2749Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2749TermPos : ∀ x ∈ L2749Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2749Ctx) L2749W_le L2749W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2749Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2749Shape pshapes_len)
    L2749Shape hpos hfoldPS L2749Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2749Bank {x : Fin 6 → ℝ} (hx : x ∈ L2749Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2749TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2750 -/

def L2750Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2750Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2750Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2750Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2750Cert : NLICert6 := mkRad2Cert L2750Lo L2750Hi L2750Cq L2750Wq

def L2750W : Fin 6 → PInt := rad2W L2750Cert

theorem L2750W_le : ∀ i, (L2750Cert.wq i).toQ ≤ (L2750W i).toQ := rad2W_le _

theorem L2750W_nonneg : ∀ i, 0 ≤ (L2750Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2750Wq i).toQ := by fin_cases i <;> norm_num [L2750Wq, QR.toQ]
  exact h

theorem L2750Shape : L2750Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2750Hlo : ∀ i, ((L2750Lo i).toQ : ℝ) ≤ ((L2750Cq i).toQ : ℝ) := by
  intro i
  have h : (L2750Lo i).toQ ≤ (L2750Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2750Hhi : ∀ i, ((L2750Cq i).toQ : ℝ) ≤ ((L2750Hi i).toQ : ℝ) := by
  intro i
  have h : (L2750Cq i).toQ ≤ (L2750Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2750Hwlo : ∀ i, ((L2750Cq i).toQ : ℝ) - ((L2750Lo i).toQ : ℝ) ≤ ((L2750Wq i).toQ : ℝ) := by
  intro i
  have h : (L2750Cq i).toQ - (L2750Lo i).toQ ≤ (L2750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2750Hwhi : ∀ i, ((L2750Hi i).toQ : ℝ) - ((L2750Cq i).toQ : ℝ) ≤ ((L2750Wq i).toQ : ℝ) := by
  intro i
  have h : (L2750Hi i).toQ - (L2750Cq i).toQ ≤ (L2750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2750Ctx : NLCtx L2750Cert :=
  mkCtx L2750Cert L2750Hlo L2750Hhi L2750Hwlo L2750Hwhi

/-- **The packed terminal accepts `L2750`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2750Term : pCheckTerm L2750W L2750Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2750TermPos : ∀ x ∈ L2750Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2750Ctx) L2750W_le L2750W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2750Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2750Shape pshapes_len)
    L2750Shape hpos hfoldPS L2750Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2750Bank {x : Fin 6 → ℝ} (hx : x ∈ L2750Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2750TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2751 -/

def L2751Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2751Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2751Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2751Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2751Cert : NLICert6 := mkRad2Cert L2751Lo L2751Hi L2751Cq L2751Wq

def L2751W : Fin 6 → PInt := rad2W L2751Cert

theorem L2751W_le : ∀ i, (L2751Cert.wq i).toQ ≤ (L2751W i).toQ := rad2W_le _

theorem L2751W_nonneg : ∀ i, 0 ≤ (L2751Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2751Wq i).toQ := by fin_cases i <;> norm_num [L2751Wq, QR.toQ]
  exact h

theorem L2751Shape : L2751Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2751Hlo : ∀ i, ((L2751Lo i).toQ : ℝ) ≤ ((L2751Cq i).toQ : ℝ) := by
  intro i
  have h : (L2751Lo i).toQ ≤ (L2751Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2751Hhi : ∀ i, ((L2751Cq i).toQ : ℝ) ≤ ((L2751Hi i).toQ : ℝ) := by
  intro i
  have h : (L2751Cq i).toQ ≤ (L2751Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2751Hwlo : ∀ i, ((L2751Cq i).toQ : ℝ) - ((L2751Lo i).toQ : ℝ) ≤ ((L2751Wq i).toQ : ℝ) := by
  intro i
  have h : (L2751Cq i).toQ - (L2751Lo i).toQ ≤ (L2751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2751Hwhi : ∀ i, ((L2751Hi i).toQ : ℝ) - ((L2751Cq i).toQ : ℝ) ≤ ((L2751Wq i).toQ : ℝ) := by
  intro i
  have h : (L2751Hi i).toQ - (L2751Cq i).toQ ≤ (L2751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2751Ctx : NLCtx L2751Cert :=
  mkCtx L2751Cert L2751Hlo L2751Hhi L2751Hwlo L2751Hwhi

/-- **The packed terminal accepts `L2751`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2751Term : pCheckTerm L2751W L2751Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2751TermPos : ∀ x ∈ L2751Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2751Ctx) L2751W_le L2751W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2751Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2751Shape pshapes_len)
    L2751Shape hpos hfoldPS L2751Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2751Bank {x : Fin 6 → ℝ} (hx : x ∈ L2751Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2751TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
