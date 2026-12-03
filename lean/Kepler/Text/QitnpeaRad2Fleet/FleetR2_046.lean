/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_046 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L0736 -/

def L0736Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0736Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0736Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0736Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0736Cert : NLICert6 := mkRad2Cert L0736Lo L0736Hi L0736Cq L0736Wq

def L0736W : Fin 6 → PInt := rad2W L0736Cert

theorem L0736W_le : ∀ i, (L0736Cert.wq i).toQ ≤ (L0736W i).toQ := rad2W_le _

theorem L0736W_nonneg : ∀ i, 0 ≤ (L0736Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0736Wq i).toQ := by fin_cases i <;> norm_num [L0736Wq, QR.toQ]
  exact h

theorem L0736Shape : L0736Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0736Hlo : ∀ i, ((L0736Lo i).toQ : ℝ) ≤ ((L0736Cq i).toQ : ℝ) := by
  intro i
  have h : (L0736Lo i).toQ ≤ (L0736Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0736Hhi : ∀ i, ((L0736Cq i).toQ : ℝ) ≤ ((L0736Hi i).toQ : ℝ) := by
  intro i
  have h : (L0736Cq i).toQ ≤ (L0736Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0736Hwlo : ∀ i, ((L0736Cq i).toQ : ℝ) - ((L0736Lo i).toQ : ℝ) ≤ ((L0736Wq i).toQ : ℝ) := by
  intro i
  have h : (L0736Cq i).toQ - (L0736Lo i).toQ ≤ (L0736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0736Hwhi : ∀ i, ((L0736Hi i).toQ : ℝ) - ((L0736Cq i).toQ : ℝ) ≤ ((L0736Wq i).toQ : ℝ) := by
  intro i
  have h : (L0736Hi i).toQ - (L0736Cq i).toQ ≤ (L0736Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0736Ctx : NLCtx L0736Cert :=
  mkCtx L0736Cert L0736Hlo L0736Hhi L0736Hwlo L0736Hwhi

/-- **The packed terminal accepts `L0736`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0736Term : pCheckTerm L0736W L0736Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0736TermPos : ∀ x ∈ L0736Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0736Ctx) L0736W_le L0736W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0736Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0736Shape pshapes_len)
    L0736Shape hpos hfoldPS L0736Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0736Bank {x : Fin 6 → ℝ} (hx : x ∈ L0736Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0736TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0737 -/

def L0737Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0737Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0737Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0737Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0737Cert : NLICert6 := mkRad2Cert L0737Lo L0737Hi L0737Cq L0737Wq

def L0737W : Fin 6 → PInt := rad2W L0737Cert

theorem L0737W_le : ∀ i, (L0737Cert.wq i).toQ ≤ (L0737W i).toQ := rad2W_le _

theorem L0737W_nonneg : ∀ i, 0 ≤ (L0737Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0737Wq i).toQ := by fin_cases i <;> norm_num [L0737Wq, QR.toQ]
  exact h

theorem L0737Shape : L0737Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0737Hlo : ∀ i, ((L0737Lo i).toQ : ℝ) ≤ ((L0737Cq i).toQ : ℝ) := by
  intro i
  have h : (L0737Lo i).toQ ≤ (L0737Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0737Hhi : ∀ i, ((L0737Cq i).toQ : ℝ) ≤ ((L0737Hi i).toQ : ℝ) := by
  intro i
  have h : (L0737Cq i).toQ ≤ (L0737Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0737Hwlo : ∀ i, ((L0737Cq i).toQ : ℝ) - ((L0737Lo i).toQ : ℝ) ≤ ((L0737Wq i).toQ : ℝ) := by
  intro i
  have h : (L0737Cq i).toQ - (L0737Lo i).toQ ≤ (L0737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0737Hwhi : ∀ i, ((L0737Hi i).toQ : ℝ) - ((L0737Cq i).toQ : ℝ) ≤ ((L0737Wq i).toQ : ℝ) := by
  intro i
  have h : (L0737Hi i).toQ - (L0737Cq i).toQ ≤ (L0737Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0737Ctx : NLCtx L0737Cert :=
  mkCtx L0737Cert L0737Hlo L0737Hhi L0737Hwlo L0737Hwhi

/-- **The packed terminal accepts `L0737`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0737Term : pCheckTerm L0737W L0737Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0737TermPos : ∀ x ∈ L0737Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0737Ctx) L0737W_le L0737W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0737Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0737Shape pshapes_len)
    L0737Shape hpos hfoldPS L0737Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0737Bank {x : Fin 6 → ℝ} (hx : x ∈ L0737Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0737TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0738 -/

def L0738Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0738Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0738Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0738Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0738Cert : NLICert6 := mkRad2Cert L0738Lo L0738Hi L0738Cq L0738Wq

def L0738W : Fin 6 → PInt := rad2W L0738Cert

theorem L0738W_le : ∀ i, (L0738Cert.wq i).toQ ≤ (L0738W i).toQ := rad2W_le _

theorem L0738W_nonneg : ∀ i, 0 ≤ (L0738Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0738Wq i).toQ := by fin_cases i <;> norm_num [L0738Wq, QR.toQ]
  exact h

theorem L0738Shape : L0738Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0738Hlo : ∀ i, ((L0738Lo i).toQ : ℝ) ≤ ((L0738Cq i).toQ : ℝ) := by
  intro i
  have h : (L0738Lo i).toQ ≤ (L0738Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0738Hhi : ∀ i, ((L0738Cq i).toQ : ℝ) ≤ ((L0738Hi i).toQ : ℝ) := by
  intro i
  have h : (L0738Cq i).toQ ≤ (L0738Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0738Hwlo : ∀ i, ((L0738Cq i).toQ : ℝ) - ((L0738Lo i).toQ : ℝ) ≤ ((L0738Wq i).toQ : ℝ) := by
  intro i
  have h : (L0738Cq i).toQ - (L0738Lo i).toQ ≤ (L0738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0738Hwhi : ∀ i, ((L0738Hi i).toQ : ℝ) - ((L0738Cq i).toQ : ℝ) ≤ ((L0738Wq i).toQ : ℝ) := by
  intro i
  have h : (L0738Hi i).toQ - (L0738Cq i).toQ ≤ (L0738Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0738Ctx : NLCtx L0738Cert :=
  mkCtx L0738Cert L0738Hlo L0738Hhi L0738Hwlo L0738Hwhi

/-- **The packed terminal accepts `L0738`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0738Term : pCheckTerm L0738W L0738Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0738TermPos : ∀ x ∈ L0738Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0738Ctx) L0738W_le L0738W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0738Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0738Shape pshapes_len)
    L0738Shape hpos hfoldPS L0738Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0738Bank {x : Fin 6 → ℝ} (hx : x ∈ L0738Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0738TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0739 -/

def L0739Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0739Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0739Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0739Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0739Cert : NLICert6 := mkRad2Cert L0739Lo L0739Hi L0739Cq L0739Wq

def L0739W : Fin 6 → PInt := rad2W L0739Cert

theorem L0739W_le : ∀ i, (L0739Cert.wq i).toQ ≤ (L0739W i).toQ := rad2W_le _

theorem L0739W_nonneg : ∀ i, 0 ≤ (L0739Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0739Wq i).toQ := by fin_cases i <;> norm_num [L0739Wq, QR.toQ]
  exact h

theorem L0739Shape : L0739Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0739Hlo : ∀ i, ((L0739Lo i).toQ : ℝ) ≤ ((L0739Cq i).toQ : ℝ) := by
  intro i
  have h : (L0739Lo i).toQ ≤ (L0739Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0739Hhi : ∀ i, ((L0739Cq i).toQ : ℝ) ≤ ((L0739Hi i).toQ : ℝ) := by
  intro i
  have h : (L0739Cq i).toQ ≤ (L0739Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0739Hwlo : ∀ i, ((L0739Cq i).toQ : ℝ) - ((L0739Lo i).toQ : ℝ) ≤ ((L0739Wq i).toQ : ℝ) := by
  intro i
  have h : (L0739Cq i).toQ - (L0739Lo i).toQ ≤ (L0739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0739Hwhi : ∀ i, ((L0739Hi i).toQ : ℝ) - ((L0739Cq i).toQ : ℝ) ≤ ((L0739Wq i).toQ : ℝ) := by
  intro i
  have h : (L0739Hi i).toQ - (L0739Cq i).toQ ≤ (L0739Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0739Ctx : NLCtx L0739Cert :=
  mkCtx L0739Cert L0739Hlo L0739Hhi L0739Hwlo L0739Hwhi

/-- **The packed terminal accepts `L0739`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0739Term : pCheckTerm L0739W L0739Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0739TermPos : ∀ x ∈ L0739Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0739Ctx) L0739W_le L0739W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0739Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0739Shape pshapes_len)
    L0739Shape hpos hfoldPS L0739Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0739Bank {x : Fin 6 → ℝ} (hx : x ∈ L0739Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0739TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0740 -/

def L0740Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0740Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0740Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0740Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0740Cert : NLICert6 := mkRad2Cert L0740Lo L0740Hi L0740Cq L0740Wq

def L0740W : Fin 6 → PInt := rad2W L0740Cert

theorem L0740W_le : ∀ i, (L0740Cert.wq i).toQ ≤ (L0740W i).toQ := rad2W_le _

theorem L0740W_nonneg : ∀ i, 0 ≤ (L0740Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0740Wq i).toQ := by fin_cases i <;> norm_num [L0740Wq, QR.toQ]
  exact h

theorem L0740Shape : L0740Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0740Hlo : ∀ i, ((L0740Lo i).toQ : ℝ) ≤ ((L0740Cq i).toQ : ℝ) := by
  intro i
  have h : (L0740Lo i).toQ ≤ (L0740Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0740Hhi : ∀ i, ((L0740Cq i).toQ : ℝ) ≤ ((L0740Hi i).toQ : ℝ) := by
  intro i
  have h : (L0740Cq i).toQ ≤ (L0740Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0740Hwlo : ∀ i, ((L0740Cq i).toQ : ℝ) - ((L0740Lo i).toQ : ℝ) ≤ ((L0740Wq i).toQ : ℝ) := by
  intro i
  have h : (L0740Cq i).toQ - (L0740Lo i).toQ ≤ (L0740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0740Hwhi : ∀ i, ((L0740Hi i).toQ : ℝ) - ((L0740Cq i).toQ : ℝ) ≤ ((L0740Wq i).toQ : ℝ) := by
  intro i
  have h : (L0740Hi i).toQ - (L0740Cq i).toQ ≤ (L0740Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0740Ctx : NLCtx L0740Cert :=
  mkCtx L0740Cert L0740Hlo L0740Hhi L0740Hwlo L0740Hwhi

/-- **The packed terminal accepts `L0740`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0740Term : pCheckTerm L0740W L0740Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0740TermPos : ∀ x ∈ L0740Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0740Ctx) L0740W_le L0740W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0740Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0740Shape pshapes_len)
    L0740Shape hpos hfoldPS L0740Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0740Bank {x : Fin 6 → ℝ} (hx : x ∈ L0740Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0740TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0741 -/

def L0741Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0741Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0741Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0741Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0741Cert : NLICert6 := mkRad2Cert L0741Lo L0741Hi L0741Cq L0741Wq

def L0741W : Fin 6 → PInt := rad2W L0741Cert

theorem L0741W_le : ∀ i, (L0741Cert.wq i).toQ ≤ (L0741W i).toQ := rad2W_le _

theorem L0741W_nonneg : ∀ i, 0 ≤ (L0741Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0741Wq i).toQ := by fin_cases i <;> norm_num [L0741Wq, QR.toQ]
  exact h

theorem L0741Shape : L0741Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0741Hlo : ∀ i, ((L0741Lo i).toQ : ℝ) ≤ ((L0741Cq i).toQ : ℝ) := by
  intro i
  have h : (L0741Lo i).toQ ≤ (L0741Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0741Hhi : ∀ i, ((L0741Cq i).toQ : ℝ) ≤ ((L0741Hi i).toQ : ℝ) := by
  intro i
  have h : (L0741Cq i).toQ ≤ (L0741Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0741Hwlo : ∀ i, ((L0741Cq i).toQ : ℝ) - ((L0741Lo i).toQ : ℝ) ≤ ((L0741Wq i).toQ : ℝ) := by
  intro i
  have h : (L0741Cq i).toQ - (L0741Lo i).toQ ≤ (L0741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0741Hwhi : ∀ i, ((L0741Hi i).toQ : ℝ) - ((L0741Cq i).toQ : ℝ) ≤ ((L0741Wq i).toQ : ℝ) := by
  intro i
  have h : (L0741Hi i).toQ - (L0741Cq i).toQ ≤ (L0741Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0741Ctx : NLCtx L0741Cert :=
  mkCtx L0741Cert L0741Hlo L0741Hhi L0741Hwlo L0741Hwhi

/-- **The packed terminal accepts `L0741`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0741Term : pCheckTerm L0741W L0741Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0741TermPos : ∀ x ∈ L0741Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0741Ctx) L0741W_le L0741W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0741Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0741Shape pshapes_len)
    L0741Shape hpos hfoldPS L0741Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0741Bank {x : Fin 6 → ℝ} (hx : x ∈ L0741Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0741TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0742 -/

def L0742Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0742Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0742Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0742Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0742Cert : NLICert6 := mkRad2Cert L0742Lo L0742Hi L0742Cq L0742Wq

def L0742W : Fin 6 → PInt := rad2W L0742Cert

theorem L0742W_le : ∀ i, (L0742Cert.wq i).toQ ≤ (L0742W i).toQ := rad2W_le _

theorem L0742W_nonneg : ∀ i, 0 ≤ (L0742Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0742Wq i).toQ := by fin_cases i <;> norm_num [L0742Wq, QR.toQ]
  exact h

theorem L0742Shape : L0742Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0742Hlo : ∀ i, ((L0742Lo i).toQ : ℝ) ≤ ((L0742Cq i).toQ : ℝ) := by
  intro i
  have h : (L0742Lo i).toQ ≤ (L0742Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0742Hhi : ∀ i, ((L0742Cq i).toQ : ℝ) ≤ ((L0742Hi i).toQ : ℝ) := by
  intro i
  have h : (L0742Cq i).toQ ≤ (L0742Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0742Hwlo : ∀ i, ((L0742Cq i).toQ : ℝ) - ((L0742Lo i).toQ : ℝ) ≤ ((L0742Wq i).toQ : ℝ) := by
  intro i
  have h : (L0742Cq i).toQ - (L0742Lo i).toQ ≤ (L0742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0742Hwhi : ∀ i, ((L0742Hi i).toQ : ℝ) - ((L0742Cq i).toQ : ℝ) ≤ ((L0742Wq i).toQ : ℝ) := by
  intro i
  have h : (L0742Hi i).toQ - (L0742Cq i).toQ ≤ (L0742Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0742Ctx : NLCtx L0742Cert :=
  mkCtx L0742Cert L0742Hlo L0742Hhi L0742Hwlo L0742Hwhi

/-- **The packed terminal accepts `L0742`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0742Term : pCheckTerm L0742W L0742Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0742TermPos : ∀ x ∈ L0742Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0742Ctx) L0742W_le L0742W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0742Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0742Shape pshapes_len)
    L0742Shape hpos hfoldPS L0742Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0742Bank {x : Fin 6 → ℝ} (hx : x ∈ L0742Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0742TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0743 -/

def L0743Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0743Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0743Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0743Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0743Cert : NLICert6 := mkRad2Cert L0743Lo L0743Hi L0743Cq L0743Wq

def L0743W : Fin 6 → PInt := rad2W L0743Cert

theorem L0743W_le : ∀ i, (L0743Cert.wq i).toQ ≤ (L0743W i).toQ := rad2W_le _

theorem L0743W_nonneg : ∀ i, 0 ≤ (L0743Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0743Wq i).toQ := by fin_cases i <;> norm_num [L0743Wq, QR.toQ]
  exact h

theorem L0743Shape : L0743Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0743Hlo : ∀ i, ((L0743Lo i).toQ : ℝ) ≤ ((L0743Cq i).toQ : ℝ) := by
  intro i
  have h : (L0743Lo i).toQ ≤ (L0743Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0743Hhi : ∀ i, ((L0743Cq i).toQ : ℝ) ≤ ((L0743Hi i).toQ : ℝ) := by
  intro i
  have h : (L0743Cq i).toQ ≤ (L0743Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0743Hwlo : ∀ i, ((L0743Cq i).toQ : ℝ) - ((L0743Lo i).toQ : ℝ) ≤ ((L0743Wq i).toQ : ℝ) := by
  intro i
  have h : (L0743Cq i).toQ - (L0743Lo i).toQ ≤ (L0743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0743Hwhi : ∀ i, ((L0743Hi i).toQ : ℝ) - ((L0743Cq i).toQ : ℝ) ≤ ((L0743Wq i).toQ : ℝ) := by
  intro i
  have h : (L0743Hi i).toQ - (L0743Cq i).toQ ≤ (L0743Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0743Ctx : NLCtx L0743Cert :=
  mkCtx L0743Cert L0743Hlo L0743Hhi L0743Hwlo L0743Hwhi

/-- **The packed terminal accepts `L0743`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0743Term : pCheckTerm L0743W L0743Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0743TermPos : ∀ x ∈ L0743Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0743Ctx) L0743W_le L0743W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0743Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0743Shape pshapes_len)
    L0743Shape hpos hfoldPS L0743Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0743Bank {x : Fin 6 → ℝ} (hx : x ∈ L0743Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0743TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0744 -/

def L0744Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0744Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0744Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0744Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0744Cert : NLICert6 := mkRad2Cert L0744Lo L0744Hi L0744Cq L0744Wq

def L0744W : Fin 6 → PInt := rad2W L0744Cert

theorem L0744W_le : ∀ i, (L0744Cert.wq i).toQ ≤ (L0744W i).toQ := rad2W_le _

theorem L0744W_nonneg : ∀ i, 0 ≤ (L0744Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0744Wq i).toQ := by fin_cases i <;> norm_num [L0744Wq, QR.toQ]
  exact h

theorem L0744Shape : L0744Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0744Hlo : ∀ i, ((L0744Lo i).toQ : ℝ) ≤ ((L0744Cq i).toQ : ℝ) := by
  intro i
  have h : (L0744Lo i).toQ ≤ (L0744Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0744Hhi : ∀ i, ((L0744Cq i).toQ : ℝ) ≤ ((L0744Hi i).toQ : ℝ) := by
  intro i
  have h : (L0744Cq i).toQ ≤ (L0744Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0744Hwlo : ∀ i, ((L0744Cq i).toQ : ℝ) - ((L0744Lo i).toQ : ℝ) ≤ ((L0744Wq i).toQ : ℝ) := by
  intro i
  have h : (L0744Cq i).toQ - (L0744Lo i).toQ ≤ (L0744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0744Hwhi : ∀ i, ((L0744Hi i).toQ : ℝ) - ((L0744Cq i).toQ : ℝ) ≤ ((L0744Wq i).toQ : ℝ) := by
  intro i
  have h : (L0744Hi i).toQ - (L0744Cq i).toQ ≤ (L0744Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0744Ctx : NLCtx L0744Cert :=
  mkCtx L0744Cert L0744Hlo L0744Hhi L0744Hwlo L0744Hwhi

/-- **The packed terminal accepts `L0744`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0744Term : pCheckTerm L0744W L0744Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0744TermPos : ∀ x ∈ L0744Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0744Ctx) L0744W_le L0744W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0744Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0744Shape pshapes_len)
    L0744Shape hpos hfoldPS L0744Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0744Bank {x : Fin 6 → ℝ} (hx : x ∈ L0744Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0744TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0745 -/

def L0745Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(2 : Int), 0⟩, ⟨(102897 : Int), 49999⟩]
def L0745Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L0745Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(202897 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0745Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0745Cert : NLICert6 := mkRad2Cert L0745Lo L0745Hi L0745Cq L0745Wq

def L0745W : Fin 6 → PInt := rad2W L0745Cert

theorem L0745W_le : ∀ i, (L0745Cert.wq i).toQ ≤ (L0745W i).toQ := rad2W_le _

theorem L0745W_nonneg : ∀ i, 0 ≤ (L0745Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0745Wq i).toQ := by fin_cases i <;> norm_num [L0745Wq, QR.toQ]
  exact h

theorem L0745Shape : L0745Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0745Hlo : ∀ i, ((L0745Lo i).toQ : ℝ) ≤ ((L0745Cq i).toQ : ℝ) := by
  intro i
  have h : (L0745Lo i).toQ ≤ (L0745Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0745Hhi : ∀ i, ((L0745Cq i).toQ : ℝ) ≤ ((L0745Hi i).toQ : ℝ) := by
  intro i
  have h : (L0745Cq i).toQ ≤ (L0745Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0745Hwlo : ∀ i, ((L0745Cq i).toQ : ℝ) - ((L0745Lo i).toQ : ℝ) ≤ ((L0745Wq i).toQ : ℝ) := by
  intro i
  have h : (L0745Cq i).toQ - (L0745Lo i).toQ ≤ (L0745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0745Hwhi : ∀ i, ((L0745Hi i).toQ : ℝ) - ((L0745Cq i).toQ : ℝ) ≤ ((L0745Wq i).toQ : ℝ) := by
  intro i
  have h : (L0745Hi i).toQ - (L0745Cq i).toQ ≤ (L0745Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0745Ctx : NLCtx L0745Cert :=
  mkCtx L0745Cert L0745Hlo L0745Hhi L0745Hwlo L0745Hwhi

/-- **The packed terminal accepts `L0745`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0745Term : pCheckTerm L0745W L0745Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0745TermPos : ∀ x ∈ L0745Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0745Ctx) L0745W_le L0745W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0745Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0745Shape pshapes_len)
    L0745Shape hpos hfoldPS L0745Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0745Bank {x : Fin 6 → ℝ} (hx : x ∈ L0745Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0745TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0746 -/

def L0746Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0746Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0746Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0746Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0746Cert : NLICert6 := mkRad2Cert L0746Lo L0746Hi L0746Cq L0746Wq

def L0746W : Fin 6 → PInt := rad2W L0746Cert

theorem L0746W_le : ∀ i, (L0746Cert.wq i).toQ ≤ (L0746W i).toQ := rad2W_le _

theorem L0746W_nonneg : ∀ i, 0 ≤ (L0746Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0746Wq i).toQ := by fin_cases i <;> norm_num [L0746Wq, QR.toQ]
  exact h

theorem L0746Shape : L0746Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0746Hlo : ∀ i, ((L0746Lo i).toQ : ℝ) ≤ ((L0746Cq i).toQ : ℝ) := by
  intro i
  have h : (L0746Lo i).toQ ≤ (L0746Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0746Hhi : ∀ i, ((L0746Cq i).toQ : ℝ) ≤ ((L0746Hi i).toQ : ℝ) := by
  intro i
  have h : (L0746Cq i).toQ ≤ (L0746Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0746Hwlo : ∀ i, ((L0746Cq i).toQ : ℝ) - ((L0746Lo i).toQ : ℝ) ≤ ((L0746Wq i).toQ : ℝ) := by
  intro i
  have h : (L0746Cq i).toQ - (L0746Lo i).toQ ≤ (L0746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0746Hwhi : ∀ i, ((L0746Hi i).toQ : ℝ) - ((L0746Cq i).toQ : ℝ) ≤ ((L0746Wq i).toQ : ℝ) := by
  intro i
  have h : (L0746Hi i).toQ - (L0746Cq i).toQ ≤ (L0746Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0746Ctx : NLCtx L0746Cert :=
  mkCtx L0746Cert L0746Hlo L0746Hhi L0746Hwlo L0746Hwhi

/-- **The packed terminal accepts `L0746`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0746Term : pCheckTerm L0746W L0746Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0746TermPos : ∀ x ∈ L0746Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0746Ctx) L0746W_le L0746W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0746Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0746Shape pshapes_len)
    L0746Shape hpos hfoldPS L0746Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0746Bank {x : Fin 6 → ℝ} (hx : x ∈ L0746Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0746TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0747 -/

def L0747Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0747Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0747Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0747Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0747Cert : NLICert6 := mkRad2Cert L0747Lo L0747Hi L0747Cq L0747Wq

def L0747W : Fin 6 → PInt := rad2W L0747Cert

theorem L0747W_le : ∀ i, (L0747Cert.wq i).toQ ≤ (L0747W i).toQ := rad2W_le _

theorem L0747W_nonneg : ∀ i, 0 ≤ (L0747Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0747Wq i).toQ := by fin_cases i <;> norm_num [L0747Wq, QR.toQ]
  exact h

theorem L0747Shape : L0747Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0747Hlo : ∀ i, ((L0747Lo i).toQ : ℝ) ≤ ((L0747Cq i).toQ : ℝ) := by
  intro i
  have h : (L0747Lo i).toQ ≤ (L0747Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0747Hhi : ∀ i, ((L0747Cq i).toQ : ℝ) ≤ ((L0747Hi i).toQ : ℝ) := by
  intro i
  have h : (L0747Cq i).toQ ≤ (L0747Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0747Hwlo : ∀ i, ((L0747Cq i).toQ : ℝ) - ((L0747Lo i).toQ : ℝ) ≤ ((L0747Wq i).toQ : ℝ) := by
  intro i
  have h : (L0747Cq i).toQ - (L0747Lo i).toQ ≤ (L0747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0747Hwhi : ∀ i, ((L0747Hi i).toQ : ℝ) - ((L0747Cq i).toQ : ℝ) ≤ ((L0747Wq i).toQ : ℝ) := by
  intro i
  have h : (L0747Hi i).toQ - (L0747Cq i).toQ ≤ (L0747Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0747Ctx : NLCtx L0747Cert :=
  mkCtx L0747Cert L0747Hlo L0747Hhi L0747Hwlo L0747Hwhi

/-- **The packed terminal accepts `L0747`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0747Term : pCheckTerm L0747W L0747Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0747TermPos : ∀ x ∈ L0747Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0747Ctx) L0747W_le L0747W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0747Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0747Shape pshapes_len)
    L0747Shape hpos hfoldPS L0747Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0747Bank {x : Fin 6 → ℝ} (hx : x ∈ L0747Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0747TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0748 -/

def L0748Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0748Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0748Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0748Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0748Cert : NLICert6 := mkRad2Cert L0748Lo L0748Hi L0748Cq L0748Wq

def L0748W : Fin 6 → PInt := rad2W L0748Cert

theorem L0748W_le : ∀ i, (L0748Cert.wq i).toQ ≤ (L0748W i).toQ := rad2W_le _

theorem L0748W_nonneg : ∀ i, 0 ≤ (L0748Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0748Wq i).toQ := by fin_cases i <;> norm_num [L0748Wq, QR.toQ]
  exact h

theorem L0748Shape : L0748Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0748Hlo : ∀ i, ((L0748Lo i).toQ : ℝ) ≤ ((L0748Cq i).toQ : ℝ) := by
  intro i
  have h : (L0748Lo i).toQ ≤ (L0748Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0748Hhi : ∀ i, ((L0748Cq i).toQ : ℝ) ≤ ((L0748Hi i).toQ : ℝ) := by
  intro i
  have h : (L0748Cq i).toQ ≤ (L0748Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0748Hwlo : ∀ i, ((L0748Cq i).toQ : ℝ) - ((L0748Lo i).toQ : ℝ) ≤ ((L0748Wq i).toQ : ℝ) := by
  intro i
  have h : (L0748Cq i).toQ - (L0748Lo i).toQ ≤ (L0748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0748Hwhi : ∀ i, ((L0748Hi i).toQ : ℝ) - ((L0748Cq i).toQ : ℝ) ≤ ((L0748Wq i).toQ : ℝ) := by
  intro i
  have h : (L0748Hi i).toQ - (L0748Cq i).toQ ≤ (L0748Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0748Ctx : NLCtx L0748Cert :=
  mkCtx L0748Cert L0748Hlo L0748Hhi L0748Hwlo L0748Hwhi

/-- **The packed terminal accepts `L0748`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0748Term : pCheckTerm L0748W L0748Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0748TermPos : ∀ x ∈ L0748Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0748Ctx) L0748W_le L0748W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0748Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0748Shape pshapes_len)
    L0748Shape hpos hfoldPS L0748Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0748Bank {x : Fin 6 → ℝ} (hx : x ∈ L0748Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0748TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0749 -/

def L0749Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0749Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0749Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0749Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0749Cert : NLICert6 := mkRad2Cert L0749Lo L0749Hi L0749Cq L0749Wq

def L0749W : Fin 6 → PInt := rad2W L0749Cert

theorem L0749W_le : ∀ i, (L0749Cert.wq i).toQ ≤ (L0749W i).toQ := rad2W_le _

theorem L0749W_nonneg : ∀ i, 0 ≤ (L0749Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0749Wq i).toQ := by fin_cases i <;> norm_num [L0749Wq, QR.toQ]
  exact h

theorem L0749Shape : L0749Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0749Hlo : ∀ i, ((L0749Lo i).toQ : ℝ) ≤ ((L0749Cq i).toQ : ℝ) := by
  intro i
  have h : (L0749Lo i).toQ ≤ (L0749Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0749Hhi : ∀ i, ((L0749Cq i).toQ : ℝ) ≤ ((L0749Hi i).toQ : ℝ) := by
  intro i
  have h : (L0749Cq i).toQ ≤ (L0749Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0749Hwlo : ∀ i, ((L0749Cq i).toQ : ℝ) - ((L0749Lo i).toQ : ℝ) ≤ ((L0749Wq i).toQ : ℝ) := by
  intro i
  have h : (L0749Cq i).toQ - (L0749Lo i).toQ ≤ (L0749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0749Hwhi : ∀ i, ((L0749Hi i).toQ : ℝ) - ((L0749Cq i).toQ : ℝ) ≤ ((L0749Wq i).toQ : ℝ) := by
  intro i
  have h : (L0749Hi i).toQ - (L0749Cq i).toQ ≤ (L0749Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0749Ctx : NLCtx L0749Cert :=
  mkCtx L0749Cert L0749Hlo L0749Hhi L0749Hwlo L0749Hwhi

/-- **The packed terminal accepts `L0749`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0749Term : pCheckTerm L0749W L0749Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0749TermPos : ∀ x ∈ L0749Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0749Ctx) L0749W_le L0749W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0749Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0749Shape pshapes_len)
    L0749Shape hpos hfoldPS L0749Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0749Bank {x : Fin 6 → ℝ} (hx : x ∈ L0749Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0749TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0750 -/

def L0750Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0750Hi : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0750Cq : Fin 6 → QR := ![⟨(198953 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0750Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0750Cert : NLICert6 := mkRad2Cert L0750Lo L0750Hi L0750Cq L0750Wq

def L0750W : Fin 6 → PInt := rad2W L0750Cert

theorem L0750W_le : ∀ i, (L0750Cert.wq i).toQ ≤ (L0750W i).toQ := rad2W_le _

theorem L0750W_nonneg : ∀ i, 0 ≤ (L0750Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0750Wq i).toQ := by fin_cases i <;> norm_num [L0750Wq, QR.toQ]
  exact h

theorem L0750Shape : L0750Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0750Hlo : ∀ i, ((L0750Lo i).toQ : ℝ) ≤ ((L0750Cq i).toQ : ℝ) := by
  intro i
  have h : (L0750Lo i).toQ ≤ (L0750Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0750Hhi : ∀ i, ((L0750Cq i).toQ : ℝ) ≤ ((L0750Hi i).toQ : ℝ) := by
  intro i
  have h : (L0750Cq i).toQ ≤ (L0750Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0750Hwlo : ∀ i, ((L0750Cq i).toQ : ℝ) - ((L0750Lo i).toQ : ℝ) ≤ ((L0750Wq i).toQ : ℝ) := by
  intro i
  have h : (L0750Cq i).toQ - (L0750Lo i).toQ ≤ (L0750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0750Hwhi : ∀ i, ((L0750Hi i).toQ : ℝ) - ((L0750Cq i).toQ : ℝ) ≤ ((L0750Wq i).toQ : ℝ) := by
  intro i
  have h : (L0750Hi i).toQ - (L0750Cq i).toQ ≤ (L0750Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0750Ctx : NLCtx L0750Cert :=
  mkCtx L0750Cert L0750Hlo L0750Hhi L0750Hwlo L0750Hwhi

/-- **The packed terminal accepts `L0750`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0750Term : pCheckTerm L0750W L0750Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0750TermPos : ∀ x ∈ L0750Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0750Ctx) L0750W_le L0750W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0750Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0750Shape pshapes_len)
    L0750Shape hpos hfoldPS L0750Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0750Bank {x : Fin 6 → ℝ} (hx : x ∈ L0750Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0750TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L0751 -/

def L0751Lo : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L0751Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L0751Cq : Fin 6 → QR := ![⟨(202699 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(208691 : Int), 99999⟩]
def L0751Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L0751Cert : NLICert6 := mkRad2Cert L0751Lo L0751Hi L0751Cq L0751Wq

def L0751W : Fin 6 → PInt := rad2W L0751Cert

theorem L0751W_le : ∀ i, (L0751Cert.wq i).toQ ≤ (L0751W i).toQ := rad2W_le _

theorem L0751W_nonneg : ∀ i, 0 ≤ (L0751Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L0751Wq i).toQ := by fin_cases i <;> norm_num [L0751Wq, QR.toQ]
  exact h

theorem L0751Shape : L0751Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L0751Hlo : ∀ i, ((L0751Lo i).toQ : ℝ) ≤ ((L0751Cq i).toQ : ℝ) := by
  intro i
  have h : (L0751Lo i).toQ ≤ (L0751Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0751Hhi : ∀ i, ((L0751Cq i).toQ : ℝ) ≤ ((L0751Hi i).toQ : ℝ) := by
  intro i
  have h : (L0751Cq i).toQ ≤ (L0751Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0751Hwlo : ∀ i, ((L0751Cq i).toQ : ℝ) - ((L0751Lo i).toQ : ℝ) ≤ ((L0751Wq i).toQ : ℝ) := by
  intro i
  have h : (L0751Cq i).toQ - (L0751Lo i).toQ ≤ (L0751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L0751Hwhi : ∀ i, ((L0751Hi i).toQ : ℝ) - ((L0751Cq i).toQ : ℝ) ≤ ((L0751Wq i).toQ : ℝ) := by
  intro i
  have h : (L0751Hi i).toQ - (L0751Cq i).toQ ≤ (L0751Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L0751Ctx : NLCtx L0751Cert :=
  mkCtx L0751Cert L0751Hlo L0751Hhi L0751Hwlo L0751Hwhi

/-- **The packed terminal accepts `L0751`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L0751Term : pCheckTerm L0751W L0751Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L0751TermPos : ∀ x ∈ L0751Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L0751Ctx) L0751W_le L0751W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L0751Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L0751Shape pshapes_len)
    L0751Shape hpos hfoldPS L0751Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L0751Bank {x : Fin 6 → ℝ} (hx : x ∈ L0751Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L0751TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
