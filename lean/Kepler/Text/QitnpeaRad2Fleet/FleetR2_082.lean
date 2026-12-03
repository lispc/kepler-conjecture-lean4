/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_082 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1312 -/

def L1312Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1312Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1312Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1312Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1312Cert : NLICert6 := mkRad2Cert L1312Lo L1312Hi L1312Cq L1312Wq

def L1312W : Fin 6 → PInt := rad2W L1312Cert

theorem L1312W_le : ∀ i, (L1312Cert.wq i).toQ ≤ (L1312W i).toQ := rad2W_le _

theorem L1312W_nonneg : ∀ i, 0 ≤ (L1312Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1312Wq i).toQ := by fin_cases i <;> norm_num [L1312Wq, QR.toQ]
  exact h

theorem L1312Shape : L1312Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1312Hlo : ∀ i, ((L1312Lo i).toQ : ℝ) ≤ ((L1312Cq i).toQ : ℝ) := by
  intro i
  have h : (L1312Lo i).toQ ≤ (L1312Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1312Hhi : ∀ i, ((L1312Cq i).toQ : ℝ) ≤ ((L1312Hi i).toQ : ℝ) := by
  intro i
  have h : (L1312Cq i).toQ ≤ (L1312Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1312Hwlo : ∀ i, ((L1312Cq i).toQ : ℝ) - ((L1312Lo i).toQ : ℝ) ≤ ((L1312Wq i).toQ : ℝ) := by
  intro i
  have h : (L1312Cq i).toQ - (L1312Lo i).toQ ≤ (L1312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1312Hwhi : ∀ i, ((L1312Hi i).toQ : ℝ) - ((L1312Cq i).toQ : ℝ) ≤ ((L1312Wq i).toQ : ℝ) := by
  intro i
  have h : (L1312Hi i).toQ - (L1312Cq i).toQ ≤ (L1312Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1312Ctx : NLCtx L1312Cert :=
  mkCtx L1312Cert L1312Hlo L1312Hhi L1312Hwlo L1312Hwhi

/-- **The packed terminal accepts `L1312`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1312Term : pCheckTerm L1312W L1312Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1312TermPos : ∀ x ∈ L1312Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1312Ctx) L1312W_le L1312W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1312Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1312Shape pshapes_len)
    L1312Shape hpos hfoldPS L1312Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1312Bank {x : Fin 6 → ℝ} (hx : x ∈ L1312Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1312TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1313 -/

def L1313Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1313Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1313Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1313Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1313Cert : NLICert6 := mkRad2Cert L1313Lo L1313Hi L1313Cq L1313Wq

def L1313W : Fin 6 → PInt := rad2W L1313Cert

theorem L1313W_le : ∀ i, (L1313Cert.wq i).toQ ≤ (L1313W i).toQ := rad2W_le _

theorem L1313W_nonneg : ∀ i, 0 ≤ (L1313Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1313Wq i).toQ := by fin_cases i <;> norm_num [L1313Wq, QR.toQ]
  exact h

theorem L1313Shape : L1313Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1313Hlo : ∀ i, ((L1313Lo i).toQ : ℝ) ≤ ((L1313Cq i).toQ : ℝ) := by
  intro i
  have h : (L1313Lo i).toQ ≤ (L1313Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1313Hhi : ∀ i, ((L1313Cq i).toQ : ℝ) ≤ ((L1313Hi i).toQ : ℝ) := by
  intro i
  have h : (L1313Cq i).toQ ≤ (L1313Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1313Hwlo : ∀ i, ((L1313Cq i).toQ : ℝ) - ((L1313Lo i).toQ : ℝ) ≤ ((L1313Wq i).toQ : ℝ) := by
  intro i
  have h : (L1313Cq i).toQ - (L1313Lo i).toQ ≤ (L1313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1313Hwhi : ∀ i, ((L1313Hi i).toQ : ℝ) - ((L1313Cq i).toQ : ℝ) ≤ ((L1313Wq i).toQ : ℝ) := by
  intro i
  have h : (L1313Hi i).toQ - (L1313Cq i).toQ ≤ (L1313Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1313Ctx : NLCtx L1313Cert :=
  mkCtx L1313Cert L1313Hlo L1313Hhi L1313Hwlo L1313Hwhi

/-- **The packed terminal accepts `L1313`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1313Term : pCheckTerm L1313W L1313Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1313TermPos : ∀ x ∈ L1313Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1313Ctx) L1313W_le L1313W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1313Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1313Shape pshapes_len)
    L1313Shape hpos hfoldPS L1313Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1313Bank {x : Fin 6 → ℝ} (hx : x ∈ L1313Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1313TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1314 -/

def L1314Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1314Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1314Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1314Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1314Cert : NLICert6 := mkRad2Cert L1314Lo L1314Hi L1314Cq L1314Wq

def L1314W : Fin 6 → PInt := rad2W L1314Cert

theorem L1314W_le : ∀ i, (L1314Cert.wq i).toQ ≤ (L1314W i).toQ := rad2W_le _

theorem L1314W_nonneg : ∀ i, 0 ≤ (L1314Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1314Wq i).toQ := by fin_cases i <;> norm_num [L1314Wq, QR.toQ]
  exact h

theorem L1314Shape : L1314Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1314Hlo : ∀ i, ((L1314Lo i).toQ : ℝ) ≤ ((L1314Cq i).toQ : ℝ) := by
  intro i
  have h : (L1314Lo i).toQ ≤ (L1314Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1314Hhi : ∀ i, ((L1314Cq i).toQ : ℝ) ≤ ((L1314Hi i).toQ : ℝ) := by
  intro i
  have h : (L1314Cq i).toQ ≤ (L1314Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1314Hwlo : ∀ i, ((L1314Cq i).toQ : ℝ) - ((L1314Lo i).toQ : ℝ) ≤ ((L1314Wq i).toQ : ℝ) := by
  intro i
  have h : (L1314Cq i).toQ - (L1314Lo i).toQ ≤ (L1314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1314Hwhi : ∀ i, ((L1314Hi i).toQ : ℝ) - ((L1314Cq i).toQ : ℝ) ≤ ((L1314Wq i).toQ : ℝ) := by
  intro i
  have h : (L1314Hi i).toQ - (L1314Cq i).toQ ≤ (L1314Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1314Ctx : NLCtx L1314Cert :=
  mkCtx L1314Cert L1314Hlo L1314Hhi L1314Hwlo L1314Hwhi

/-- **The packed terminal accepts `L1314`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1314Term : pCheckTerm L1314W L1314Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1314TermPos : ∀ x ∈ L1314Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1314Ctx) L1314W_le L1314W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1314Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1314Shape pshapes_len)
    L1314Shape hpos hfoldPS L1314Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1314Bank {x : Fin 6 → ℝ} (hx : x ∈ L1314Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1314TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1315 -/

def L1315Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1315Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1315Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1315Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1315Cert : NLICert6 := mkRad2Cert L1315Lo L1315Hi L1315Cq L1315Wq

def L1315W : Fin 6 → PInt := rad2W L1315Cert

theorem L1315W_le : ∀ i, (L1315Cert.wq i).toQ ≤ (L1315W i).toQ := rad2W_le _

theorem L1315W_nonneg : ∀ i, 0 ≤ (L1315Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1315Wq i).toQ := by fin_cases i <;> norm_num [L1315Wq, QR.toQ]
  exact h

theorem L1315Shape : L1315Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1315Hlo : ∀ i, ((L1315Lo i).toQ : ℝ) ≤ ((L1315Cq i).toQ : ℝ) := by
  intro i
  have h : (L1315Lo i).toQ ≤ (L1315Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1315Hhi : ∀ i, ((L1315Cq i).toQ : ℝ) ≤ ((L1315Hi i).toQ : ℝ) := by
  intro i
  have h : (L1315Cq i).toQ ≤ (L1315Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1315Hwlo : ∀ i, ((L1315Cq i).toQ : ℝ) - ((L1315Lo i).toQ : ℝ) ≤ ((L1315Wq i).toQ : ℝ) := by
  intro i
  have h : (L1315Cq i).toQ - (L1315Lo i).toQ ≤ (L1315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1315Hwhi : ∀ i, ((L1315Hi i).toQ : ℝ) - ((L1315Cq i).toQ : ℝ) ≤ ((L1315Wq i).toQ : ℝ) := by
  intro i
  have h : (L1315Hi i).toQ - (L1315Cq i).toQ ≤ (L1315Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1315Ctx : NLCtx L1315Cert :=
  mkCtx L1315Cert L1315Hlo L1315Hhi L1315Hwlo L1315Hwhi

/-- **The packed terminal accepts `L1315`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1315Term : pCheckTerm L1315W L1315Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1315TermPos : ∀ x ∈ L1315Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1315Ctx) L1315W_le L1315W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1315Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1315Shape pshapes_len)
    L1315Shape hpos hfoldPS L1315Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1315Bank {x : Fin 6 → ℝ} (hx : x ∈ L1315Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1315TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1316 -/

def L1316Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1316Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1316Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1316Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1316Cert : NLICert6 := mkRad2Cert L1316Lo L1316Hi L1316Cq L1316Wq

def L1316W : Fin 6 → PInt := rad2W L1316Cert

theorem L1316W_le : ∀ i, (L1316Cert.wq i).toQ ≤ (L1316W i).toQ := rad2W_le _

theorem L1316W_nonneg : ∀ i, 0 ≤ (L1316Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1316Wq i).toQ := by fin_cases i <;> norm_num [L1316Wq, QR.toQ]
  exact h

theorem L1316Shape : L1316Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1316Hlo : ∀ i, ((L1316Lo i).toQ : ℝ) ≤ ((L1316Cq i).toQ : ℝ) := by
  intro i
  have h : (L1316Lo i).toQ ≤ (L1316Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1316Hhi : ∀ i, ((L1316Cq i).toQ : ℝ) ≤ ((L1316Hi i).toQ : ℝ) := by
  intro i
  have h : (L1316Cq i).toQ ≤ (L1316Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1316Hwlo : ∀ i, ((L1316Cq i).toQ : ℝ) - ((L1316Lo i).toQ : ℝ) ≤ ((L1316Wq i).toQ : ℝ) := by
  intro i
  have h : (L1316Cq i).toQ - (L1316Lo i).toQ ≤ (L1316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1316Hwhi : ∀ i, ((L1316Hi i).toQ : ℝ) - ((L1316Cq i).toQ : ℝ) ≤ ((L1316Wq i).toQ : ℝ) := by
  intro i
  have h : (L1316Hi i).toQ - (L1316Cq i).toQ ≤ (L1316Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1316Ctx : NLCtx L1316Cert :=
  mkCtx L1316Cert L1316Hlo L1316Hhi L1316Hwlo L1316Hwhi

/-- **The packed terminal accepts `L1316`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1316Term : pCheckTerm L1316W L1316Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1316TermPos : ∀ x ∈ L1316Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1316Ctx) L1316W_le L1316W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1316Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1316Shape pshapes_len)
    L1316Shape hpos hfoldPS L1316Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1316Bank {x : Fin 6 → ℝ} (hx : x ∈ L1316Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1316TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1317 -/

def L1317Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1317Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1317Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1317Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1317Cert : NLICert6 := mkRad2Cert L1317Lo L1317Hi L1317Cq L1317Wq

def L1317W : Fin 6 → PInt := rad2W L1317Cert

theorem L1317W_le : ∀ i, (L1317Cert.wq i).toQ ≤ (L1317W i).toQ := rad2W_le _

theorem L1317W_nonneg : ∀ i, 0 ≤ (L1317Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1317Wq i).toQ := by fin_cases i <;> norm_num [L1317Wq, QR.toQ]
  exact h

theorem L1317Shape : L1317Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1317Hlo : ∀ i, ((L1317Lo i).toQ : ℝ) ≤ ((L1317Cq i).toQ : ℝ) := by
  intro i
  have h : (L1317Lo i).toQ ≤ (L1317Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1317Hhi : ∀ i, ((L1317Cq i).toQ : ℝ) ≤ ((L1317Hi i).toQ : ℝ) := by
  intro i
  have h : (L1317Cq i).toQ ≤ (L1317Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1317Hwlo : ∀ i, ((L1317Cq i).toQ : ℝ) - ((L1317Lo i).toQ : ℝ) ≤ ((L1317Wq i).toQ : ℝ) := by
  intro i
  have h : (L1317Cq i).toQ - (L1317Lo i).toQ ≤ (L1317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1317Hwhi : ∀ i, ((L1317Hi i).toQ : ℝ) - ((L1317Cq i).toQ : ℝ) ≤ ((L1317Wq i).toQ : ℝ) := by
  intro i
  have h : (L1317Hi i).toQ - (L1317Cq i).toQ ≤ (L1317Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1317Ctx : NLCtx L1317Cert :=
  mkCtx L1317Cert L1317Hlo L1317Hhi L1317Hwlo L1317Hwhi

/-- **The packed terminal accepts `L1317`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1317Term : pCheckTerm L1317W L1317Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1317TermPos : ∀ x ∈ L1317Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1317Ctx) L1317W_le L1317W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1317Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1317Shape pshapes_len)
    L1317Shape hpos hfoldPS L1317Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1317Bank {x : Fin 6 → ℝ} (hx : x ∈ L1317Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1317TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1318 -/

def L1318Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1318Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1318Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1318Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1318Cert : NLICert6 := mkRad2Cert L1318Lo L1318Hi L1318Cq L1318Wq

def L1318W : Fin 6 → PInt := rad2W L1318Cert

theorem L1318W_le : ∀ i, (L1318Cert.wq i).toQ ≤ (L1318W i).toQ := rad2W_le _

theorem L1318W_nonneg : ∀ i, 0 ≤ (L1318Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1318Wq i).toQ := by fin_cases i <;> norm_num [L1318Wq, QR.toQ]
  exact h

theorem L1318Shape : L1318Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1318Hlo : ∀ i, ((L1318Lo i).toQ : ℝ) ≤ ((L1318Cq i).toQ : ℝ) := by
  intro i
  have h : (L1318Lo i).toQ ≤ (L1318Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1318Hhi : ∀ i, ((L1318Cq i).toQ : ℝ) ≤ ((L1318Hi i).toQ : ℝ) := by
  intro i
  have h : (L1318Cq i).toQ ≤ (L1318Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1318Hwlo : ∀ i, ((L1318Cq i).toQ : ℝ) - ((L1318Lo i).toQ : ℝ) ≤ ((L1318Wq i).toQ : ℝ) := by
  intro i
  have h : (L1318Cq i).toQ - (L1318Lo i).toQ ≤ (L1318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1318Hwhi : ∀ i, ((L1318Hi i).toQ : ℝ) - ((L1318Cq i).toQ : ℝ) ≤ ((L1318Wq i).toQ : ℝ) := by
  intro i
  have h : (L1318Hi i).toQ - (L1318Cq i).toQ ≤ (L1318Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1318Ctx : NLCtx L1318Cert :=
  mkCtx L1318Cert L1318Hlo L1318Hhi L1318Hwlo L1318Hwhi

/-- **The packed terminal accepts `L1318`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1318Term : pCheckTerm L1318W L1318Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1318TermPos : ∀ x ∈ L1318Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1318Ctx) L1318W_le L1318W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1318Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1318Shape pshapes_len)
    L1318Shape hpos hfoldPS L1318Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1318Bank {x : Fin 6 → ℝ} (hx : x ∈ L1318Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1318TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1319 -/

def L1319Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(2 : Int), 0⟩]
def L1319Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(102897 : Int), 49999⟩]
def L1319Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202897 : Int), 99999⟩]
def L1319Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1319Cert : NLICert6 := mkRad2Cert L1319Lo L1319Hi L1319Cq L1319Wq

def L1319W : Fin 6 → PInt := rad2W L1319Cert

theorem L1319W_le : ∀ i, (L1319Cert.wq i).toQ ≤ (L1319W i).toQ := rad2W_le _

theorem L1319W_nonneg : ∀ i, 0 ≤ (L1319Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1319Wq i).toQ := by fin_cases i <;> norm_num [L1319Wq, QR.toQ]
  exact h

theorem L1319Shape : L1319Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1319Hlo : ∀ i, ((L1319Lo i).toQ : ℝ) ≤ ((L1319Cq i).toQ : ℝ) := by
  intro i
  have h : (L1319Lo i).toQ ≤ (L1319Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1319Hhi : ∀ i, ((L1319Cq i).toQ : ℝ) ≤ ((L1319Hi i).toQ : ℝ) := by
  intro i
  have h : (L1319Cq i).toQ ≤ (L1319Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1319Hwlo : ∀ i, ((L1319Cq i).toQ : ℝ) - ((L1319Lo i).toQ : ℝ) ≤ ((L1319Wq i).toQ : ℝ) := by
  intro i
  have h : (L1319Cq i).toQ - (L1319Lo i).toQ ≤ (L1319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1319Hwhi : ∀ i, ((L1319Hi i).toQ : ℝ) - ((L1319Cq i).toQ : ℝ) ≤ ((L1319Wq i).toQ : ℝ) := by
  intro i
  have h : (L1319Hi i).toQ - (L1319Cq i).toQ ≤ (L1319Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1319Ctx : NLCtx L1319Cert :=
  mkCtx L1319Cert L1319Hlo L1319Hhi L1319Hwlo L1319Hwhi

/-- **The packed terminal accepts `L1319`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1319Term : pCheckTerm L1319W L1319Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1319TermPos : ∀ x ∈ L1319Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1319Ctx) L1319W_le L1319W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1319Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1319Shape pshapes_len)
    L1319Shape hpos hfoldPS L1319Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1319Bank {x : Fin 6 → ℝ} (hx : x ∈ L1319Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1319TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1320 -/

def L1320Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1320Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1320Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1320Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1320Cert : NLICert6 := mkRad2Cert L1320Lo L1320Hi L1320Cq L1320Wq

def L1320W : Fin 6 → PInt := rad2W L1320Cert

theorem L1320W_le : ∀ i, (L1320Cert.wq i).toQ ≤ (L1320W i).toQ := rad2W_le _

theorem L1320W_nonneg : ∀ i, 0 ≤ (L1320Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1320Wq i).toQ := by fin_cases i <;> norm_num [L1320Wq, QR.toQ]
  exact h

theorem L1320Shape : L1320Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1320Hlo : ∀ i, ((L1320Lo i).toQ : ℝ) ≤ ((L1320Cq i).toQ : ℝ) := by
  intro i
  have h : (L1320Lo i).toQ ≤ (L1320Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1320Hhi : ∀ i, ((L1320Cq i).toQ : ℝ) ≤ ((L1320Hi i).toQ : ℝ) := by
  intro i
  have h : (L1320Cq i).toQ ≤ (L1320Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1320Hwlo : ∀ i, ((L1320Cq i).toQ : ℝ) - ((L1320Lo i).toQ : ℝ) ≤ ((L1320Wq i).toQ : ℝ) := by
  intro i
  have h : (L1320Cq i).toQ - (L1320Lo i).toQ ≤ (L1320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1320Hwhi : ∀ i, ((L1320Hi i).toQ : ℝ) - ((L1320Cq i).toQ : ℝ) ≤ ((L1320Wq i).toQ : ℝ) := by
  intro i
  have h : (L1320Hi i).toQ - (L1320Cq i).toQ ≤ (L1320Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1320Ctx : NLCtx L1320Cert :=
  mkCtx L1320Cert L1320Hlo L1320Hhi L1320Hwlo L1320Hwhi

/-- **The packed terminal accepts `L1320`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1320Term : pCheckTerm L1320W L1320Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1320TermPos : ∀ x ∈ L1320Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1320Ctx) L1320W_le L1320W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1320Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1320Shape pshapes_len)
    L1320Shape hpos hfoldPS L1320Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1320Bank {x : Fin 6 → ℝ} (hx : x ∈ L1320Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1320TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1321 -/

def L1321Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1321Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(100413 : Int), 39999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1321Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(198953 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1321Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1321Cert : NLICert6 := mkRad2Cert L1321Lo L1321Hi L1321Cq L1321Wq

def L1321W : Fin 6 → PInt := rad2W L1321Cert

theorem L1321W_le : ∀ i, (L1321Cert.wq i).toQ ≤ (L1321W i).toQ := rad2W_le _

theorem L1321W_nonneg : ∀ i, 0 ≤ (L1321Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1321Wq i).toQ := by fin_cases i <;> norm_num [L1321Wq, QR.toQ]
  exact h

theorem L1321Shape : L1321Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1321Hlo : ∀ i, ((L1321Lo i).toQ : ℝ) ≤ ((L1321Cq i).toQ : ℝ) := by
  intro i
  have h : (L1321Lo i).toQ ≤ (L1321Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1321Hhi : ∀ i, ((L1321Cq i).toQ : ℝ) ≤ ((L1321Hi i).toQ : ℝ) := by
  intro i
  have h : (L1321Cq i).toQ ≤ (L1321Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1321Hwlo : ∀ i, ((L1321Cq i).toQ : ℝ) - ((L1321Lo i).toQ : ℝ) ≤ ((L1321Wq i).toQ : ℝ) := by
  intro i
  have h : (L1321Cq i).toQ - (L1321Lo i).toQ ≤ (L1321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1321Hwhi : ∀ i, ((L1321Hi i).toQ : ℝ) - ((L1321Cq i).toQ : ℝ) ≤ ((L1321Wq i).toQ : ℝ) := by
  intro i
  have h : (L1321Hi i).toQ - (L1321Cq i).toQ ≤ (L1321Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1321Ctx : NLCtx L1321Cert :=
  mkCtx L1321Cert L1321Hlo L1321Hhi L1321Hwlo L1321Hwhi

/-- **The packed terminal accepts `L1321`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1321Term : pCheckTerm L1321W L1321Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1321TermPos : ∀ x ∈ L1321Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1321Ctx) L1321W_le L1321W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1321Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1321Shape pshapes_len)
    L1321Shape hpos hfoldPS L1321Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1321Bank {x : Fin 6 → ℝ} (hx : x ∈ L1321Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1321TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1322 -/

def L1322Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(100413 : Int), 39999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1322Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1322Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(202699 : Int), 79999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1322Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 79999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1322Cert : NLICert6 := mkRad2Cert L1322Lo L1322Hi L1322Cq L1322Wq

def L1322W : Fin 6 → PInt := rad2W L1322Cert

theorem L1322W_le : ∀ i, (L1322Cert.wq i).toQ ≤ (L1322W i).toQ := rad2W_le _

theorem L1322W_nonneg : ∀ i, 0 ≤ (L1322Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1322Wq i).toQ := by fin_cases i <;> norm_num [L1322Wq, QR.toQ]
  exact h

theorem L1322Shape : L1322Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1322Hlo : ∀ i, ((L1322Lo i).toQ : ℝ) ≤ ((L1322Cq i).toQ : ℝ) := by
  intro i
  have h : (L1322Lo i).toQ ≤ (L1322Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1322Hhi : ∀ i, ((L1322Cq i).toQ : ℝ) ≤ ((L1322Hi i).toQ : ℝ) := by
  intro i
  have h : (L1322Cq i).toQ ≤ (L1322Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1322Hwlo : ∀ i, ((L1322Cq i).toQ : ℝ) - ((L1322Lo i).toQ : ℝ) ≤ ((L1322Wq i).toQ : ℝ) := by
  intro i
  have h : (L1322Cq i).toQ - (L1322Lo i).toQ ≤ (L1322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1322Hwhi : ∀ i, ((L1322Hi i).toQ : ℝ) - ((L1322Cq i).toQ : ℝ) ≤ ((L1322Wq i).toQ : ℝ) := by
  intro i
  have h : (L1322Hi i).toQ - (L1322Cq i).toQ ≤ (L1322Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1322Ctx : NLCtx L1322Cert :=
  mkCtx L1322Cert L1322Hlo L1322Hhi L1322Hwlo L1322Hwhi

/-- **The packed terminal accepts `L1322`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1322Term : pCheckTerm L1322W L1322Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1322TermPos : ∀ x ∈ L1322Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1322Ctx) L1322W_le L1322W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1322Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1322Shape pshapes_len)
    L1322Shape hpos hfoldPS L1322Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1322Bank {x : Fin 6 → ℝ} (hx : x ∈ L1322Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1322TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1323 -/

def L1323Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1323Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1323Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1323Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1323Cert : NLICert6 := mkRad2Cert L1323Lo L1323Hi L1323Cq L1323Wq

def L1323W : Fin 6 → PInt := rad2W L1323Cert

theorem L1323W_le : ∀ i, (L1323Cert.wq i).toQ ≤ (L1323W i).toQ := rad2W_le _

theorem L1323W_nonneg : ∀ i, 0 ≤ (L1323Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1323Wq i).toQ := by fin_cases i <;> norm_num [L1323Wq, QR.toQ]
  exact h

theorem L1323Shape : L1323Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1323Hlo : ∀ i, ((L1323Lo i).toQ : ℝ) ≤ ((L1323Cq i).toQ : ℝ) := by
  intro i
  have h : (L1323Lo i).toQ ≤ (L1323Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1323Hhi : ∀ i, ((L1323Cq i).toQ : ℝ) ≤ ((L1323Hi i).toQ : ℝ) := by
  intro i
  have h : (L1323Cq i).toQ ≤ (L1323Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1323Hwlo : ∀ i, ((L1323Cq i).toQ : ℝ) - ((L1323Lo i).toQ : ℝ) ≤ ((L1323Wq i).toQ : ℝ) := by
  intro i
  have h : (L1323Cq i).toQ - (L1323Lo i).toQ ≤ (L1323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1323Hwhi : ∀ i, ((L1323Hi i).toQ : ℝ) - ((L1323Cq i).toQ : ℝ) ≤ ((L1323Wq i).toQ : ℝ) := by
  intro i
  have h : (L1323Hi i).toQ - (L1323Cq i).toQ ≤ (L1323Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1323Ctx : NLCtx L1323Cert :=
  mkCtx L1323Cert L1323Hlo L1323Hhi L1323Hwlo L1323Hwhi

/-- **The packed terminal accepts `L1323`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1323Term : pCheckTerm L1323W L1323Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1323TermPos : ∀ x ∈ L1323Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1323Ctx) L1323W_le L1323W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1323Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1323Shape pshapes_len)
    L1323Shape hpos hfoldPS L1323Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1323Bank {x : Fin 6 → ℝ} (hx : x ∈ L1323Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1323TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1324 -/

def L1324Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(2 : Int), 0⟩]
def L1324Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(102897 : Int), 49999⟩]
def L1324Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(202897 : Int), 99999⟩]
def L1324Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1324Cert : NLICert6 := mkRad2Cert L1324Lo L1324Hi L1324Cq L1324Wq

def L1324W : Fin 6 → PInt := rad2W L1324Cert

theorem L1324W_le : ∀ i, (L1324Cert.wq i).toQ ≤ (L1324W i).toQ := rad2W_le _

theorem L1324W_nonneg : ∀ i, 0 ≤ (L1324Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1324Wq i).toQ := by fin_cases i <;> norm_num [L1324Wq, QR.toQ]
  exact h

theorem L1324Shape : L1324Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1324Hlo : ∀ i, ((L1324Lo i).toQ : ℝ) ≤ ((L1324Cq i).toQ : ℝ) := by
  intro i
  have h : (L1324Lo i).toQ ≤ (L1324Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1324Hhi : ∀ i, ((L1324Cq i).toQ : ℝ) ≤ ((L1324Hi i).toQ : ℝ) := by
  intro i
  have h : (L1324Cq i).toQ ≤ (L1324Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1324Hwlo : ∀ i, ((L1324Cq i).toQ : ℝ) - ((L1324Lo i).toQ : ℝ) ≤ ((L1324Wq i).toQ : ℝ) := by
  intro i
  have h : (L1324Cq i).toQ - (L1324Lo i).toQ ≤ (L1324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1324Hwhi : ∀ i, ((L1324Hi i).toQ : ℝ) - ((L1324Cq i).toQ : ℝ) ≤ ((L1324Wq i).toQ : ℝ) := by
  intro i
  have h : (L1324Hi i).toQ - (L1324Cq i).toQ ≤ (L1324Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1324Ctx : NLCtx L1324Cert :=
  mkCtx L1324Cert L1324Hlo L1324Hhi L1324Hwlo L1324Hwhi

/-- **The packed terminal accepts `L1324`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1324Term : pCheckTerm L1324W L1324Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1324TermPos : ∀ x ∈ L1324Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1324Ctx) L1324W_le L1324W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1324Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1324Shape pshapes_len)
    L1324Shape hpos hfoldPS L1324Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1324Bank {x : Fin 6 → ℝ} (hx : x ∈ L1324Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1324TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1325 -/

def L1325Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1325Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1325Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1325Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1325Cert : NLICert6 := mkRad2Cert L1325Lo L1325Hi L1325Cq L1325Wq

def L1325W : Fin 6 → PInt := rad2W L1325Cert

theorem L1325W_le : ∀ i, (L1325Cert.wq i).toQ ≤ (L1325W i).toQ := rad2W_le _

theorem L1325W_nonneg : ∀ i, 0 ≤ (L1325Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1325Wq i).toQ := by fin_cases i <;> norm_num [L1325Wq, QR.toQ]
  exact h

theorem L1325Shape : L1325Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1325Hlo : ∀ i, ((L1325Lo i).toQ : ℝ) ≤ ((L1325Cq i).toQ : ℝ) := by
  intro i
  have h : (L1325Lo i).toQ ≤ (L1325Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1325Hhi : ∀ i, ((L1325Cq i).toQ : ℝ) ≤ ((L1325Hi i).toQ : ℝ) := by
  intro i
  have h : (L1325Cq i).toQ ≤ (L1325Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1325Hwlo : ∀ i, ((L1325Cq i).toQ : ℝ) - ((L1325Lo i).toQ : ℝ) ≤ ((L1325Wq i).toQ : ℝ) := by
  intro i
  have h : (L1325Cq i).toQ - (L1325Lo i).toQ ≤ (L1325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1325Hwhi : ∀ i, ((L1325Hi i).toQ : ℝ) - ((L1325Cq i).toQ : ℝ) ≤ ((L1325Wq i).toQ : ℝ) := by
  intro i
  have h : (L1325Hi i).toQ - (L1325Cq i).toQ ≤ (L1325Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1325Ctx : NLCtx L1325Cert :=
  mkCtx L1325Cert L1325Hlo L1325Hhi L1325Hwlo L1325Hwhi

/-- **The packed terminal accepts `L1325`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1325Term : pCheckTerm L1325W L1325Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1325TermPos : ∀ x ∈ L1325Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1325Ctx) L1325W_le L1325W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1325Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1325Shape pshapes_len)
    L1325Shape hpos hfoldPS L1325Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1325Bank {x : Fin 6 → ℝ} (hx : x ∈ L1325Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1325TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1326 -/

def L1326Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1326Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1326Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(14031119 : Int), 4999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1326Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1326Cert : NLICert6 := mkRad2Cert L1326Lo L1326Hi L1326Cq L1326Wq

def L1326W : Fin 6 → PInt := rad2W L1326Cert

theorem L1326W_le : ∀ i, (L1326Cert.wq i).toQ ≤ (L1326W i).toQ := rad2W_le _

theorem L1326W_nonneg : ∀ i, 0 ≤ (L1326Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1326Wq i).toQ := by fin_cases i <;> norm_num [L1326Wq, QR.toQ]
  exact h

theorem L1326Shape : L1326Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1326Hlo : ∀ i, ((L1326Lo i).toQ : ℝ) ≤ ((L1326Cq i).toQ : ℝ) := by
  intro i
  have h : (L1326Lo i).toQ ≤ (L1326Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1326Hhi : ∀ i, ((L1326Cq i).toQ : ℝ) ≤ ((L1326Hi i).toQ : ℝ) := by
  intro i
  have h : (L1326Cq i).toQ ≤ (L1326Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1326Hwlo : ∀ i, ((L1326Cq i).toQ : ℝ) - ((L1326Lo i).toQ : ℝ) ≤ ((L1326Wq i).toQ : ℝ) := by
  intro i
  have h : (L1326Cq i).toQ - (L1326Lo i).toQ ≤ (L1326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1326Hwhi : ∀ i, ((L1326Hi i).toQ : ℝ) - ((L1326Cq i).toQ : ℝ) ≤ ((L1326Wq i).toQ : ℝ) := by
  intro i
  have h : (L1326Hi i).toQ - (L1326Cq i).toQ ≤ (L1326Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1326Ctx : NLCtx L1326Cert :=
  mkCtx L1326Cert L1326Hlo L1326Hhi L1326Hwlo L1326Hwhi

/-- **The packed terminal accepts `L1326`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1326Term : pCheckTerm L1326W L1326Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1326TermPos : ∀ x ∈ L1326Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1326Ctx) L1326W_le L1326W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1326Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1326Shape pshapes_len)
    L1326Shape hpos hfoldPS L1326Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1326Bank {x : Fin 6 → ℝ} (hx : x ∈ L1326Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1326TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1327 -/

def L1327Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(102897 : Int), 49999⟩]
def L1327Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1327Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(2761817 : Int), 999999⟩, ⟨(42897 : Int), 19999⟩, ⟨(208691 : Int), 99999⟩]
def L1327Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 4999999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1327Cert : NLICert6 := mkRad2Cert L1327Lo L1327Hi L1327Cq L1327Wq

def L1327W : Fin 6 → PInt := rad2W L1327Cert

theorem L1327W_le : ∀ i, (L1327Cert.wq i).toQ ≤ (L1327W i).toQ := rad2W_le _

theorem L1327W_nonneg : ∀ i, 0 ≤ (L1327Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1327Wq i).toQ := by fin_cases i <;> norm_num [L1327Wq, QR.toQ]
  exact h

theorem L1327Shape : L1327Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1327Hlo : ∀ i, ((L1327Lo i).toQ : ℝ) ≤ ((L1327Cq i).toQ : ℝ) := by
  intro i
  have h : (L1327Lo i).toQ ≤ (L1327Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1327Hhi : ∀ i, ((L1327Cq i).toQ : ℝ) ≤ ((L1327Hi i).toQ : ℝ) := by
  intro i
  have h : (L1327Cq i).toQ ≤ (L1327Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1327Hwlo : ∀ i, ((L1327Cq i).toQ : ℝ) - ((L1327Lo i).toQ : ℝ) ≤ ((L1327Wq i).toQ : ℝ) := by
  intro i
  have h : (L1327Cq i).toQ - (L1327Lo i).toQ ≤ (L1327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1327Hwhi : ∀ i, ((L1327Hi i).toQ : ℝ) - ((L1327Cq i).toQ : ℝ) ≤ ((L1327Wq i).toQ : ℝ) := by
  intro i
  have h : (L1327Hi i).toQ - (L1327Cq i).toQ ≤ (L1327Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1327Ctx : NLCtx L1327Cert :=
  mkCtx L1327Cert L1327Hlo L1327Hhi L1327Hwlo L1327Hwhi

/-- **The packed terminal accepts `L1327`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1327Term : pCheckTerm L1327W L1327Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1327TermPos : ∀ x ∈ L1327Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1327Ctx) L1327W_le L1327W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1327Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1327Shape pshapes_len)
    L1327Shape hpos hfoldPS L1327Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1327Bank {x : Fin 6 → ℝ} (hx : x ∈ L1327Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1327TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
