/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_170 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L2720 -/

def L2720Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2720Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2720Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2720Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2720Cert : NLICert6 := mkRad2Cert L2720Lo L2720Hi L2720Cq L2720Wq

def L2720W : Fin 6 → PInt := rad2W L2720Cert

theorem L2720W_le : ∀ i, (L2720Cert.wq i).toQ ≤ (L2720W i).toQ := rad2W_le _

theorem L2720W_nonneg : ∀ i, 0 ≤ (L2720Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2720Wq i).toQ := by fin_cases i <;> norm_num [L2720Wq, QR.toQ]
  exact h

theorem L2720Shape : L2720Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2720Hlo : ∀ i, ((L2720Lo i).toQ : ℝ) ≤ ((L2720Cq i).toQ : ℝ) := by
  intro i
  have h : (L2720Lo i).toQ ≤ (L2720Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2720Hhi : ∀ i, ((L2720Cq i).toQ : ℝ) ≤ ((L2720Hi i).toQ : ℝ) := by
  intro i
  have h : (L2720Cq i).toQ ≤ (L2720Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2720Hwlo : ∀ i, ((L2720Cq i).toQ : ℝ) - ((L2720Lo i).toQ : ℝ) ≤ ((L2720Wq i).toQ : ℝ) := by
  intro i
  have h : (L2720Cq i).toQ - (L2720Lo i).toQ ≤ (L2720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2720Hwhi : ∀ i, ((L2720Hi i).toQ : ℝ) - ((L2720Cq i).toQ : ℝ) ≤ ((L2720Wq i).toQ : ℝ) := by
  intro i
  have h : (L2720Hi i).toQ - (L2720Cq i).toQ ≤ (L2720Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2720Ctx : NLCtx L2720Cert :=
  mkCtx L2720Cert L2720Hlo L2720Hhi L2720Hwlo L2720Hwhi

/-- **The packed terminal accepts `L2720`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2720Term : pCheckTerm L2720W L2720Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2720TermPos : ∀ x ∈ L2720Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2720Ctx) L2720W_le L2720W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2720Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2720Shape pshapes_len)
    L2720Shape hpos hfoldPS L2720Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2720Bank {x : Fin 6 → ℝ} (hx : x ∈ L2720Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2720TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2721 -/

def L2721Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2721Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2721Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2721Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2721Cert : NLICert6 := mkRad2Cert L2721Lo L2721Hi L2721Cq L2721Wq

def L2721W : Fin 6 → PInt := rad2W L2721Cert

theorem L2721W_le : ∀ i, (L2721Cert.wq i).toQ ≤ (L2721W i).toQ := rad2W_le _

theorem L2721W_nonneg : ∀ i, 0 ≤ (L2721Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2721Wq i).toQ := by fin_cases i <;> norm_num [L2721Wq, QR.toQ]
  exact h

theorem L2721Shape : L2721Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2721Hlo : ∀ i, ((L2721Lo i).toQ : ℝ) ≤ ((L2721Cq i).toQ : ℝ) := by
  intro i
  have h : (L2721Lo i).toQ ≤ (L2721Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2721Hhi : ∀ i, ((L2721Cq i).toQ : ℝ) ≤ ((L2721Hi i).toQ : ℝ) := by
  intro i
  have h : (L2721Cq i).toQ ≤ (L2721Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2721Hwlo : ∀ i, ((L2721Cq i).toQ : ℝ) - ((L2721Lo i).toQ : ℝ) ≤ ((L2721Wq i).toQ : ℝ) := by
  intro i
  have h : (L2721Cq i).toQ - (L2721Lo i).toQ ≤ (L2721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2721Hwhi : ∀ i, ((L2721Hi i).toQ : ℝ) - ((L2721Cq i).toQ : ℝ) ≤ ((L2721Wq i).toQ : ℝ) := by
  intro i
  have h : (L2721Hi i).toQ - (L2721Cq i).toQ ≤ (L2721Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2721Ctx : NLCtx L2721Cert :=
  mkCtx L2721Cert L2721Hlo L2721Hhi L2721Hwlo L2721Hwhi

/-- **The packed terminal accepts `L2721`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2721Term : pCheckTerm L2721W L2721Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2721TermPos : ∀ x ∈ L2721Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2721Ctx) L2721W_le L2721W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2721Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2721Shape pshapes_len)
    L2721Shape hpos hfoldPS L2721Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2721Bank {x : Fin 6 → ℝ} (hx : x ∈ L2721Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2721TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2722 -/

def L2722Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2722Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2722Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2722Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2722Cert : NLICert6 := mkRad2Cert L2722Lo L2722Hi L2722Cq L2722Wq

def L2722W : Fin 6 → PInt := rad2W L2722Cert

theorem L2722W_le : ∀ i, (L2722Cert.wq i).toQ ≤ (L2722W i).toQ := rad2W_le _

theorem L2722W_nonneg : ∀ i, 0 ≤ (L2722Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2722Wq i).toQ := by fin_cases i <;> norm_num [L2722Wq, QR.toQ]
  exact h

theorem L2722Shape : L2722Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2722Hlo : ∀ i, ((L2722Lo i).toQ : ℝ) ≤ ((L2722Cq i).toQ : ℝ) := by
  intro i
  have h : (L2722Lo i).toQ ≤ (L2722Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2722Hhi : ∀ i, ((L2722Cq i).toQ : ℝ) ≤ ((L2722Hi i).toQ : ℝ) := by
  intro i
  have h : (L2722Cq i).toQ ≤ (L2722Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2722Hwlo : ∀ i, ((L2722Cq i).toQ : ℝ) - ((L2722Lo i).toQ : ℝ) ≤ ((L2722Wq i).toQ : ℝ) := by
  intro i
  have h : (L2722Cq i).toQ - (L2722Lo i).toQ ≤ (L2722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2722Hwhi : ∀ i, ((L2722Hi i).toQ : ℝ) - ((L2722Cq i).toQ : ℝ) ≤ ((L2722Wq i).toQ : ℝ) := by
  intro i
  have h : (L2722Hi i).toQ - (L2722Cq i).toQ ≤ (L2722Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2722Ctx : NLCtx L2722Cert :=
  mkCtx L2722Cert L2722Hlo L2722Hhi L2722Hwlo L2722Hwhi

/-- **The packed terminal accepts `L2722`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2722Term : pCheckTerm L2722W L2722Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2722TermPos : ∀ x ∈ L2722Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2722Ctx) L2722W_le L2722W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2722Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2722Shape pshapes_len)
    L2722Shape hpos hfoldPS L2722Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2722Bank {x : Fin 6 → ℝ} (hx : x ∈ L2722Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2722TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2723 -/

def L2723Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2723Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2723Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2723Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2723Cert : NLICert6 := mkRad2Cert L2723Lo L2723Hi L2723Cq L2723Wq

def L2723W : Fin 6 → PInt := rad2W L2723Cert

theorem L2723W_le : ∀ i, (L2723Cert.wq i).toQ ≤ (L2723W i).toQ := rad2W_le _

theorem L2723W_nonneg : ∀ i, 0 ≤ (L2723Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2723Wq i).toQ := by fin_cases i <;> norm_num [L2723Wq, QR.toQ]
  exact h

theorem L2723Shape : L2723Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2723Hlo : ∀ i, ((L2723Lo i).toQ : ℝ) ≤ ((L2723Cq i).toQ : ℝ) := by
  intro i
  have h : (L2723Lo i).toQ ≤ (L2723Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2723Hhi : ∀ i, ((L2723Cq i).toQ : ℝ) ≤ ((L2723Hi i).toQ : ℝ) := by
  intro i
  have h : (L2723Cq i).toQ ≤ (L2723Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2723Hwlo : ∀ i, ((L2723Cq i).toQ : ℝ) - ((L2723Lo i).toQ : ℝ) ≤ ((L2723Wq i).toQ : ℝ) := by
  intro i
  have h : (L2723Cq i).toQ - (L2723Lo i).toQ ≤ (L2723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2723Hwhi : ∀ i, ((L2723Hi i).toQ : ℝ) - ((L2723Cq i).toQ : ℝ) ≤ ((L2723Wq i).toQ : ℝ) := by
  intro i
  have h : (L2723Hi i).toQ - (L2723Cq i).toQ ≤ (L2723Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2723Ctx : NLCtx L2723Cert :=
  mkCtx L2723Cert L2723Hlo L2723Hhi L2723Hwlo L2723Hwhi

/-- **The packed terminal accepts `L2723`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2723Term : pCheckTerm L2723W L2723Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2723TermPos : ∀ x ∈ L2723Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2723Ctx) L2723W_le L2723W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2723Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2723Shape pshapes_len)
    L2723Shape hpos hfoldPS L2723Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2723Bank {x : Fin 6 → ℝ} (hx : x ∈ L2723Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2723TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2724 -/

def L2724Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2724Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2724Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2724Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2724Cert : NLICert6 := mkRad2Cert L2724Lo L2724Hi L2724Cq L2724Wq

def L2724W : Fin 6 → PInt := rad2W L2724Cert

theorem L2724W_le : ∀ i, (L2724Cert.wq i).toQ ≤ (L2724W i).toQ := rad2W_le _

theorem L2724W_nonneg : ∀ i, 0 ≤ (L2724Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2724Wq i).toQ := by fin_cases i <;> norm_num [L2724Wq, QR.toQ]
  exact h

theorem L2724Shape : L2724Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2724Hlo : ∀ i, ((L2724Lo i).toQ : ℝ) ≤ ((L2724Cq i).toQ : ℝ) := by
  intro i
  have h : (L2724Lo i).toQ ≤ (L2724Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2724Hhi : ∀ i, ((L2724Cq i).toQ : ℝ) ≤ ((L2724Hi i).toQ : ℝ) := by
  intro i
  have h : (L2724Cq i).toQ ≤ (L2724Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2724Hwlo : ∀ i, ((L2724Cq i).toQ : ℝ) - ((L2724Lo i).toQ : ℝ) ≤ ((L2724Wq i).toQ : ℝ) := by
  intro i
  have h : (L2724Cq i).toQ - (L2724Lo i).toQ ≤ (L2724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2724Hwhi : ∀ i, ((L2724Hi i).toQ : ℝ) - ((L2724Cq i).toQ : ℝ) ≤ ((L2724Wq i).toQ : ℝ) := by
  intro i
  have h : (L2724Hi i).toQ - (L2724Cq i).toQ ≤ (L2724Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2724Ctx : NLCtx L2724Cert :=
  mkCtx L2724Cert L2724Hlo L2724Hhi L2724Hwlo L2724Hwhi

/-- **The packed terminal accepts `L2724`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2724Term : pCheckTerm L2724W L2724Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2724TermPos : ∀ x ∈ L2724Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2724Ctx) L2724W_le L2724W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2724Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2724Shape pshapes_len)
    L2724Shape hpos hfoldPS L2724Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2724Bank {x : Fin 6 → ℝ} (hx : x ∈ L2724Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2724TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2725 -/

def L2725Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2725Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2725Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2725Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2725Cert : NLICert6 := mkRad2Cert L2725Lo L2725Hi L2725Cq L2725Wq

def L2725W : Fin 6 → PInt := rad2W L2725Cert

theorem L2725W_le : ∀ i, (L2725Cert.wq i).toQ ≤ (L2725W i).toQ := rad2W_le _

theorem L2725W_nonneg : ∀ i, 0 ≤ (L2725Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2725Wq i).toQ := by fin_cases i <;> norm_num [L2725Wq, QR.toQ]
  exact h

theorem L2725Shape : L2725Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2725Hlo : ∀ i, ((L2725Lo i).toQ : ℝ) ≤ ((L2725Cq i).toQ : ℝ) := by
  intro i
  have h : (L2725Lo i).toQ ≤ (L2725Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2725Hhi : ∀ i, ((L2725Cq i).toQ : ℝ) ≤ ((L2725Hi i).toQ : ℝ) := by
  intro i
  have h : (L2725Cq i).toQ ≤ (L2725Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2725Hwlo : ∀ i, ((L2725Cq i).toQ : ℝ) - ((L2725Lo i).toQ : ℝ) ≤ ((L2725Wq i).toQ : ℝ) := by
  intro i
  have h : (L2725Cq i).toQ - (L2725Lo i).toQ ≤ (L2725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2725Hwhi : ∀ i, ((L2725Hi i).toQ : ℝ) - ((L2725Cq i).toQ : ℝ) ≤ ((L2725Wq i).toQ : ℝ) := by
  intro i
  have h : (L2725Hi i).toQ - (L2725Cq i).toQ ≤ (L2725Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2725Ctx : NLCtx L2725Cert :=
  mkCtx L2725Cert L2725Hlo L2725Hhi L2725Hwlo L2725Hwhi

/-- **The packed terminal accepts `L2725`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2725Term : pCheckTerm L2725W L2725Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2725TermPos : ∀ x ∈ L2725Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2725Ctx) L2725W_le L2725W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2725Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2725Shape pshapes_len)
    L2725Shape hpos hfoldPS L2725Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2725Bank {x : Fin 6 → ℝ} (hx : x ∈ L2725Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2725TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2726 -/

def L2726Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2726Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2726Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2726Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2726Cert : NLICert6 := mkRad2Cert L2726Lo L2726Hi L2726Cq L2726Wq

def L2726W : Fin 6 → PInt := rad2W L2726Cert

theorem L2726W_le : ∀ i, (L2726Cert.wq i).toQ ≤ (L2726W i).toQ := rad2W_le _

theorem L2726W_nonneg : ∀ i, 0 ≤ (L2726Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2726Wq i).toQ := by fin_cases i <;> norm_num [L2726Wq, QR.toQ]
  exact h

theorem L2726Shape : L2726Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2726Hlo : ∀ i, ((L2726Lo i).toQ : ℝ) ≤ ((L2726Cq i).toQ : ℝ) := by
  intro i
  have h : (L2726Lo i).toQ ≤ (L2726Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2726Hhi : ∀ i, ((L2726Cq i).toQ : ℝ) ≤ ((L2726Hi i).toQ : ℝ) := by
  intro i
  have h : (L2726Cq i).toQ ≤ (L2726Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2726Hwlo : ∀ i, ((L2726Cq i).toQ : ℝ) - ((L2726Lo i).toQ : ℝ) ≤ ((L2726Wq i).toQ : ℝ) := by
  intro i
  have h : (L2726Cq i).toQ - (L2726Lo i).toQ ≤ (L2726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2726Hwhi : ∀ i, ((L2726Hi i).toQ : ℝ) - ((L2726Cq i).toQ : ℝ) ≤ ((L2726Wq i).toQ : ℝ) := by
  intro i
  have h : (L2726Hi i).toQ - (L2726Cq i).toQ ≤ (L2726Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2726Ctx : NLCtx L2726Cert :=
  mkCtx L2726Cert L2726Hlo L2726Hhi L2726Hwlo L2726Hwhi

/-- **The packed terminal accepts `L2726`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2726Term : pCheckTerm L2726W L2726Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2726TermPos : ∀ x ∈ L2726Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2726Ctx) L2726W_le L2726W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2726Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2726Shape pshapes_len)
    L2726Shape hpos hfoldPS L2726Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2726Bank {x : Fin 6 → ℝ} (hx : x ∈ L2726Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2726TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2727 -/

def L2727Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2727Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2727Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2727Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2727Cert : NLICert6 := mkRad2Cert L2727Lo L2727Hi L2727Cq L2727Wq

def L2727W : Fin 6 → PInt := rad2W L2727Cert

theorem L2727W_le : ∀ i, (L2727Cert.wq i).toQ ≤ (L2727W i).toQ := rad2W_le _

theorem L2727W_nonneg : ∀ i, 0 ≤ (L2727Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2727Wq i).toQ := by fin_cases i <;> norm_num [L2727Wq, QR.toQ]
  exact h

theorem L2727Shape : L2727Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2727Hlo : ∀ i, ((L2727Lo i).toQ : ℝ) ≤ ((L2727Cq i).toQ : ℝ) := by
  intro i
  have h : (L2727Lo i).toQ ≤ (L2727Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2727Hhi : ∀ i, ((L2727Cq i).toQ : ℝ) ≤ ((L2727Hi i).toQ : ℝ) := by
  intro i
  have h : (L2727Cq i).toQ ≤ (L2727Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2727Hwlo : ∀ i, ((L2727Cq i).toQ : ℝ) - ((L2727Lo i).toQ : ℝ) ≤ ((L2727Wq i).toQ : ℝ) := by
  intro i
  have h : (L2727Cq i).toQ - (L2727Lo i).toQ ≤ (L2727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2727Hwhi : ∀ i, ((L2727Hi i).toQ : ℝ) - ((L2727Cq i).toQ : ℝ) ≤ ((L2727Wq i).toQ : ℝ) := by
  intro i
  have h : (L2727Hi i).toQ - (L2727Cq i).toQ ≤ (L2727Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2727Ctx : NLCtx L2727Cert :=
  mkCtx L2727Cert L2727Hlo L2727Hhi L2727Hwlo L2727Hwhi

/-- **The packed terminal accepts `L2727`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2727Term : pCheckTerm L2727W L2727Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2727TermPos : ∀ x ∈ L2727Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2727Ctx) L2727W_le L2727W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2727Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2727Shape pshapes_len)
    L2727Shape hpos hfoldPS L2727Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2727Bank {x : Fin 6 → ℝ} (hx : x ∈ L2727Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2727TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2728 -/

def L2728Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2728Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2728Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2728Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2728Cert : NLICert6 := mkRad2Cert L2728Lo L2728Hi L2728Cq L2728Wq

def L2728W : Fin 6 → PInt := rad2W L2728Cert

theorem L2728W_le : ∀ i, (L2728Cert.wq i).toQ ≤ (L2728W i).toQ := rad2W_le _

theorem L2728W_nonneg : ∀ i, 0 ≤ (L2728Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2728Wq i).toQ := by fin_cases i <;> norm_num [L2728Wq, QR.toQ]
  exact h

theorem L2728Shape : L2728Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2728Hlo : ∀ i, ((L2728Lo i).toQ : ℝ) ≤ ((L2728Cq i).toQ : ℝ) := by
  intro i
  have h : (L2728Lo i).toQ ≤ (L2728Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2728Hhi : ∀ i, ((L2728Cq i).toQ : ℝ) ≤ ((L2728Hi i).toQ : ℝ) := by
  intro i
  have h : (L2728Cq i).toQ ≤ (L2728Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2728Hwlo : ∀ i, ((L2728Cq i).toQ : ℝ) - ((L2728Lo i).toQ : ℝ) ≤ ((L2728Wq i).toQ : ℝ) := by
  intro i
  have h : (L2728Cq i).toQ - (L2728Lo i).toQ ≤ (L2728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2728Hwhi : ∀ i, ((L2728Hi i).toQ : ℝ) - ((L2728Cq i).toQ : ℝ) ≤ ((L2728Wq i).toQ : ℝ) := by
  intro i
  have h : (L2728Hi i).toQ - (L2728Cq i).toQ ≤ (L2728Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2728Ctx : NLCtx L2728Cert :=
  mkCtx L2728Cert L2728Hlo L2728Hhi L2728Hwlo L2728Hwhi

/-- **The packed terminal accepts `L2728`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2728Term : pCheckTerm L2728W L2728Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2728TermPos : ∀ x ∈ L2728Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2728Ctx) L2728W_le L2728W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2728Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2728Shape pshapes_len)
    L2728Shape hpos hfoldPS L2728Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2728Bank {x : Fin 6 → ℝ} (hx : x ∈ L2728Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2728TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2729 -/

def L2729Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2729Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(58691 : Int), 24999⟩]
def L2729Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(22897 : Int), 9999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2729Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2729Cert : NLICert6 := mkRad2Cert L2729Lo L2729Hi L2729Cq L2729Wq

def L2729W : Fin 6 → PInt := rad2W L2729Cert

theorem L2729W_le : ∀ i, (L2729Cert.wq i).toQ ≤ (L2729W i).toQ := rad2W_le _

theorem L2729W_nonneg : ∀ i, 0 ≤ (L2729Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2729Wq i).toQ := by fin_cases i <;> norm_num [L2729Wq, QR.toQ]
  exact h

theorem L2729Shape : L2729Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2729Hlo : ∀ i, ((L2729Lo i).toQ : ℝ) ≤ ((L2729Cq i).toQ : ℝ) := by
  intro i
  have h : (L2729Lo i).toQ ≤ (L2729Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2729Hhi : ∀ i, ((L2729Cq i).toQ : ℝ) ≤ ((L2729Hi i).toQ : ℝ) := by
  intro i
  have h : (L2729Cq i).toQ ≤ (L2729Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2729Hwlo : ∀ i, ((L2729Cq i).toQ : ℝ) - ((L2729Lo i).toQ : ℝ) ≤ ((L2729Wq i).toQ : ℝ) := by
  intro i
  have h : (L2729Cq i).toQ - (L2729Lo i).toQ ≤ (L2729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2729Hwhi : ∀ i, ((L2729Hi i).toQ : ℝ) - ((L2729Cq i).toQ : ℝ) ≤ ((L2729Wq i).toQ : ℝ) := by
  intro i
  have h : (L2729Hi i).toQ - (L2729Cq i).toQ ≤ (L2729Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2729Ctx : NLCtx L2729Cert :=
  mkCtx L2729Cert L2729Hlo L2729Hhi L2729Hwlo L2729Hwhi

/-- **The packed terminal accepts `L2729`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2729Term : pCheckTerm L2729W L2729Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2729TermPos : ∀ x ∈ L2729Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2729Ctx) L2729W_le L2729W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2729Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2729Shape pshapes_len)
    L2729Shape hpos hfoldPS L2729Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2729Bank {x : Fin 6 → ℝ} (hx : x ∈ L2729Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2729TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2730 -/

def L2730Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2730Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2730Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2730Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2730Cert : NLICert6 := mkRad2Cert L2730Lo L2730Hi L2730Cq L2730Wq

def L2730W : Fin 6 → PInt := rad2W L2730Cert

theorem L2730W_le : ∀ i, (L2730Cert.wq i).toQ ≤ (L2730W i).toQ := rad2W_le _

theorem L2730W_nonneg : ∀ i, 0 ≤ (L2730Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2730Wq i).toQ := by fin_cases i <;> norm_num [L2730Wq, QR.toQ]
  exact h

theorem L2730Shape : L2730Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2730Hlo : ∀ i, ((L2730Lo i).toQ : ℝ) ≤ ((L2730Cq i).toQ : ℝ) := by
  intro i
  have h : (L2730Lo i).toQ ≤ (L2730Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2730Hhi : ∀ i, ((L2730Cq i).toQ : ℝ) ≤ ((L2730Hi i).toQ : ℝ) := by
  intro i
  have h : (L2730Cq i).toQ ≤ (L2730Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2730Hwlo : ∀ i, ((L2730Cq i).toQ : ℝ) - ((L2730Lo i).toQ : ℝ) ≤ ((L2730Wq i).toQ : ℝ) := by
  intro i
  have h : (L2730Cq i).toQ - (L2730Lo i).toQ ≤ (L2730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2730Hwhi : ∀ i, ((L2730Hi i).toQ : ℝ) - ((L2730Cq i).toQ : ℝ) ≤ ((L2730Wq i).toQ : ℝ) := by
  intro i
  have h : (L2730Hi i).toQ - (L2730Cq i).toQ ≤ (L2730Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2730Ctx : NLCtx L2730Cert :=
  mkCtx L2730Cert L2730Hlo L2730Hhi L2730Hwlo L2730Hwhi

/-- **The packed terminal accepts `L2730`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2730Term : pCheckTerm L2730W L2730Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2730TermPos : ∀ x ∈ L2730Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2730Ctx) L2730W_le L2730W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2730Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2730Shape pshapes_len)
    L2730Shape hpos hfoldPS L2730Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2730Bank {x : Fin 6 → ℝ} (hx : x ∈ L2730Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2730TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2731 -/

def L2731Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(27897 : Int), 12499⟩]
def L2731Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(22897 : Int), 9999⟩]
def L2731Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2731Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2731Cert : NLICert6 := mkRad2Cert L2731Lo L2731Hi L2731Cq L2731Wq

def L2731W : Fin 6 → PInt := rad2W L2731Cert

theorem L2731W_le : ∀ i, (L2731Cert.wq i).toQ ≤ (L2731W i).toQ := rad2W_le _

theorem L2731W_nonneg : ∀ i, 0 ≤ (L2731Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2731Wq i).toQ := by fin_cases i <;> norm_num [L2731Wq, QR.toQ]
  exact h

theorem L2731Shape : L2731Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2731Hlo : ∀ i, ((L2731Lo i).toQ : ℝ) ≤ ((L2731Cq i).toQ : ℝ) := by
  intro i
  have h : (L2731Lo i).toQ ≤ (L2731Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2731Hhi : ∀ i, ((L2731Cq i).toQ : ℝ) ≤ ((L2731Hi i).toQ : ℝ) := by
  intro i
  have h : (L2731Cq i).toQ ≤ (L2731Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2731Hwlo : ∀ i, ((L2731Cq i).toQ : ℝ) - ((L2731Lo i).toQ : ℝ) ≤ ((L2731Wq i).toQ : ℝ) := by
  intro i
  have h : (L2731Cq i).toQ - (L2731Lo i).toQ ≤ (L2731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2731Hwhi : ∀ i, ((L2731Hi i).toQ : ℝ) - ((L2731Cq i).toQ : ℝ) ≤ ((L2731Wq i).toQ : ℝ) := by
  intro i
  have h : (L2731Hi i).toQ - (L2731Cq i).toQ ≤ (L2731Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2731Ctx : NLCtx L2731Cert :=
  mkCtx L2731Cert L2731Hlo L2731Hhi L2731Hwlo L2731Hwhi

/-- **The packed terminal accepts `L2731`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2731Term : pCheckTerm L2731W L2731Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2731TermPos : ∀ x ∈ L2731Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2731Ctx) L2731W_le L2731W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2731Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2731Shape pshapes_len)
    L2731Shape hpos hfoldPS L2731Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2731Bank {x : Fin 6 → ℝ} (hx : x ∈ L2731Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2731TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2732 -/

def L2732Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2732Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2732Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2732Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2732Cert : NLICert6 := mkRad2Cert L2732Lo L2732Hi L2732Cq L2732Wq

def L2732W : Fin 6 → PInt := rad2W L2732Cert

theorem L2732W_le : ∀ i, (L2732Cert.wq i).toQ ≤ (L2732W i).toQ := rad2W_le _

theorem L2732W_nonneg : ∀ i, 0 ≤ (L2732Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2732Wq i).toQ := by fin_cases i <;> norm_num [L2732Wq, QR.toQ]
  exact h

theorem L2732Shape : L2732Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2732Hlo : ∀ i, ((L2732Lo i).toQ : ℝ) ≤ ((L2732Cq i).toQ : ℝ) := by
  intro i
  have h : (L2732Lo i).toQ ≤ (L2732Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2732Hhi : ∀ i, ((L2732Cq i).toQ : ℝ) ≤ ((L2732Hi i).toQ : ℝ) := by
  intro i
  have h : (L2732Cq i).toQ ≤ (L2732Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2732Hwlo : ∀ i, ((L2732Cq i).toQ : ℝ) - ((L2732Lo i).toQ : ℝ) ≤ ((L2732Wq i).toQ : ℝ) := by
  intro i
  have h : (L2732Cq i).toQ - (L2732Lo i).toQ ≤ (L2732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2732Hwhi : ∀ i, ((L2732Hi i).toQ : ℝ) - ((L2732Cq i).toQ : ℝ) ≤ ((L2732Wq i).toQ : ℝ) := by
  intro i
  have h : (L2732Hi i).toQ - (L2732Cq i).toQ ≤ (L2732Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2732Ctx : NLCtx L2732Cert :=
  mkCtx L2732Cert L2732Hlo L2732Hhi L2732Hwlo L2732Hwhi

/-- **The packed terminal accepts `L2732`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2732Term : pCheckTerm L2732W L2732Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2732TermPos : ∀ x ∈ L2732Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2732Ctx) L2732W_le L2732W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2732Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2732Shape pshapes_len)
    L2732Shape hpos hfoldPS L2732Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2732Bank {x : Fin 6 → ℝ} (hx : x ∈ L2732Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2732TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2733 -/

def L2733Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(2 : Int), 0⟩, ⟨(22897 : Int), 9999⟩]
def L2733Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(102897 : Int), 49999⟩, ⟨(58691 : Int), 24999⟩]
def L2733Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(202897 : Int), 99999⟩, ⟨(231867 : Int), 99999⟩]
def L2733Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2733Cert : NLICert6 := mkRad2Cert L2733Lo L2733Hi L2733Cq L2733Wq

def L2733W : Fin 6 → PInt := rad2W L2733Cert

theorem L2733W_le : ∀ i, (L2733Cert.wq i).toQ ≤ (L2733W i).toQ := rad2W_le _

theorem L2733W_nonneg : ∀ i, 0 ≤ (L2733Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2733Wq i).toQ := by fin_cases i <;> norm_num [L2733Wq, QR.toQ]
  exact h

theorem L2733Shape : L2733Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2733Hlo : ∀ i, ((L2733Lo i).toQ : ℝ) ≤ ((L2733Cq i).toQ : ℝ) := by
  intro i
  have h : (L2733Lo i).toQ ≤ (L2733Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2733Hhi : ∀ i, ((L2733Cq i).toQ : ℝ) ≤ ((L2733Hi i).toQ : ℝ) := by
  intro i
  have h : (L2733Cq i).toQ ≤ (L2733Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2733Hwlo : ∀ i, ((L2733Cq i).toQ : ℝ) - ((L2733Lo i).toQ : ℝ) ≤ ((L2733Wq i).toQ : ℝ) := by
  intro i
  have h : (L2733Cq i).toQ - (L2733Lo i).toQ ≤ (L2733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2733Hwhi : ∀ i, ((L2733Hi i).toQ : ℝ) - ((L2733Cq i).toQ : ℝ) ≤ ((L2733Wq i).toQ : ℝ) := by
  intro i
  have h : (L2733Hi i).toQ - (L2733Cq i).toQ ≤ (L2733Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2733Ctx : NLCtx L2733Cert :=
  mkCtx L2733Cert L2733Hlo L2733Hhi L2733Hwlo L2733Hwhi

/-- **The packed terminal accepts `L2733`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2733Term : pCheckTerm L2733W L2733Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2733TermPos : ∀ x ∈ L2733Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2733Ctx) L2733W_le L2733W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2733Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2733Shape pshapes_len)
    L2733Shape hpos hfoldPS L2733Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2733Bank {x : Fin 6 → ℝ} (hx : x ∈ L2733Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2733TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2734 -/

def L2734Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2734Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(22897 : Int), 9999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2734Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(226073 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2734Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2734Cert : NLICert6 := mkRad2Cert L2734Lo L2734Hi L2734Cq L2734Wq

def L2734W : Fin 6 → PInt := rad2W L2734Cert

theorem L2734W_le : ∀ i, (L2734Cert.wq i).toQ ≤ (L2734W i).toQ := rad2W_le _

theorem L2734W_nonneg : ∀ i, 0 ≤ (L2734Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2734Wq i).toQ := by fin_cases i <;> norm_num [L2734Wq, QR.toQ]
  exact h

theorem L2734Shape : L2734Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2734Hlo : ∀ i, ((L2734Lo i).toQ : ℝ) ≤ ((L2734Cq i).toQ : ℝ) := by
  intro i
  have h : (L2734Lo i).toQ ≤ (L2734Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2734Hhi : ∀ i, ((L2734Cq i).toQ : ℝ) ≤ ((L2734Hi i).toQ : ℝ) := by
  intro i
  have h : (L2734Cq i).toQ ≤ (L2734Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2734Hwlo : ∀ i, ((L2734Cq i).toQ : ℝ) - ((L2734Lo i).toQ : ℝ) ≤ ((L2734Wq i).toQ : ℝ) := by
  intro i
  have h : (L2734Cq i).toQ - (L2734Lo i).toQ ≤ (L2734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2734Hwhi : ∀ i, ((L2734Hi i).toQ : ℝ) - ((L2734Cq i).toQ : ℝ) ≤ ((L2734Wq i).toQ : ℝ) := by
  intro i
  have h : (L2734Hi i).toQ - (L2734Cq i).toQ ≤ (L2734Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2734Ctx : NLCtx L2734Cert :=
  mkCtx L2734Cert L2734Hlo L2734Hhi L2734Hwlo L2734Hwhi

/-- **The packed terminal accepts `L2734`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2734Term : pCheckTerm L2734W L2734Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2734TermPos : ∀ x ∈ L2734Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2734Ctx) L2734W_le L2734W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2734Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2734Shape pshapes_len)
    L2734Shape hpos hfoldPS L2734Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2734Bank {x : Fin 6 → ℝ} (hx : x ∈ L2734Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2734TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L2735 -/

def L2735Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(22897 : Int), 9999⟩, ⟨(4927 : Int), 1999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(102897 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L2735Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(58691 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(1767767 : Int), 624999⟩, ⟨(52897 : Int), 24999⟩, ⟨(22897 : Int), 9999⟩]
def L2735Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(231867 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(208691 : Int), 99999⟩, ⟨(226073 : Int), 99999⟩]
def L2735Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L2735Cert : NLICert6 := mkRad2Cert L2735Lo L2735Hi L2735Cq L2735Wq

def L2735W : Fin 6 → PInt := rad2W L2735Cert

theorem L2735W_le : ∀ i, (L2735Cert.wq i).toQ ≤ (L2735W i).toQ := rad2W_le _

theorem L2735W_nonneg : ∀ i, 0 ≤ (L2735Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L2735Wq i).toQ := by fin_cases i <;> norm_num [L2735Wq, QR.toQ]
  exact h

theorem L2735Shape : L2735Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L2735Hlo : ∀ i, ((L2735Lo i).toQ : ℝ) ≤ ((L2735Cq i).toQ : ℝ) := by
  intro i
  have h : (L2735Lo i).toQ ≤ (L2735Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2735Hhi : ∀ i, ((L2735Cq i).toQ : ℝ) ≤ ((L2735Hi i).toQ : ℝ) := by
  intro i
  have h : (L2735Cq i).toQ ≤ (L2735Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2735Hwlo : ∀ i, ((L2735Cq i).toQ : ℝ) - ((L2735Lo i).toQ : ℝ) ≤ ((L2735Wq i).toQ : ℝ) := by
  intro i
  have h : (L2735Cq i).toQ - (L2735Lo i).toQ ≤ (L2735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L2735Hwhi : ∀ i, ((L2735Hi i).toQ : ℝ) - ((L2735Cq i).toQ : ℝ) ≤ ((L2735Wq i).toQ : ℝ) := by
  intro i
  have h : (L2735Hi i).toQ - (L2735Cq i).toQ ≤ (L2735Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L2735Ctx : NLCtx L2735Cert :=
  mkCtx L2735Cert L2735Hlo L2735Hhi L2735Hwlo L2735Hwhi

/-- **The packed terminal accepts `L2735`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L2735Term : pCheckTerm L2735W L2735Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L2735TermPos : ∀ x ∈ L2735Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L2735Ctx) L2735W_le L2735W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L2735Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L2735Shape pshapes_len)
    L2735Shape hpos hfoldPS L2735Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L2735Bank {x : Fin 6 → ℝ} (hx : x ∈ L2735Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L2735TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
