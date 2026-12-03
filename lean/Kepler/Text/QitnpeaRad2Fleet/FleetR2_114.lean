/-
Kepler.Text.QitnpeaRad2Fleet.FleetR2_114 — lane `qitnpea-rad2-terminal-close-w1` (2026-12-03).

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

/-! ## L1824 -/

def L1824Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1824Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1824Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1824Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1824Cert : NLICert6 := mkRad2Cert L1824Lo L1824Hi L1824Cq L1824Wq

def L1824W : Fin 6 → PInt := rad2W L1824Cert

theorem L1824W_le : ∀ i, (L1824Cert.wq i).toQ ≤ (L1824W i).toQ := rad2W_le _

theorem L1824W_nonneg : ∀ i, 0 ≤ (L1824Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1824Wq i).toQ := by fin_cases i <;> norm_num [L1824Wq, QR.toQ]
  exact h

theorem L1824Shape : L1824Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1824Hlo : ∀ i, ((L1824Lo i).toQ : ℝ) ≤ ((L1824Cq i).toQ : ℝ) := by
  intro i
  have h : (L1824Lo i).toQ ≤ (L1824Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1824Hhi : ∀ i, ((L1824Cq i).toQ : ℝ) ≤ ((L1824Hi i).toQ : ℝ) := by
  intro i
  have h : (L1824Cq i).toQ ≤ (L1824Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1824Hwlo : ∀ i, ((L1824Cq i).toQ : ℝ) - ((L1824Lo i).toQ : ℝ) ≤ ((L1824Wq i).toQ : ℝ) := by
  intro i
  have h : (L1824Cq i).toQ - (L1824Lo i).toQ ≤ (L1824Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1824Hwhi : ∀ i, ((L1824Hi i).toQ : ℝ) - ((L1824Cq i).toQ : ℝ) ≤ ((L1824Wq i).toQ : ℝ) := by
  intro i
  have h : (L1824Hi i).toQ - (L1824Cq i).toQ ≤ (L1824Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1824Ctx : NLCtx L1824Cert :=
  mkCtx L1824Cert L1824Hlo L1824Hhi L1824Hwlo L1824Hwhi

/-- **The packed terminal accepts `L1824`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1824Term : pCheckTerm L1824W L1824Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1824TermPos : ∀ x ∈ L1824Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1824Ctx) L1824W_le L1824W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1824Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1824Shape pshapes_len)
    L1824Shape hpos hfoldPS L1824Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1824Bank {x : Fin 6 → ℝ} (hx : x ∈ L1824Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1824TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1825 -/

def L1825Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1825Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1825Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1825Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1825Cert : NLICert6 := mkRad2Cert L1825Lo L1825Hi L1825Cq L1825Wq

def L1825W : Fin 6 → PInt := rad2W L1825Cert

theorem L1825W_le : ∀ i, (L1825Cert.wq i).toQ ≤ (L1825W i).toQ := rad2W_le _

theorem L1825W_nonneg : ∀ i, 0 ≤ (L1825Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1825Wq i).toQ := by fin_cases i <;> norm_num [L1825Wq, QR.toQ]
  exact h

theorem L1825Shape : L1825Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1825Hlo : ∀ i, ((L1825Lo i).toQ : ℝ) ≤ ((L1825Cq i).toQ : ℝ) := by
  intro i
  have h : (L1825Lo i).toQ ≤ (L1825Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1825Hhi : ∀ i, ((L1825Cq i).toQ : ℝ) ≤ ((L1825Hi i).toQ : ℝ) := by
  intro i
  have h : (L1825Cq i).toQ ≤ (L1825Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1825Hwlo : ∀ i, ((L1825Cq i).toQ : ℝ) - ((L1825Lo i).toQ : ℝ) ≤ ((L1825Wq i).toQ : ℝ) := by
  intro i
  have h : (L1825Cq i).toQ - (L1825Lo i).toQ ≤ (L1825Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1825Hwhi : ∀ i, ((L1825Hi i).toQ : ℝ) - ((L1825Cq i).toQ : ℝ) ≤ ((L1825Wq i).toQ : ℝ) := by
  intro i
  have h : (L1825Hi i).toQ - (L1825Cq i).toQ ≤ (L1825Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1825Ctx : NLCtx L1825Cert :=
  mkCtx L1825Cert L1825Hlo L1825Hhi L1825Hwlo L1825Hwhi

/-- **The packed terminal accepts `L1825`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1825Term : pCheckTerm L1825W L1825Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1825TermPos : ∀ x ∈ L1825Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1825Ctx) L1825W_le L1825W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1825Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1825Shape pshapes_len)
    L1825Shape hpos hfoldPS L1825Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1825Bank {x : Fin 6 → ℝ} (hx : x ∈ L1825Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1825TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1826 -/

def L1826Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1826Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1826Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1826Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1826Cert : NLICert6 := mkRad2Cert L1826Lo L1826Hi L1826Cq L1826Wq

def L1826W : Fin 6 → PInt := rad2W L1826Cert

theorem L1826W_le : ∀ i, (L1826Cert.wq i).toQ ≤ (L1826W i).toQ := rad2W_le _

theorem L1826W_nonneg : ∀ i, 0 ≤ (L1826Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1826Wq i).toQ := by fin_cases i <;> norm_num [L1826Wq, QR.toQ]
  exact h

theorem L1826Shape : L1826Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1826Hlo : ∀ i, ((L1826Lo i).toQ : ℝ) ≤ ((L1826Cq i).toQ : ℝ) := by
  intro i
  have h : (L1826Lo i).toQ ≤ (L1826Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1826Hhi : ∀ i, ((L1826Cq i).toQ : ℝ) ≤ ((L1826Hi i).toQ : ℝ) := by
  intro i
  have h : (L1826Cq i).toQ ≤ (L1826Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1826Hwlo : ∀ i, ((L1826Cq i).toQ : ℝ) - ((L1826Lo i).toQ : ℝ) ≤ ((L1826Wq i).toQ : ℝ) := by
  intro i
  have h : (L1826Cq i).toQ - (L1826Lo i).toQ ≤ (L1826Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1826Hwhi : ∀ i, ((L1826Hi i).toQ : ℝ) - ((L1826Cq i).toQ : ℝ) ≤ ((L1826Wq i).toQ : ℝ) := by
  intro i
  have h : (L1826Hi i).toQ - (L1826Cq i).toQ ≤ (L1826Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1826Ctx : NLCtx L1826Cert :=
  mkCtx L1826Cert L1826Hlo L1826Hhi L1826Hwlo L1826Hwhi

/-- **The packed terminal accepts `L1826`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1826Term : pCheckTerm L1826W L1826Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1826TermPos : ∀ x ∈ L1826Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1826Ctx) L1826W_le L1826W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1826Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1826Shape pshapes_len)
    L1826Shape hpos hfoldPS L1826Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1826Bank {x : Fin 6 → ℝ} (hx : x ∈ L1826Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1826TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1827 -/

def L1827Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1827Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1827Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1827Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1827Cert : NLICert6 := mkRad2Cert L1827Lo L1827Hi L1827Cq L1827Wq

def L1827W : Fin 6 → PInt := rad2W L1827Cert

theorem L1827W_le : ∀ i, (L1827Cert.wq i).toQ ≤ (L1827W i).toQ := rad2W_le _

theorem L1827W_nonneg : ∀ i, 0 ≤ (L1827Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1827Wq i).toQ := by fin_cases i <;> norm_num [L1827Wq, QR.toQ]
  exact h

theorem L1827Shape : L1827Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1827Hlo : ∀ i, ((L1827Lo i).toQ : ℝ) ≤ ((L1827Cq i).toQ : ℝ) := by
  intro i
  have h : (L1827Lo i).toQ ≤ (L1827Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1827Hhi : ∀ i, ((L1827Cq i).toQ : ℝ) ≤ ((L1827Hi i).toQ : ℝ) := by
  intro i
  have h : (L1827Cq i).toQ ≤ (L1827Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1827Hwlo : ∀ i, ((L1827Cq i).toQ : ℝ) - ((L1827Lo i).toQ : ℝ) ≤ ((L1827Wq i).toQ : ℝ) := by
  intro i
  have h : (L1827Cq i).toQ - (L1827Lo i).toQ ≤ (L1827Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1827Hwhi : ∀ i, ((L1827Hi i).toQ : ℝ) - ((L1827Cq i).toQ : ℝ) ≤ ((L1827Wq i).toQ : ℝ) := by
  intro i
  have h : (L1827Hi i).toQ - (L1827Cq i).toQ ≤ (L1827Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1827Ctx : NLCtx L1827Cert :=
  mkCtx L1827Cert L1827Hlo L1827Hhi L1827Hwlo L1827Hwhi

/-- **The packed terminal accepts `L1827`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1827Term : pCheckTerm L1827W L1827Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1827TermPos : ∀ x ∈ L1827Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1827Ctx) L1827W_le L1827W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1827Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1827Shape pshapes_len)
    L1827Shape hpos hfoldPS L1827Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1827Bank {x : Fin 6 → ℝ} (hx : x ∈ L1827Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1827TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1828 -/

def L1828Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1828Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1828Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1828Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1828Cert : NLICert6 := mkRad2Cert L1828Lo L1828Hi L1828Cq L1828Wq

def L1828W : Fin 6 → PInt := rad2W L1828Cert

theorem L1828W_le : ∀ i, (L1828Cert.wq i).toQ ≤ (L1828W i).toQ := rad2W_le _

theorem L1828W_nonneg : ∀ i, 0 ≤ (L1828Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1828Wq i).toQ := by fin_cases i <;> norm_num [L1828Wq, QR.toQ]
  exact h

theorem L1828Shape : L1828Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1828Hlo : ∀ i, ((L1828Lo i).toQ : ℝ) ≤ ((L1828Cq i).toQ : ℝ) := by
  intro i
  have h : (L1828Lo i).toQ ≤ (L1828Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1828Hhi : ∀ i, ((L1828Cq i).toQ : ℝ) ≤ ((L1828Hi i).toQ : ℝ) := by
  intro i
  have h : (L1828Cq i).toQ ≤ (L1828Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1828Hwlo : ∀ i, ((L1828Cq i).toQ : ℝ) - ((L1828Lo i).toQ : ℝ) ≤ ((L1828Wq i).toQ : ℝ) := by
  intro i
  have h : (L1828Cq i).toQ - (L1828Lo i).toQ ≤ (L1828Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1828Hwhi : ∀ i, ((L1828Hi i).toQ : ℝ) - ((L1828Cq i).toQ : ℝ) ≤ ((L1828Wq i).toQ : ℝ) := by
  intro i
  have h : (L1828Hi i).toQ - (L1828Cq i).toQ ≤ (L1828Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1828Ctx : NLCtx L1828Cert :=
  mkCtx L1828Cert L1828Hlo L1828Hhi L1828Hwlo L1828Hwhi

/-- **The packed terminal accepts `L1828`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1828Term : pCheckTerm L1828W L1828Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1828TermPos : ∀ x ∈ L1828Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1828Ctx) L1828W_le L1828W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1828Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1828Shape pshapes_len)
    L1828Shape hpos hfoldPS L1828Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1828Bank {x : Fin 6 → ℝ} (hx : x ∈ L1828Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1828TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1829 -/

def L1829Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1829Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1829Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1829Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1829Cert : NLICert6 := mkRad2Cert L1829Lo L1829Hi L1829Cq L1829Wq

def L1829W : Fin 6 → PInt := rad2W L1829Cert

theorem L1829W_le : ∀ i, (L1829Cert.wq i).toQ ≤ (L1829W i).toQ := rad2W_le _

theorem L1829W_nonneg : ∀ i, 0 ≤ (L1829Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1829Wq i).toQ := by fin_cases i <;> norm_num [L1829Wq, QR.toQ]
  exact h

theorem L1829Shape : L1829Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1829Hlo : ∀ i, ((L1829Lo i).toQ : ℝ) ≤ ((L1829Cq i).toQ : ℝ) := by
  intro i
  have h : (L1829Lo i).toQ ≤ (L1829Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1829Hhi : ∀ i, ((L1829Cq i).toQ : ℝ) ≤ ((L1829Hi i).toQ : ℝ) := by
  intro i
  have h : (L1829Cq i).toQ ≤ (L1829Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1829Hwlo : ∀ i, ((L1829Cq i).toQ : ℝ) - ((L1829Lo i).toQ : ℝ) ≤ ((L1829Wq i).toQ : ℝ) := by
  intro i
  have h : (L1829Cq i).toQ - (L1829Lo i).toQ ≤ (L1829Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1829Hwhi : ∀ i, ((L1829Hi i).toQ : ℝ) - ((L1829Cq i).toQ : ℝ) ≤ ((L1829Wq i).toQ : ℝ) := by
  intro i
  have h : (L1829Hi i).toQ - (L1829Cq i).toQ ≤ (L1829Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1829Ctx : NLCtx L1829Cert :=
  mkCtx L1829Cert L1829Hlo L1829Hhi L1829Hwlo L1829Hwhi

/-- **The packed terminal accepts `L1829`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1829Term : pCheckTerm L1829W L1829Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1829TermPos : ∀ x ∈ L1829Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1829Ctx) L1829W_le L1829W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1829Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1829Shape pshapes_len)
    L1829Shape hpos hfoldPS L1829Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1829Bank {x : Fin 6 → ℝ} (hx : x ∈ L1829Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1829TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1830 -/

def L1830Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1830Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1830Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1830Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1830Cert : NLICert6 := mkRad2Cert L1830Lo L1830Hi L1830Cq L1830Wq

def L1830W : Fin 6 → PInt := rad2W L1830Cert

theorem L1830W_le : ∀ i, (L1830Cert.wq i).toQ ≤ (L1830W i).toQ := rad2W_le _

theorem L1830W_nonneg : ∀ i, 0 ≤ (L1830Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1830Wq i).toQ := by fin_cases i <;> norm_num [L1830Wq, QR.toQ]
  exact h

theorem L1830Shape : L1830Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1830Hlo : ∀ i, ((L1830Lo i).toQ : ℝ) ≤ ((L1830Cq i).toQ : ℝ) := by
  intro i
  have h : (L1830Lo i).toQ ≤ (L1830Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1830Hhi : ∀ i, ((L1830Cq i).toQ : ℝ) ≤ ((L1830Hi i).toQ : ℝ) := by
  intro i
  have h : (L1830Cq i).toQ ≤ (L1830Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1830Hwlo : ∀ i, ((L1830Cq i).toQ : ℝ) - ((L1830Lo i).toQ : ℝ) ≤ ((L1830Wq i).toQ : ℝ) := by
  intro i
  have h : (L1830Cq i).toQ - (L1830Lo i).toQ ≤ (L1830Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1830Hwhi : ∀ i, ((L1830Hi i).toQ : ℝ) - ((L1830Cq i).toQ : ℝ) ≤ ((L1830Wq i).toQ : ℝ) := by
  intro i
  have h : (L1830Hi i).toQ - (L1830Cq i).toQ ≤ (L1830Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1830Ctx : NLCtx L1830Cert :=
  mkCtx L1830Cert L1830Hlo L1830Hhi L1830Hwlo L1830Hwhi

/-- **The packed terminal accepts `L1830`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1830Term : pCheckTerm L1830W L1830Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1830TermPos : ∀ x ∈ L1830Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1830Ctx) L1830W_le L1830W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1830Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1830Shape pshapes_len)
    L1830Shape hpos hfoldPS L1830Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1830Bank {x : Fin 6 → ℝ} (hx : x ∈ L1830Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1830TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1831 -/

def L1831Lo : Fin 6 → QR := ![⟨(4927 : Int), 1999⟩, ⟨(52897 : Int), 24999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1831Hi : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(27897 : Int), 12499⟩, ⟨(6627 : Int), 2499⟩, ⟨(1767767 : Int), 624999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1831Cq : Fin 6 → QR := ![⟨(100413 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(104159 : Int), 39999⟩, ⟨(6960051 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1831Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 49999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1831Cert : NLICert6 := mkRad2Cert L1831Lo L1831Hi L1831Cq L1831Wq

def L1831W : Fin 6 → PInt := rad2W L1831Cert

theorem L1831W_le : ∀ i, (L1831Cert.wq i).toQ ≤ (L1831W i).toQ := rad2W_le _

theorem L1831W_nonneg : ∀ i, 0 ≤ (L1831Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1831Wq i).toQ := by fin_cases i <;> norm_num [L1831Wq, QR.toQ]
  exact h

theorem L1831Shape : L1831Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1831Hlo : ∀ i, ((L1831Lo i).toQ : ℝ) ≤ ((L1831Cq i).toQ : ℝ) := by
  intro i
  have h : (L1831Lo i).toQ ≤ (L1831Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1831Hhi : ∀ i, ((L1831Cq i).toQ : ℝ) ≤ ((L1831Hi i).toQ : ℝ) := by
  intro i
  have h : (L1831Cq i).toQ ≤ (L1831Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1831Hwlo : ∀ i, ((L1831Cq i).toQ : ℝ) - ((L1831Lo i).toQ : ℝ) ≤ ((L1831Wq i).toQ : ℝ) := by
  intro i
  have h : (L1831Cq i).toQ - (L1831Lo i).toQ ≤ (L1831Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1831Hwhi : ∀ i, ((L1831Hi i).toQ : ℝ) - ((L1831Cq i).toQ : ℝ) ≤ ((L1831Wq i).toQ : ℝ) := by
  intro i
  have h : (L1831Hi i).toQ - (L1831Cq i).toQ ≤ (L1831Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1831Ctx : NLCtx L1831Cert :=
  mkCtx L1831Cert L1831Hlo L1831Hhi L1831Hwlo L1831Hwhi

/-- **The packed terminal accepts `L1831`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1831Term : pCheckTerm L1831W L1831Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1831TermPos : ∀ x ∈ L1831Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1831Ctx) L1831W_le L1831W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1831Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1831Shape pshapes_len)
    L1831Shape hpos hfoldPS L1831Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1831Bank {x : Fin 6 → ℝ} (hx : x ∈ L1831Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1831TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1832 -/

def L1832Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1832Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1832Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1832Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1832Cert : NLICert6 := mkRad2Cert L1832Lo L1832Hi L1832Cq L1832Wq

def L1832W : Fin 6 → PInt := rad2W L1832Cert

theorem L1832W_le : ∀ i, (L1832Cert.wq i).toQ ≤ (L1832W i).toQ := rad2W_le _

theorem L1832W_nonneg : ∀ i, 0 ≤ (L1832Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1832Wq i).toQ := by fin_cases i <;> norm_num [L1832Wq, QR.toQ]
  exact h

theorem L1832Shape : L1832Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1832Hlo : ∀ i, ((L1832Lo i).toQ : ℝ) ≤ ((L1832Cq i).toQ : ℝ) := by
  intro i
  have h : (L1832Lo i).toQ ≤ (L1832Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1832Hhi : ∀ i, ((L1832Cq i).toQ : ℝ) ≤ ((L1832Hi i).toQ : ℝ) := by
  intro i
  have h : (L1832Cq i).toQ ≤ (L1832Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1832Hwlo : ∀ i, ((L1832Cq i).toQ : ℝ) - ((L1832Lo i).toQ : ℝ) ≤ ((L1832Wq i).toQ : ℝ) := by
  intro i
  have h : (L1832Cq i).toQ - (L1832Lo i).toQ ≤ (L1832Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1832Hwhi : ∀ i, ((L1832Hi i).toQ : ℝ) - ((L1832Cq i).toQ : ℝ) ≤ ((L1832Wq i).toQ : ℝ) := by
  intro i
  have h : (L1832Hi i).toQ - (L1832Cq i).toQ ≤ (L1832Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1832Ctx : NLCtx L1832Cert :=
  mkCtx L1832Cert L1832Hlo L1832Hhi L1832Hwlo L1832Hwhi

/-- **The packed terminal accepts `L1832`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1832Term : pCheckTerm L1832W L1832Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1832TermPos : ∀ x ∈ L1832Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1832Ctx) L1832W_le L1832W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1832Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1832Shape pshapes_len)
    L1832Shape hpos hfoldPS L1832Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1832Bank {x : Fin 6 → ℝ} (hx : x ∈ L1832Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1832TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1833 -/

def L1833Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1833Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1833Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1833Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1833Cert : NLICert6 := mkRad2Cert L1833Lo L1833Hi L1833Cq L1833Wq

def L1833W : Fin 6 → PInt := rad2W L1833Cert

theorem L1833W_le : ∀ i, (L1833Cert.wq i).toQ ≤ (L1833W i).toQ := rad2W_le _

theorem L1833W_nonneg : ∀ i, 0 ≤ (L1833Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1833Wq i).toQ := by fin_cases i <;> norm_num [L1833Wq, QR.toQ]
  exact h

theorem L1833Shape : L1833Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1833Hlo : ∀ i, ((L1833Lo i).toQ : ℝ) ≤ ((L1833Cq i).toQ : ℝ) := by
  intro i
  have h : (L1833Lo i).toQ ≤ (L1833Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1833Hhi : ∀ i, ((L1833Cq i).toQ : ℝ) ≤ ((L1833Hi i).toQ : ℝ) := by
  intro i
  have h : (L1833Cq i).toQ ≤ (L1833Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1833Hwlo : ∀ i, ((L1833Cq i).toQ : ℝ) - ((L1833Lo i).toQ : ℝ) ≤ ((L1833Wq i).toQ : ℝ) := by
  intro i
  have h : (L1833Cq i).toQ - (L1833Lo i).toQ ≤ (L1833Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1833Hwhi : ∀ i, ((L1833Hi i).toQ : ℝ) - ((L1833Cq i).toQ : ℝ) ≤ ((L1833Wq i).toQ : ℝ) := by
  intro i
  have h : (L1833Hi i).toQ - (L1833Cq i).toQ ≤ (L1833Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1833Ctx : NLCtx L1833Cert :=
  mkCtx L1833Cert L1833Hlo L1833Hhi L1833Hwlo L1833Hwhi

/-- **The packed terminal accepts `L1833`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1833Term : pCheckTerm L1833W L1833Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1833TermPos : ∀ x ∈ L1833Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1833Ctx) L1833W_le L1833W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1833Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1833Shape pshapes_len)
    L1833Shape hpos hfoldPS L1833Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1833Bank {x : Fin 6 → ℝ} (hx : x ∈ L1833Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1833TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1834 -/

def L1834Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(52897 : Int), 24999⟩]
def L1834Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1834Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(42897 : Int), 19999⟩]
def L1834Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1834Cert : NLICert6 := mkRad2Cert L1834Lo L1834Hi L1834Cq L1834Wq

def L1834W : Fin 6 → PInt := rad2W L1834Cert

theorem L1834W_le : ∀ i, (L1834Cert.wq i).toQ ≤ (L1834W i).toQ := rad2W_le _

theorem L1834W_nonneg : ∀ i, 0 ≤ (L1834Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1834Wq i).toQ := by fin_cases i <;> norm_num [L1834Wq, QR.toQ]
  exact h

theorem L1834Shape : L1834Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1834Hlo : ∀ i, ((L1834Lo i).toQ : ℝ) ≤ ((L1834Cq i).toQ : ℝ) := by
  intro i
  have h : (L1834Lo i).toQ ≤ (L1834Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1834Hhi : ∀ i, ((L1834Cq i).toQ : ℝ) ≤ ((L1834Hi i).toQ : ℝ) := by
  intro i
  have h : (L1834Cq i).toQ ≤ (L1834Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1834Hwlo : ∀ i, ((L1834Cq i).toQ : ℝ) - ((L1834Lo i).toQ : ℝ) ≤ ((L1834Wq i).toQ : ℝ) := by
  intro i
  have h : (L1834Cq i).toQ - (L1834Lo i).toQ ≤ (L1834Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1834Hwhi : ∀ i, ((L1834Hi i).toQ : ℝ) - ((L1834Cq i).toQ : ℝ) ≤ ((L1834Wq i).toQ : ℝ) := by
  intro i
  have h : (L1834Hi i).toQ - (L1834Cq i).toQ ≤ (L1834Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1834Ctx : NLCtx L1834Cert :=
  mkCtx L1834Cert L1834Hlo L1834Hhi L1834Hwlo L1834Hwhi

/-- **The packed terminal accepts `L1834`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1834Term : pCheckTerm L1834W L1834Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1834TermPos : ∀ x ∈ L1834Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1834Ctx) L1834W_le L1834W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1834Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1834Shape pshapes_len)
    L1834Shape hpos hfoldPS L1834Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1834Bank {x : Fin 6 → ℝ} (hx : x ∈ L1834Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1834TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1835 -/

def L1835Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1835Hi : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1835Cq : Fin 6 → QR := ![⟨(41289 : Int), 15999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1835Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1835Cert : NLICert6 := mkRad2Cert L1835Lo L1835Hi L1835Cq L1835Wq

def L1835W : Fin 6 → PInt := rad2W L1835Cert

theorem L1835W_le : ∀ i, (L1835Cert.wq i).toQ ≤ (L1835W i).toQ := rad2W_le _

theorem L1835W_nonneg : ∀ i, 0 ≤ (L1835Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1835Wq i).toQ := by fin_cases i <;> norm_num [L1835Wq, QR.toQ]
  exact h

theorem L1835Shape : L1835Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1835Hlo : ∀ i, ((L1835Lo i).toQ : ℝ) ≤ ((L1835Cq i).toQ : ℝ) := by
  intro i
  have h : (L1835Lo i).toQ ≤ (L1835Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1835Hhi : ∀ i, ((L1835Cq i).toQ : ℝ) ≤ ((L1835Hi i).toQ : ℝ) := by
  intro i
  have h : (L1835Cq i).toQ ≤ (L1835Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1835Hwlo : ∀ i, ((L1835Cq i).toQ : ℝ) - ((L1835Lo i).toQ : ℝ) ≤ ((L1835Wq i).toQ : ℝ) := by
  intro i
  have h : (L1835Cq i).toQ - (L1835Lo i).toQ ≤ (L1835Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1835Hwhi : ∀ i, ((L1835Hi i).toQ : ℝ) - ((L1835Cq i).toQ : ℝ) ≤ ((L1835Wq i).toQ : ℝ) := by
  intro i
  have h : (L1835Hi i).toQ - (L1835Cq i).toQ ≤ (L1835Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1835Ctx : NLCtx L1835Cert :=
  mkCtx L1835Cert L1835Hlo L1835Hhi L1835Hwlo L1835Hwhi

/-- **The packed terminal accepts `L1835`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1835Term : pCheckTerm L1835W L1835Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1835TermPos : ∀ x ∈ L1835Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1835Ctx) L1835W_le L1835W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1835Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1835Shape pshapes_len)
    L1835Shape hpos hfoldPS L1835Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1835Bank {x : Fin 6 → ℝ} (hx : x ∈ L1835Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1835TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1836 -/

def L1836Lo : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1836Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1836Cq : Fin 6 → QR := ![⟨(210191 : Int), 79999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1836Wq : Fin 6 → QR := ![⟨(1873 : Int), 79999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1836Cert : NLICert6 := mkRad2Cert L1836Lo L1836Hi L1836Cq L1836Wq

def L1836W : Fin 6 → PInt := rad2W L1836Cert

theorem L1836W_le : ∀ i, (L1836Cert.wq i).toQ ≤ (L1836W i).toQ := rad2W_le _

theorem L1836W_nonneg : ∀ i, 0 ≤ (L1836Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1836Wq i).toQ := by fin_cases i <;> norm_num [L1836Wq, QR.toQ]
  exact h

theorem L1836Shape : L1836Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1836Hlo : ∀ i, ((L1836Lo i).toQ : ℝ) ≤ ((L1836Cq i).toQ : ℝ) := by
  intro i
  have h : (L1836Lo i).toQ ≤ (L1836Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1836Hhi : ∀ i, ((L1836Cq i).toQ : ℝ) ≤ ((L1836Hi i).toQ : ℝ) := by
  intro i
  have h : (L1836Cq i).toQ ≤ (L1836Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1836Hwlo : ∀ i, ((L1836Cq i).toQ : ℝ) - ((L1836Lo i).toQ : ℝ) ≤ ((L1836Wq i).toQ : ℝ) := by
  intro i
  have h : (L1836Cq i).toQ - (L1836Lo i).toQ ≤ (L1836Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1836Hwhi : ∀ i, ((L1836Hi i).toQ : ℝ) - ((L1836Cq i).toQ : ℝ) ≤ ((L1836Wq i).toQ : ℝ) := by
  intro i
  have h : (L1836Hi i).toQ - (L1836Cq i).toQ ≤ (L1836Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1836Ctx : NLCtx L1836Cert :=
  mkCtx L1836Cert L1836Hlo L1836Hhi L1836Hwlo L1836Hwhi

/-- **The packed terminal accepts `L1836`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1836Term : pCheckTerm L1836W L1836Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1836TermPos : ∀ x ∈ L1836Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1836Ctx) L1836W_le L1836W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1836Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1836Shape pshapes_len)
    L1836Shape hpos hfoldPS L1836Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1836Bank {x : Fin 6 → ℝ} (hx : x ∈ L1836Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1836TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1837 -/

def L1837Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(52897 : Int), 24999⟩]
def L1837Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(108691 : Int), 49999⟩]
def L1837Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(42897 : Int), 19999⟩]
def L1837Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1837Cert : NLICert6 := mkRad2Cert L1837Lo L1837Hi L1837Cq L1837Wq

def L1837W : Fin 6 → PInt := rad2W L1837Cert

theorem L1837W_le : ∀ i, (L1837Cert.wq i).toQ ≤ (L1837W i).toQ := rad2W_le _

theorem L1837W_nonneg : ∀ i, 0 ≤ (L1837Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1837Wq i).toQ := by fin_cases i <;> norm_num [L1837Wq, QR.toQ]
  exact h

theorem L1837Shape : L1837Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1837Hlo : ∀ i, ((L1837Lo i).toQ : ℝ) ≤ ((L1837Cq i).toQ : ℝ) := by
  intro i
  have h : (L1837Lo i).toQ ≤ (L1837Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1837Hhi : ∀ i, ((L1837Cq i).toQ : ℝ) ≤ ((L1837Hi i).toQ : ℝ) := by
  intro i
  have h : (L1837Cq i).toQ ≤ (L1837Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1837Hwlo : ∀ i, ((L1837Cq i).toQ : ℝ) - ((L1837Lo i).toQ : ℝ) ≤ ((L1837Wq i).toQ : ℝ) := by
  intro i
  have h : (L1837Cq i).toQ - (L1837Lo i).toQ ≤ (L1837Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1837Hwhi : ∀ i, ((L1837Hi i).toQ : ℝ) - ((L1837Cq i).toQ : ℝ) ≤ ((L1837Wq i).toQ : ℝ) := by
  intro i
  have h : (L1837Hi i).toQ - (L1837Cq i).toQ ≤ (L1837Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1837Ctx : NLCtx L1837Cert :=
  mkCtx L1837Cert L1837Hlo L1837Hhi L1837Hwlo L1837Hwhi

/-- **The packed terminal accepts `L1837`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1837Term : pCheckTerm L1837W L1837Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1837TermPos : ∀ x ∈ L1837Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1837Ctx) L1837W_le L1837W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1837Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1837Shape pshapes_len)
    L1837Shape hpos hfoldPS L1837Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1837Bank {x : Fin 6 → ℝ} (hx : x ∈ L1837Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1837TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1838 -/

def L1838Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(108691 : Int), 49999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(52897 : Int), 24999⟩, ⟨(108691 : Int), 49999⟩]
def L1838Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(27897 : Int), 12499⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(108691 : Int), 49999⟩, ⟨(27897 : Int), 12499⟩]
def L1838Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(220279 : Int), 99999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(42897 : Int), 19999⟩, ⟨(220279 : Int), 99999⟩]
def L1838Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1838Cert : NLICert6 := mkRad2Cert L1838Lo L1838Hi L1838Cq L1838Wq

def L1838W : Fin 6 → PInt := rad2W L1838Cert

theorem L1838W_le : ∀ i, (L1838Cert.wq i).toQ ≤ (L1838W i).toQ := rad2W_le _

theorem L1838W_nonneg : ∀ i, 0 ≤ (L1838Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1838Wq i).toQ := by fin_cases i <;> norm_num [L1838Wq, QR.toQ]
  exact h

theorem L1838Shape : L1838Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1838Hlo : ∀ i, ((L1838Lo i).toQ : ℝ) ≤ ((L1838Cq i).toQ : ℝ) := by
  intro i
  have h : (L1838Lo i).toQ ≤ (L1838Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1838Hhi : ∀ i, ((L1838Cq i).toQ : ℝ) ≤ ((L1838Hi i).toQ : ℝ) := by
  intro i
  have h : (L1838Cq i).toQ ≤ (L1838Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1838Hwlo : ∀ i, ((L1838Cq i).toQ : ℝ) - ((L1838Lo i).toQ : ℝ) ≤ ((L1838Wq i).toQ : ℝ) := by
  intro i
  have h : (L1838Cq i).toQ - (L1838Lo i).toQ ≤ (L1838Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1838Hwhi : ∀ i, ((L1838Hi i).toQ : ℝ) - ((L1838Cq i).toQ : ℝ) ≤ ((L1838Wq i).toQ : ℝ) := by
  intro i
  have h : (L1838Hi i).toQ - (L1838Cq i).toQ ≤ (L1838Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1838Ctx : NLCtx L1838Cert :=
  mkCtx L1838Cert L1838Hlo L1838Hhi L1838Hwlo L1838Hwhi

/-- **The packed terminal accepts `L1838`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1838Term : pCheckTerm L1838W L1838Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1838TermPos : ∀ x ∈ L1838Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1838Ctx) L1838W_le L1838W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1838Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1838Shape pshapes_len)
    L1838Shape hpos hfoldPS L1838Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1838Bank {x : Fin 6 → ℝ} (hx : x ∈ L1838Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1838TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

/-! ## L1839 -/

def L1839Lo : Fin 6 → QR := ![⟨(51143 : Int), 19999⟩, ⟨(52897 : Int), 24999⟩, ⟨(4927 : Int), 1999⟩, ⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(108691 : Int), 49999⟩]
def L1839Hi : Fin 6 → QR := ![⟨(6627 : Int), 2499⟩, ⟨(108691 : Int), 49999⟩, ⟨(51143 : Int), 19999⟩, ⟨(3424517 : Int), 1249999⟩, ⟨(27897 : Int), 12499⟩, ⟨(27897 : Int), 12499⟩]
def L1839Cq : Fin 6 → QR := ![⟨(104159 : Int), 39999⟩, ⟨(42897 : Int), 19999⟩, ⟨(100413 : Int), 39999⟩, ⟨(6738017 : Int), 2499999⟩, ⟨(220279 : Int), 99999⟩, ⟨(220279 : Int), 99999⟩]
def L1839Wq : Fin 6 → QR := ![⟨(1873 : Int), 39999⟩, ⟨(2897 : Int), 99999⟩, ⟨(1873 : Int), 39999⟩, ⟨(111017 : Int), 2499999⟩, ⟨(2897 : Int), 99999⟩, ⟨(2897 : Int), 99999⟩]

def L1839Cert : NLICert6 := mkRad2Cert L1839Lo L1839Hi L1839Cq L1839Wq

def L1839W : Fin 6 → PInt := rad2W L1839Cert

theorem L1839W_le : ∀ i, (L1839Cert.wq i).toQ ≤ (L1839W i).toQ := rad2W_le _

theorem L1839W_nonneg : ∀ i, 0 ≤ (L1839Cert.wq i).toQ := by
  intro i
  have h : (0 : ℚ) ≤ (L1839Wq i).toQ := by fin_cases i <;> norm_num [L1839Wq, QR.toQ]
  exact h

theorem L1839Shape : L1839Cert.nodes.map nodeShape = pshapes.map PShape6.src := by
  decide +kernel

theorem L1839Hlo : ∀ i, ((L1839Lo i).toQ : ℝ) ≤ ((L1839Cq i).toQ : ℝ) := by
  intro i
  have h : (L1839Lo i).toQ ≤ (L1839Cq i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1839Hhi : ∀ i, ((L1839Cq i).toQ : ℝ) ≤ ((L1839Hi i).toQ : ℝ) := by
  intro i
  have h : (L1839Cq i).toQ ≤ (L1839Hi i).toQ := by fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1839Hwlo : ∀ i, ((L1839Cq i).toQ : ℝ) - ((L1839Lo i).toQ : ℝ) ≤ ((L1839Wq i).toQ : ℝ) := by
  intro i
  have h : (L1839Cq i).toQ - (L1839Lo i).toQ ≤ (L1839Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem L1839Hwhi : ∀ i, ((L1839Hi i).toQ : ℝ) - ((L1839Cq i).toQ : ℝ) ≤ ((L1839Wq i).toQ : ℝ) := by
  intro i
  have h : (L1839Hi i).toQ - (L1839Cq i).toQ ≤ (L1839Wq i).toQ := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

noncomputable def L1839Ctx : NLCtx L1839Cert :=
  mkCtx L1839Cert L1839Hlo L1839Hhi L1839Hwlo L1839Hwhi

/-- **The packed terminal accepts `L1839`** (margin `0`, i.e. the packed slack is
strictly positive on the leaf box). -/
theorem L1839Term : pCheckTerm L1839W L1839Cert 0 = true := by
  decide +kernel

/-- The terminal's positivity on the whole certificate box. -/
theorem L1839TermPos : ∀ x ∈ L1839Ctx.D, ((0 : ℚ) : ℝ) < f91 x :=
  pCheckTerm_sound (ctx := L1839Ctx) L1839W_le L1839W_nonneg
    (Kepler.Text.TaylorCert.QitnpeaTerm.vocab_of_shape L1839Shape pshapes_ops)
    (Kepler.Text.TaylorCert.QitnpeaTerm.nodesPos_of_shape L1839Shape pshapes_len)
    L1839Shape hpos hfoldPS L1839Term

/-- **The leaf bank**: `yOfX rad2X > 2` on the leaf box. -/
theorem L1839Bank {x : Fin 6 → ℝ} (hx : x ∈ L1839Ctx.D) :
    yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := L1839TermPos x hx
  rw [f91_eq_target] at h
  norm_num at h
  linarith

end Kepler.Text.QitnpeaRad2Fleet
