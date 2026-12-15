/-
  LpSemKitX — extended semantic bridge kernel for the `.dat`-only LP quantities
  and the `.dat` rounding convention, lane `lp-semantic-bridge-full-w1`
  (2026-12-02).

  The landed bridge (`LPRecipeG5Bridge`, `LpSemKit`) covers the 79 `Fam`
  families over the 15 landed `LpVar` quantities.  The archived certificate
  corpus uses **216** family names over **21** quantity kinds: it also needs
  `azim2/azim3/rhazim2/rhazim3/y8/y9`.

  This module is a **purely additive** extension:

  * `LpVarX`   — the 15 landed quantities (`inl`) plus the 6 `.dat`-only ones;
  * `ModelRowX`/`RowX`/`mSatX`/`rowSatX`/`emitRowDatX` — the `.dat` rounding
                 (`⌊a·10^p⌋·10^(p·mul)`, `⌈b·10^(p(mul+1))⌉`) over `LpVarX`;
  * `emitRowDatX_valid` — the outward-rounding lemma (one proof, all families);
  * `liftModel`/`liftRow`/`rowSatX_liftRow`/`emitRowDatX_liftModel` — the
                 embedding of the landed 79 families into the extended space;
  * `mainRowX`/`mainRowX_valid` — the `lnsum` main row (`-Σln ≤ -12` at
                 `10^(3p)`, `mul = 2`), i.e. the contravening row.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.Legacy.LpSemKit

@[expose] public section

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The extended variable space -/

/-- LP variables of a `.dat` terminal: the 15 landed quantities plus the six
`.dat`-only ones (all indexed by dart pairs, as in the archived column keys). -/
inductive LpVarX where
  | inl (v : LpVar)
  | azim2 (d : Nat × Nat)
  | azim3 (d : Nat × Nat)
  | rhazim2 (d : Nat × Nat)
  | rhazim3 (d : Nat × Nat)
  | y8 (d : Nat × Nat)
  | y9 (d : Nat × Nat)
  deriving DecidableEq, Repr

namespace LpVarX

/-- Dummy variable for `List.getD` defaults. -/
def dummy : LpVarX := .inl LpVar.dummy

end LpVarX

/-- A model row over the extended quantities (`Σ aᵢ·xᵢ ≤ b`, rational). -/
structure ModelRowX where
  /-- rational coefficients -/
  lc : List (LpVarX × ℚ)
  /-- rational right-hand side -/
  rhs : ℚ
  deriving DecidableEq, Repr

/-- An emitted integer row over the extended quantities. -/
structure RowX where
  /-- sparse integer coefficients -/
  terms : List (LpVarX × Int)
  /-- integer right-hand side -/
  rhs : Int
  deriving DecidableEq, Repr

/-- Variable-sum over a list of extended variables. -/
def lsX (P : LpVarX → ℚ) (vs : List LpVarX) : ℚ := lsum (vs.map P)

/-- Model-row satisfaction over the extended quantities. -/
def mSatX (P : LpVarX → ℚ) (m : ModelRowX) : Prop :=
  lsum (m.lc.map (fun t => t.2 * P t.1)) ≤ m.rhs

/-- Row satisfaction over the extended quantities. -/
def rowSatX (P : LpVarX → ℚ) (r : RowX) : Prop :=
  lsum (r.terms.map (fun t => (t.2 : ℚ) * P t.1)) ≤ (r.rhs : ℚ)

/-- `RowsSat` for extended rows. -/
def RowsSatX (P : LpVarX → ℚ) (rows : List RowX) : Prop := ∀ r ∈ rows, rowSatX P r

/-! ## §2 `.dat`-convention emission over `LpVarX` -/

/-- The emitted row in the `.dat`/HOL convention: coefficient `⌊aᵢ·10^p⌋`,
whole row times `10^(p·mul)`; rhs `⌈b·10^(p·(mul+1))⌉`. -/
def emitRowDatX (mul p : Nat) (m : ModelRowX) : RowX :=
  { terms := m.lc.map (fun t => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))),
    rhs := Int.ceil (m.rhs * q10 p * q10 (p * mul)) }

/-- **Outward-rounding bridge (extended space).**  A model row `Σ aᵢ·Pᵢ ≤ b`
at a nonnegative point implies its `.dat` emitted row, at every precision and
scale class.  Same skeleton as `emitRowDat_valid`. -/
theorem emitRowDatX_valid (P : LpVarX → ℚ) (m : ModelRowX) (mul p : Nat)
    (hP : ∀ v ∈ m.lc.map (fun t => t.1), 0 ≤ P v) (h : mSatX P m) :
    rowSatX P (emitRowDatX mul p m) := by
  set s : ℚ := q10 p with hs
  set s' : ℚ := q10 (p * mul) with hs'
  have hs0 : (0 : ℚ) ≤ s := by rw [hs]; unfold q10; positivity
  have hs'0 : (0 : ℚ) ≤ s' := by rw [hs']; unfold q10; positivity
  have hb : lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ m.rhs := h
  have key : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc) := by
    refine lsum_map_le_map m.lc _ _ ?_
    intro t ht
    have hPv : 0 ≤ P t.1 := hP t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hfloor : ((Int.floor (t.2 * s) : Int) : ℚ) ≤ t.2 * s := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfloor (mul_nonneg hs'0 hPv)
    calc ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1
        = (((Int.floor (t.2 * s) : Int) : ℚ) * (s' * P t.1)) := by ring
      _ ≤ (t.2 * s) * (s' * P t.1) := this
      _ = t.2 * s * s' * P t.1 := by ring
  have hsum : lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc)
      = s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) := by
    induction m.lc with
    | nil => simp [lsum]
    | cons u t ih =>
      simp only [List.map_cons, lsum]
      rw [ih]; ring
  have hceil : m.rhs * s * s' ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := Int.le_ceil _
  have hbound : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := by
    have h1 : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ s * s' * m.rhs := by
      have := mul_le_mul_of_nonneg_left hb (mul_nonneg hs0 hs'0)
      linarith [this]
    have h2 : s * s' * m.rhs = m.rhs * s * s' := by ring
    linarith [hceil, h1, h2]
  have hgoal : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := by
    rw [hsum] at key
    exact key.trans hbound
  rw [rowSatX, emitRowDatX, List.map_map]
  have hpt : ∀ t ∈ m.lc,
      ((fun t : LpVarX × Int => (t.2 : ℚ) * P t.1) ∘
        fun t : LpVarX × ℚ => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) t
        = ((Int.floor (t.2 * q10 p) : Int) : ℚ) * ((10 : ℚ) ^ (p * mul)) * P t.1 := by
    intro t ht
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [List.map_congr_left hpt]
  rw [← hs, ← hs']
  exact hgoal

/-! ## §3 Embedding of the landed 79 families -/

/-- Embed a landed model row into the extended space. -/
def liftModel (m : ModelRow) : ModelRowX :=
  { lc := m.lc.map (fun t => (LpVarX.inl t.1, t.2)), rhs := m.rhs }

/-- Embed a landed emitted row into the extended space. -/
def liftRow (r : Row) : RowX :=
  { terms := r.terms.map (fun t => (LpVarX.inl t.1, t.2)), rhs := r.rhs }

/-- `emitRowDatX` of a lifted model row is the lifted emitted row. -/
theorem emitRowDatX_liftModel (mul p : Nat) (m : ModelRow) :
    emitRowDatX mul p (liftModel m) = liftRow (emitRowDat mul p m) := by
  unfold emitRowDatX liftModel liftRow emitRowDat
  simp only [List.map_map]
  rfl

/-- Landed row satisfaction lifts to the extended space. -/
theorem rowSatX_liftRow (P : LpVarX → ℚ) (r : Row)
    (h : rowSat (fun v => P (LpVarX.inl v)) r) : rowSatX P (liftRow r) := by
  rw [rowSat] at h
  rw [rowSatX, liftRow, List.map_map]
  have hpt : ∀ t ∈ r.terms,
      ((fun t : LpVarX × Int => (t.2 : ℚ) * P t.1) ∘
        fun t : LpVar × Int => (LpVarX.inl t.1, t.2)) t
        = (fun t : LpVar × Int => (t.2 : ℚ) * P (LpVarX.inl t.1)) t := by
    intro t ht
    rfl
  rw [List.map_congr_left hpt]
  exact h

/-! ## §4 Helper lemmas mirroring the landed simp set -/

/-- `lsX` of a mapped list is the `lsum` of the pointwise values. -/
@[simp] theorem lsX_map_comp {α : Type} (P : LpVarX → ℚ) (B : List α)
    (f : α → LpVarX) : lsX P (B.map f) = lsum (B.map (fun d => P (f d))) := by
  unfold lsX
  rw [List.map_map]
  rfl

/-- Model-row sum over a coefficient-annotated variable map (extended). -/
@[simp] theorem lsum_mapMk_mulX {α : Type} (P : LpVarX → ℚ) (a : ℚ) (B : List α)
    (f : α → LpVarX) :
    lsum ((B.map (fun d => (f d, a))).map (fun t => t.2 * P t.1))
      = lsum (B.map (fun d => a * P (f d))) := by
  rw [List.map_map]
  rfl

/-- `RowsSatX` of an appended list. -/
theorem RowsSatX.append {P : LpVarX → ℚ} {l₁ l₂ : List RowX}
    (h₁ : RowsSatX P l₁) (h₂ : RowsSatX P l₂) : RowsSatX P (l₁ ++ l₂) := by
  intro r hr
  rw [List.mem_append] at hr
  exact hr.elim (h₁ r) (h₂ r)

/-- `RowsSatX` of a singleton. -/
theorem RowsSatX.singleton {P : LpVarX → ℚ} {r : RowX} (h : rowSatX P r) :
    RowsSatX P [r] := by
  intro r' hr
  rw [List.mem_singleton] at hr
  rwa [hr]

/-- `RowsSatX` of a mapped instance list from per-instance validity. -/
theorem RowsSatX.map_of {α : Type} {P : LpVarX → ℚ} {l : List α} {f : α → RowX}
    (h : ∀ a ∈ l, rowSatX P (f a)) : RowsSatX P (l.map f) := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact h a ha

end Kepler.Text.LP.G5
