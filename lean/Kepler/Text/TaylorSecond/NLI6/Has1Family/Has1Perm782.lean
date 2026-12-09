/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Perm782 — lane
`t11-782-s3-close-w1` (2026-12-09).

Tandem pair-permutation symmetry for the `7823243247` disjunction.  The
group S3 acts on the six slots by simultaneously permuting the pairs
(0,3), (1,4), (2,5); `targetDX = deltaX(y²)` and `targetEA` (the y-space
eulerAX polynomial) are both invariant.  Each permutation gets:

* `permV<σ>` / `permQR<σ>` — the index rearrangement on ℝ / QR vectors;
* `mem_perm<σ>` — box membership transports along the rearrangement;
* `targetDX_perm<σ>` / `targetEA_perm<σ>` — target invariance;
* `cover<σ>` — the leaf-level transport used by emitted T5 tree leaves:
  a certificate on the canonical box covers the permuted box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Align782
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1DeltaConc

namespace Kepler.Text.TaylorSecond.NLI6.Has1Family

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR dZero QR.toQ)
open Kepler.Text.TaylorSecond.NLI6.LP829Family
open Kepler.Text.TaylorCert.Packed

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "vec6j" : tactic =>
  `(tactic|
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one]))

-- plain-variable symmetry lemmas (ring over simple 6-variable polynomials)
theorem deltaX_sym01 (a b c d e f : ℝ) : deltaX a b c d e f = deltaX b a c e d f := by
  unfold deltaX; ring
theorem deltaX_sym02 (a b c d e f : ℝ) : deltaX a b c d e f = deltaX c b a f e d := by
  unfold deltaX; ring
theorem deltaX_sym12 (a b c d e f : ℝ) : deltaX a b c d e f = deltaX a c b d f e := by
  unfold deltaX; ring
theorem deltaX_sym012 (a b c d e f : ℝ) : deltaX a b c d e f = deltaX c a b f d e := by
  unfold deltaX; ring
theorem deltaX_sym021 (a b c d e f : ℝ) : deltaX a b c d e f = deltaX b c a e f d := by
  unfold deltaX; ring
theorem eulerAX_sym01 (a b c d e f : ℝ) : eulerAX_t11 a b c d e f = eulerAX_t11 b a c e d f := by
  unfold eulerAX_t11; ring
theorem eulerAX_sym02 (a b c d e f : ℝ) : eulerAX_t11 a b c d e f = eulerAX_t11 c b a f e d := by
  unfold eulerAX_t11; ring
theorem eulerAX_sym12 (a b c d e f : ℝ) : eulerAX_t11 a b c d e f = eulerAX_t11 a c b d f e := by
  unfold eulerAX_t11; ring
theorem eulerAX_sym012 (a b c d e f : ℝ) : eulerAX_t11 a b c d e f = eulerAX_t11 c a b f d e := by
  unfold eulerAX_t11; ring
theorem eulerAX_sym021 (a b c d e f : ℝ) : eulerAX_t11 a b c d e f = eulerAX_t11 b c a e f d := by
  unfold eulerAX_t11; ring

/-! ## Swap of pairs (0,3) ↔ (1,4) -/

def pidx01 : Fin 6 → Fin 6 :=
  ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩]

def permV01 (v : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => v (pidx01 i)

def permQR01 (q : Fin 6 → QR) : Fin 6 → QR := fun i => q (pidx01 i)

theorem pV01 (v : Fin 6 → ℝ) (i : Fin 6) : permV01 v i = v (pidx01 i) := rfl

theorem pQ01 (q : Fin 6 → QR) (i : Fin 6) : permQR01 q i = q (pidx01 i) := rfl

theorem mem_permV01 {LO HI : Fin 6 → QR} (x : Fin 6 → ℝ)
    (hx : (BoxN.mk LO HI).mem x) :
    (BoxN.mk (permQR01 LO) (permQR01 HI)).mem (permV01 x) := by
  intro i
  change ((permQR01 LO i).toQ : ℝ) ≤ permV01 x i ∧
    permV01 x i ≤ ((permQR01 HI i).toQ : ℝ)
  rw [pV01, pQ01]
  exact hx (pidx01 i)

theorem targetDX_perm01 (v : Fin 6 → ℝ) : targetDX (permV01 v) = targetDX v := by
  have h : ∀ w : Fin 6 → ℝ, targetDX w =
      deltaX (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) (w ⟨1, by omega⟩ * w ⟨1, by omega⟩)
        (w ⟨2, by omega⟩ * w ⟨2, by omega⟩) (w ⟨3, by omega⟩ * w ⟨3, by omega⟩)
        (w ⟨4, by omega⟩ * w ⟨4, by omega⟩) (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w => targetDX_eq
  rw [h, h]
  simp only [permV01, pidx01,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [deltaX_sym01 ((v 1) * (v 1)) ((v 0) * (v 0)) ((v 2) * (v 2)) ((v 4) * (v 4)) ((v 3) * (v 3)) ((v 5) * (v 5))]

theorem targetEA_perm01 {v : Fin 6 → ℝ} (hnn : ∀ i, (0 : ℝ) ≤ v i) :
    targetEA (permV01 v) = targetEA v := by
  have hnn' : ∀ i, (0 : ℝ) ≤ permV01 v i := by
    intro i
    rw [pV01]
    exact hnn (pidx01 i)
  have h : ∀ (w : Fin 6 → ℝ), (0 : ℝ) ≤ w ⟨0, by omega⟩ → (0 : ℝ) ≤ w ⟨1, by omega⟩ →
      (0 : ℝ) ≤ w ⟨2, by omega⟩ → (0 : ℝ) ≤ w ⟨3, by omega⟩ →
      (0 : ℝ) ≤ w ⟨4, by omega⟩ → (0 : ℝ) ≤ w ⟨5, by omega⟩ →
      targetEA w = -eulerAX_t11 (w ⟨0, by omega⟩ * w ⟨0, by omega⟩)
        (w ⟨1, by omega⟩ * w ⟨1, by omega⟩) (w ⟨2, by omega⟩ * w ⟨2, by omega⟩)
        (w ⟨3, by omega⟩ * w ⟨3, by omega⟩) (w ⟨4, by omega⟩ * w ⟨4, by omega⟩)
        (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w g0 g1 g2 g3 g4 g5 => targetEA_eq g0 g1 g2 g3 g4 g5
  rw [h (permV01 v) (hnn' ⟨0, by omega⟩) (hnn' ⟨1, by omega⟩) (hnn' ⟨2, by omega⟩)
      (hnn' ⟨3, by omega⟩) (hnn' ⟨4, by omega⟩) (hnn' ⟨5, by omega⟩),
    h v (hnn ⟨0, by omega⟩) (hnn ⟨1, by omega⟩) (hnn ⟨2, by omega⟩)
      (hnn ⟨3, by omega⟩) (hnn ⟨4, by omega⟩) (hnn ⟨5, by omega⟩)]
  simp only [permV01, pidx01,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [eulerAX_sym01 ((v 1) * (v 1)) ((v 0) * (v 0)) ((v 2) * (v 2)) ((v 4) * (v 4)) ((v 3) * (v 3)) ((v 5) * (v 5))]

theorem cover01 {LO HI : Fin 6 → QR}
    (hbox : qrBoxOK LO HI)
    (h : ∀ z, (BoxN.mk (permQR01 LO) (permQR01 HI)).mem z →
      (0 < targetDX z ∨ 0 < targetEA z))
    (x : Fin 6 → ℝ) (hx : (BoxN.mk LO HI).mem x) :
    (0 < targetDX x ∨ 0 < targetEA x) := by
  have hnn : ∀ i, (0 : ℝ) ≤ x i := fun i =>
    le_trans (le_of_lt (by exact_mod_cast (hbox i).1)) (hx i).1
  have hnn' : ∀ i, (0 : ℝ) ≤ permV01 x i := by
    intro i
    rw [pV01]
    exact hnn (pidx01 i)
  rcases h (permV01 x) (mem_permV01 x hx) with hd | he
  · exact Or.inl (by rw [targetDX_perm01 x] at hd; exact hd)
  · exact Or.inr (by rw [targetEA_perm01 hnn] at he; exact he)

def pidx02 : Fin 6 → Fin 6 :=
  ![⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩]

def permV02 (v : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => v (pidx02 i)

def permQR02 (q : Fin 6 → QR) : Fin 6 → QR := fun i => q (pidx02 i)

theorem pV02 (v : Fin 6 → ℝ) (i : Fin 6) : permV02 v i = v (pidx02 i) := rfl

theorem pQ02 (q : Fin 6 → QR) (i : Fin 6) : permQR02 q i = q (pidx02 i) := rfl

theorem mem_permV02 {LO HI : Fin 6 → QR} (x : Fin 6 → ℝ)
    (hx : (BoxN.mk LO HI).mem x) :
    (BoxN.mk (permQR02 LO) (permQR02 HI)).mem (permV02 x) := by
  intro i
  change ((permQR02 LO i).toQ : ℝ) ≤ permV02 x i ∧
    permV02 x i ≤ ((permQR02 HI i).toQ : ℝ)
  rw [pV02, pQ02]
  exact hx (pidx02 i)

theorem targetDX_perm02 (v : Fin 6 → ℝ) : targetDX (permV02 v) = targetDX v := by
  have h : ∀ w : Fin 6 → ℝ, targetDX w =
      deltaX (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) (w ⟨1, by omega⟩ * w ⟨1, by omega⟩)
        (w ⟨2, by omega⟩ * w ⟨2, by omega⟩) (w ⟨3, by omega⟩ * w ⟨3, by omega⟩)
        (w ⟨4, by omega⟩ * w ⟨4, by omega⟩) (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w => targetDX_eq
  rw [h, h]
  simp only [permV02, pidx02,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [deltaX_sym02 ((v 2) * (v 2)) ((v 1) * (v 1)) ((v 0) * (v 0)) ((v 5) * (v 5)) ((v 4) * (v 4)) ((v 3) * (v 3))]

theorem targetEA_perm02 {v : Fin 6 → ℝ} (hnn : ∀ i, (0 : ℝ) ≤ v i) :
    targetEA (permV02 v) = targetEA v := by
  have hnn' : ∀ i, (0 : ℝ) ≤ permV02 v i := by
    intro i
    rw [pV02]
    exact hnn (pidx02 i)
  have h : ∀ (w : Fin 6 → ℝ), (0 : ℝ) ≤ w ⟨0, by omega⟩ → (0 : ℝ) ≤ w ⟨1, by omega⟩ →
      (0 : ℝ) ≤ w ⟨2, by omega⟩ → (0 : ℝ) ≤ w ⟨3, by omega⟩ →
      (0 : ℝ) ≤ w ⟨4, by omega⟩ → (0 : ℝ) ≤ w ⟨5, by omega⟩ →
      targetEA w = -eulerAX_t11 (w ⟨0, by omega⟩ * w ⟨0, by omega⟩)
        (w ⟨1, by omega⟩ * w ⟨1, by omega⟩) (w ⟨2, by omega⟩ * w ⟨2, by omega⟩)
        (w ⟨3, by omega⟩ * w ⟨3, by omega⟩) (w ⟨4, by omega⟩ * w ⟨4, by omega⟩)
        (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w g0 g1 g2 g3 g4 g5 => targetEA_eq g0 g1 g2 g3 g4 g5
  rw [h (permV02 v) (hnn' ⟨0, by omega⟩) (hnn' ⟨1, by omega⟩) (hnn' ⟨2, by omega⟩)
      (hnn' ⟨3, by omega⟩) (hnn' ⟨4, by omega⟩) (hnn' ⟨5, by omega⟩),
    h v (hnn ⟨0, by omega⟩) (hnn ⟨1, by omega⟩) (hnn ⟨2, by omega⟩)
      (hnn ⟨3, by omega⟩) (hnn ⟨4, by omega⟩) (hnn ⟨5, by omega⟩)]
  simp only [permV02, pidx02,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [eulerAX_sym02 ((v 2) * (v 2)) ((v 1) * (v 1)) ((v 0) * (v 0)) ((v 5) * (v 5)) ((v 4) * (v 4)) ((v 3) * (v 3))]

theorem cover02 {LO HI : Fin 6 → QR}
    (hbox : qrBoxOK LO HI)
    (h : ∀ z, (BoxN.mk (permQR02 LO) (permQR02 HI)).mem z →
      (0 < targetDX z ∨ 0 < targetEA z))
    (x : Fin 6 → ℝ) (hx : (BoxN.mk LO HI).mem x) :
    (0 < targetDX x ∨ 0 < targetEA x) := by
  have hnn : ∀ i, (0 : ℝ) ≤ x i := fun i =>
    le_trans (le_of_lt (by exact_mod_cast (hbox i).1)) (hx i).1
  have hnn' : ∀ i, (0 : ℝ) ≤ permV02 x i := by
    intro i
    rw [pV02]
    exact hnn (pidx02 i)
  rcases h (permV02 x) (mem_permV02 x hx) with hd | he
  · exact Or.inl (by rw [targetDX_perm02 x] at hd; exact hd)
  · exact Or.inr (by rw [targetEA_perm02 hnn] at he; exact he)

def pidx12 : Fin 6 → Fin 6 :=
  ![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩]

def permV12 (v : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => v (pidx12 i)

def permQR12 (q : Fin 6 → QR) : Fin 6 → QR := fun i => q (pidx12 i)

theorem pV12 (v : Fin 6 → ℝ) (i : Fin 6) : permV12 v i = v (pidx12 i) := rfl

theorem pQ12 (q : Fin 6 → QR) (i : Fin 6) : permQR12 q i = q (pidx12 i) := rfl

theorem mem_permV12 {LO HI : Fin 6 → QR} (x : Fin 6 → ℝ)
    (hx : (BoxN.mk LO HI).mem x) :
    (BoxN.mk (permQR12 LO) (permQR12 HI)).mem (permV12 x) := by
  intro i
  change ((permQR12 LO i).toQ : ℝ) ≤ permV12 x i ∧
    permV12 x i ≤ ((permQR12 HI i).toQ : ℝ)
  rw [pV12, pQ12]
  exact hx (pidx12 i)

theorem targetDX_perm12 (v : Fin 6 → ℝ) : targetDX (permV12 v) = targetDX v := by
  have h : ∀ w : Fin 6 → ℝ, targetDX w =
      deltaX (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) (w ⟨1, by omega⟩ * w ⟨1, by omega⟩)
        (w ⟨2, by omega⟩ * w ⟨2, by omega⟩) (w ⟨3, by omega⟩ * w ⟨3, by omega⟩)
        (w ⟨4, by omega⟩ * w ⟨4, by omega⟩) (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w => targetDX_eq
  rw [h, h]
  simp only [permV12, pidx12,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [deltaX_sym12 ((v 0) * (v 0)) ((v 2) * (v 2)) ((v 1) * (v 1)) ((v 3) * (v 3)) ((v 5) * (v 5)) ((v 4) * (v 4))]

theorem targetEA_perm12 {v : Fin 6 → ℝ} (hnn : ∀ i, (0 : ℝ) ≤ v i) :
    targetEA (permV12 v) = targetEA v := by
  have hnn' : ∀ i, (0 : ℝ) ≤ permV12 v i := by
    intro i
    rw [pV12]
    exact hnn (pidx12 i)
  have h : ∀ (w : Fin 6 → ℝ), (0 : ℝ) ≤ w ⟨0, by omega⟩ → (0 : ℝ) ≤ w ⟨1, by omega⟩ →
      (0 : ℝ) ≤ w ⟨2, by omega⟩ → (0 : ℝ) ≤ w ⟨3, by omega⟩ →
      (0 : ℝ) ≤ w ⟨4, by omega⟩ → (0 : ℝ) ≤ w ⟨5, by omega⟩ →
      targetEA w = -eulerAX_t11 (w ⟨0, by omega⟩ * w ⟨0, by omega⟩)
        (w ⟨1, by omega⟩ * w ⟨1, by omega⟩) (w ⟨2, by omega⟩ * w ⟨2, by omega⟩)
        (w ⟨3, by omega⟩ * w ⟨3, by omega⟩) (w ⟨4, by omega⟩ * w ⟨4, by omega⟩)
        (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w g0 g1 g2 g3 g4 g5 => targetEA_eq g0 g1 g2 g3 g4 g5
  rw [h (permV12 v) (hnn' ⟨0, by omega⟩) (hnn' ⟨1, by omega⟩) (hnn' ⟨2, by omega⟩)
      (hnn' ⟨3, by omega⟩) (hnn' ⟨4, by omega⟩) (hnn' ⟨5, by omega⟩),
    h v (hnn ⟨0, by omega⟩) (hnn ⟨1, by omega⟩) (hnn ⟨2, by omega⟩)
      (hnn ⟨3, by omega⟩) (hnn ⟨4, by omega⟩) (hnn ⟨5, by omega⟩)]
  simp only [permV12, pidx12,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [eulerAX_sym12 ((v 0) * (v 0)) ((v 2) * (v 2)) ((v 1) * (v 1)) ((v 3) * (v 3)) ((v 5) * (v 5)) ((v 4) * (v 4))]

theorem cover12 {LO HI : Fin 6 → QR}
    (hbox : qrBoxOK LO HI)
    (h : ∀ z, (BoxN.mk (permQR12 LO) (permQR12 HI)).mem z →
      (0 < targetDX z ∨ 0 < targetEA z))
    (x : Fin 6 → ℝ) (hx : (BoxN.mk LO HI).mem x) :
    (0 < targetDX x ∨ 0 < targetEA x) := by
  have hnn : ∀ i, (0 : ℝ) ≤ x i := fun i =>
    le_trans (le_of_lt (by exact_mod_cast (hbox i).1)) (hx i).1
  have hnn' : ∀ i, (0 : ℝ) ≤ permV12 x i := by
    intro i
    rw [pV12]
    exact hnn (pidx12 i)
  rcases h (permV12 x) (mem_permV12 x hx) with hd | he
  · exact Or.inl (by rw [targetDX_perm12 x] at hd; exact hd)
  · exact Or.inr (by rw [targetEA_perm12 hnn] at he; exact he)

def pidx012 : Fin 6 → Fin 6 :=
  ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨3, by omega⟩]

def permV012 (v : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => v (pidx012 i)

def permQR012 (q : Fin 6 → QR) : Fin 6 → QR := fun i => q (pidx012 i)

theorem pV012 (v : Fin 6 → ℝ) (i : Fin 6) : permV012 v i = v (pidx012 i) := rfl

theorem pQ012 (q : Fin 6 → QR) (i : Fin 6) : permQR012 q i = q (pidx012 i) := rfl

theorem mem_permV012 {LO HI : Fin 6 → QR} (x : Fin 6 → ℝ)
    (hx : (BoxN.mk LO HI).mem x) :
    (BoxN.mk (permQR012 LO) (permQR012 HI)).mem (permV012 x) := by
  intro i
  change ((permQR012 LO i).toQ : ℝ) ≤ permV012 x i ∧
    permV012 x i ≤ ((permQR012 HI i).toQ : ℝ)
  rw [pV012, pQ012]
  exact hx (pidx012 i)

theorem targetDX_perm012 (v : Fin 6 → ℝ) : targetDX (permV012 v) = targetDX v := by
  have h : ∀ w : Fin 6 → ℝ, targetDX w =
      deltaX (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) (w ⟨1, by omega⟩ * w ⟨1, by omega⟩)
        (w ⟨2, by omega⟩ * w ⟨2, by omega⟩) (w ⟨3, by omega⟩ * w ⟨3, by omega⟩)
        (w ⟨4, by omega⟩ * w ⟨4, by omega⟩) (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w => targetDX_eq
  rw [h, h]
  simp only [permV012, pidx012,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [deltaX_sym012 ((v 1) * (v 1)) ((v 2) * (v 2)) ((v 0) * (v 0)) ((v 4) * (v 4)) ((v 5) * (v 5)) ((v 3) * (v 3))]

theorem targetEA_perm012 {v : Fin 6 → ℝ} (hnn : ∀ i, (0 : ℝ) ≤ v i) :
    targetEA (permV012 v) = targetEA v := by
  have hnn' : ∀ i, (0 : ℝ) ≤ permV012 v i := by
    intro i
    rw [pV012]
    exact hnn (pidx012 i)
  have h : ∀ (w : Fin 6 → ℝ), (0 : ℝ) ≤ w ⟨0, by omega⟩ → (0 : ℝ) ≤ w ⟨1, by omega⟩ →
      (0 : ℝ) ≤ w ⟨2, by omega⟩ → (0 : ℝ) ≤ w ⟨3, by omega⟩ →
      (0 : ℝ) ≤ w ⟨4, by omega⟩ → (0 : ℝ) ≤ w ⟨5, by omega⟩ →
      targetEA w = -eulerAX_t11 (w ⟨0, by omega⟩ * w ⟨0, by omega⟩)
        (w ⟨1, by omega⟩ * w ⟨1, by omega⟩) (w ⟨2, by omega⟩ * w ⟨2, by omega⟩)
        (w ⟨3, by omega⟩ * w ⟨3, by omega⟩) (w ⟨4, by omega⟩ * w ⟨4, by omega⟩)
        (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w g0 g1 g2 g3 g4 g5 => targetEA_eq g0 g1 g2 g3 g4 g5
  rw [h (permV012 v) (hnn' ⟨0, by omega⟩) (hnn' ⟨1, by omega⟩) (hnn' ⟨2, by omega⟩)
      (hnn' ⟨3, by omega⟩) (hnn' ⟨4, by omega⟩) (hnn' ⟨5, by omega⟩),
    h v (hnn ⟨0, by omega⟩) (hnn ⟨1, by omega⟩) (hnn ⟨2, by omega⟩)
      (hnn ⟨3, by omega⟩) (hnn ⟨4, by omega⟩) (hnn ⟨5, by omega⟩)]
  simp only [permV012, pidx012,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [eulerAX_sym012 ((v 1) * (v 1)) ((v 2) * (v 2)) ((v 0) * (v 0)) ((v 4) * (v 4)) ((v 5) * (v 5)) ((v 3) * (v 3))]

theorem cover012 {LO HI : Fin 6 → QR}
    (hbox : qrBoxOK LO HI)
    (h : ∀ z, (BoxN.mk (permQR012 LO) (permQR012 HI)).mem z →
      (0 < targetDX z ∨ 0 < targetEA z))
    (x : Fin 6 → ℝ) (hx : (BoxN.mk LO HI).mem x) :
    (0 < targetDX x ∨ 0 < targetEA x) := by
  have hnn : ∀ i, (0 : ℝ) ≤ x i := fun i =>
    le_trans (le_of_lt (by exact_mod_cast (hbox i).1)) (hx i).1
  have hnn' : ∀ i, (0 : ℝ) ≤ permV012 x i := by
    intro i
    rw [pV012]
    exact hnn (pidx012 i)
  rcases h (permV012 x) (mem_permV012 x hx) with hd | he
  · exact Or.inl (by rw [targetDX_perm012 x] at hd; exact hd)
  · exact Or.inr (by rw [targetEA_perm012 hnn] at he; exact he)

def pidx021 : Fin 6 → Fin 6 :=
  ![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]

def permV021 (v : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => v (pidx021 i)

def permQR021 (q : Fin 6 → QR) : Fin 6 → QR := fun i => q (pidx021 i)

theorem pV021 (v : Fin 6 → ℝ) (i : Fin 6) : permV021 v i = v (pidx021 i) := rfl

theorem pQ021 (q : Fin 6 → QR) (i : Fin 6) : permQR021 q i = q (pidx021 i) := rfl

theorem mem_permV021 {LO HI : Fin 6 → QR} (x : Fin 6 → ℝ)
    (hx : (BoxN.mk LO HI).mem x) :
    (BoxN.mk (permQR021 LO) (permQR021 HI)).mem (permV021 x) := by
  intro i
  change ((permQR021 LO i).toQ : ℝ) ≤ permV021 x i ∧
    permV021 x i ≤ ((permQR021 HI i).toQ : ℝ)
  rw [pV021, pQ021]
  exact hx (pidx021 i)

theorem targetDX_perm021 (v : Fin 6 → ℝ) : targetDX (permV021 v) = targetDX v := by
  have h : ∀ w : Fin 6 → ℝ, targetDX w =
      deltaX (w ⟨0, by omega⟩ * w ⟨0, by omega⟩) (w ⟨1, by omega⟩ * w ⟨1, by omega⟩)
        (w ⟨2, by omega⟩ * w ⟨2, by omega⟩) (w ⟨3, by omega⟩ * w ⟨3, by omega⟩)
        (w ⟨4, by omega⟩ * w ⟨4, by omega⟩) (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w => targetDX_eq
  rw [h, h]
  simp only [permV021, pidx021,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [deltaX_sym021 ((v 2) * (v 2)) ((v 0) * (v 0)) ((v 1) * (v 1)) ((v 5) * (v 5)) ((v 3) * (v 3)) ((v 4) * (v 4))]

theorem targetEA_perm021 {v : Fin 6 → ℝ} (hnn : ∀ i, (0 : ℝ) ≤ v i) :
    targetEA (permV021 v) = targetEA v := by
  have hnn' : ∀ i, (0 : ℝ) ≤ permV021 v i := by
    intro i
    rw [pV021]
    exact hnn (pidx021 i)
  have h : ∀ (w : Fin 6 → ℝ), (0 : ℝ) ≤ w ⟨0, by omega⟩ → (0 : ℝ) ≤ w ⟨1, by omega⟩ →
      (0 : ℝ) ≤ w ⟨2, by omega⟩ → (0 : ℝ) ≤ w ⟨3, by omega⟩ →
      (0 : ℝ) ≤ w ⟨4, by omega⟩ → (0 : ℝ) ≤ w ⟨5, by omega⟩ →
      targetEA w = -eulerAX_t11 (w ⟨0, by omega⟩ * w ⟨0, by omega⟩)
        (w ⟨1, by omega⟩ * w ⟨1, by omega⟩) (w ⟨2, by omega⟩ * w ⟨2, by omega⟩)
        (w ⟨3, by omega⟩ * w ⟨3, by omega⟩) (w ⟨4, by omega⟩ * w ⟨4, by omega⟩)
        (w ⟨5, by omega⟩ * w ⟨5, by omega⟩) :=
    fun w g0 g1 g2 g3 g4 g5 => targetEA_eq g0 g1 g2 g3 g4 g5
  rw [h (permV021 v) (hnn' ⟨0, by omega⟩) (hnn' ⟨1, by omega⟩) (hnn' ⟨2, by omega⟩)
      (hnn' ⟨3, by omega⟩) (hnn' ⟨4, by omega⟩) (hnn' ⟨5, by omega⟩),
    h v (hnn ⟨0, by omega⟩) (hnn ⟨1, by omega⟩) (hnn ⟨2, by omega⟩)
      (hnn ⟨3, by omega⟩) (hnn ⟨4, by omega⟩) (hnn ⟨5, by omega⟩)]
  simp only [permV021, pidx021,
    show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3, by omega⟩ : Fin 6) = 3 from rfl,
    show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, show (⟨5, by omega⟩ : Fin 6) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    Matrix.cons_val_fin_one]
  rw [eulerAX_sym021 ((v 2) * (v 2)) ((v 0) * (v 0)) ((v 1) * (v 1)) ((v 5) * (v 5)) ((v 3) * (v 3)) ((v 4) * (v 4))]

theorem cover021 {LO HI : Fin 6 → QR}
    (hbox : qrBoxOK LO HI)
    (h : ∀ z, (BoxN.mk (permQR021 LO) (permQR021 HI)).mem z →
      (0 < targetDX z ∨ 0 < targetEA z))
    (x : Fin 6 → ℝ) (hx : (BoxN.mk LO HI).mem x) :
    (0 < targetDX x ∨ 0 < targetEA x) := by
  have hnn : ∀ i, (0 : ℝ) ≤ x i := fun i =>
    le_trans (le_of_lt (by exact_mod_cast (hbox i).1)) (hx i).1
  have hnn' : ∀ i, (0 : ℝ) ≤ permV021 x i := by
    intro i
    rw [pV021]
    exact hnn (pidx021 i)
  rcases h (permV021 x) (mem_permV021 x hx) with hd | he
  · exact Or.inl (by rw [targetDX_perm021 x] at hd; exact hd)
  · exact Or.inr (by rw [targetEA_perm021 hnn] at he; exact he)


#print axioms cover01


end Kepler.Text.TaylorSecond.NLI6.Has1Family
