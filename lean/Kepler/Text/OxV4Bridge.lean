/-
Kepler.Text.OxV4Bridge — lane `ox-v4-bridge-f1-pilot-w1` (2026-12-09).

Generic Klein four-group (`V4`) bridge for the Ox `gamma4fgcy` debt family
(`nliOx3q1h_n{1,2,3,4}_i*`, 106 open debts; recon `ox-v4-sym-pilot-w1`).
The four "hminus" coordinates `(y2, y3, y5, y6)` share one interval in every
debt box, and every debt left-hand side (`oxGenF`) is exactly invariant under
`V4 = {id, (2 3)(5 6), (2 5)(3 6), (2 6)(3 5)}`; hence positivity on the
fundamental domain `y2 = min (y2,y3,y5,y6)` lifts to the whole box
(`ox_v4_lift`), and a certified box certifies each mirror box for free
(`ox_perm{1,2,3}_subbox`) — the two facts behind the M4a/M4b orbit trees.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement,
definition or checker is modified (`Cover6.PosTree6` untouched).
-/
import Kepler.Text.OxXSpaceBridge
import Kepler.Text.TaylorSecond.NLI6.Cover6
import Mathlib.Data.Fin.VecNotation

namespace Kepler.Text

open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (toQ_le)
set_option autoImplicit false
/-! ## 1. The Klein four-group on `(y2, y3, y5, y6)` -/

/-- `(2 3)(5 6)` — verbatim `StmtBridge573.perm1`. -/
def oxPerm1 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 2, x 1, x 3, x 5, x 4]
/-- `(2 5)(3 6)` — verbatim `StmtBridge573.perm2`. -/
def oxPerm2 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 4, x 5, x 3, x 1, x 2]
/-- `(2 6)(3 5)` — verbatim `StmtBridge573.perm3`. -/
def oxPerm3 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 5, x 4, x 3, x 2, x 1]

def oxIdx1 : Fin 6 → Fin 6 := ![0, 2, 1, 3, 5, 4]
def oxIdx2 : Fin 6 → Fin 6 := ![0, 4, 5, 3, 1, 2]
def oxIdx3 : Fin 6 → Fin 6 := ![0, 5, 4, 3, 2, 1]

theorem oxPerm1_eq (x : Fin 6 → ℝ) : oxPerm1 x = fun i => x (oxIdx1 i) := by
  funext i; fin_cases i <;> rfl
theorem oxPerm2_eq (x : Fin 6 → ℝ) : oxPerm2 x = fun i => x (oxIdx2 i) := by
  funext i; fin_cases i <;> rfl
theorem oxPerm3_eq (x : Fin 6 → ℝ) : oxPerm3 x = fun i => x (oxIdx3 i) := by
  funext i; fin_cases i <;> rfl

/-! ## 2. The generic debt LHS and its `V4` invariance -/

/-- The generic Ox debt left-hand side (`bumpFlag = 1` only for `n = 1`). -/
noncomputable def oxGenF (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) : ℝ :=
  gcoef * gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun
    + bumpFlag * (bump (y 0 / 2) - bump (y 3 / 2))
    + B * dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    + a * y 0 + b * (y 1 + y 2 + y 4 + y 5) + c

theorem volY_perm1 (y1 y2 y3 y4 y5 y6 : ℝ) : volY y1 y3 y2 y4 y6 y5 = volY y1 y2 y3 y4 y5 y6 := by
  unfold volY volXf
  rw [show deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) from by unfold deltaX; ring]
theorem volY_perm3 (y1 y2 y3 y4 y5 y6 : ℝ) : volY y1 y6 y5 y4 y3 y2 = volY y1 y2 y3 y4 y5 y6 := by
  unfold volY volXf
  rw [show deltaX (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) from by unfold deltaX; ring]

theorem vol4f_perm1 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    vol4f y1 y3 y2 y4 y6 y5 f = vol4f y1 y2 y3 y4 y5 y6 f := by
  rw [vol4f_eq, vol4f_eq]
  rw [show dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 from (dihY_sym23 y1 y2 y3 y4 y5 y6).symm,
    show dihY y3 y2 y1 y6 y5 y4 = dihY y3 y1 y2 y6 y4 y5 from (dihY_sym23 y3 y1 y2 y6 y4 y5).symm,
    show dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 from (dihY_sym23 y2 y3 y1 y5 y6 y4).symm,
    show dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 from (dihY_sym26 y4 y3 y5 y1 y6 y2).symm]
  ring

theorem vol4f_perm3 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    vol4f y1 y6 y5 y4 y3 y2 f = vol4f y1 y2 y3 y4 y5 y6 f := by
  rw [vol4f_eq, vol4f_eq]
  rw [show dihY y1 y6 y5 y4 y3 y2 = dihY y1 y2 y3 y4 y5 y6 from (dihY_sym26 y1 y2 y3 y4 y5 y6).symm,
    show dihY y6 y5 y1 y3 y2 y4 = dihY y6 y1 y5 y3 y4 y2 from (dihY_sym23 y6 y1 y5 y3 y4 y2).symm,
    show dihY y4 y5 y3 y1 y2 y6 = dihY y4 y3 y5 y1 y6 y2 from (dihY_sym23 y4 y3 y5 y1 y6 y2).symm,
    show dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 from (dihY_sym23 y2 y3 y1 y5 y6 y4).symm]
  ring

theorem oxGenF_perm1 (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) :
    oxGenF gcoef bumpFlag B a b c (oxPerm1 y) = oxGenF gcoef bumpFlag B a b c y := by
  have hv := volY_perm1 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
  have h4 := vol4f_perm1 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun
  have hd := (dihY_sym23 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)).symm
  unfold oxGenF gamma4fgcy
  rw [show (oxPerm1 y) 0 = y 0 from rfl, show (oxPerm1 y) 1 = y 2 from rfl, show (oxPerm1 y) 2 = y 1 from rfl,
    show (oxPerm1 y) 3 = y 3 from rfl, show (oxPerm1 y) 4 = y 5 from rfl, show (oxPerm1 y) 5 = y 4 from rfl]
  rw [hv, h4, hd]
  ring

theorem oxGenF_perm3 (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) :
    oxGenF gcoef bumpFlag B a b c (oxPerm3 y) = oxGenF gcoef bumpFlag B a b c y := by
  have hv := volY_perm3 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
  have h4 := vol4f_perm3 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun
  have hd := (dihY_sym26 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)).symm
  unfold oxGenF gamma4fgcy
  rw [show (oxPerm3 y) 0 = y 0 from rfl, show (oxPerm3 y) 1 = y 5 from rfl, show (oxPerm3 y) 2 = y 4 from rfl,
    show (oxPerm3 y) 3 = y 3 from rfl, show (oxPerm3 y) 4 = y 2 from rfl, show (oxPerm3 y) 5 = y 1 from rfl]
  rw [hv, h4, hd]
  ring

/-- `perm2 = perm1 ∘ perm3`, so its invariance is free. -/
theorem oxGenF_perm2 (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) :
    oxGenF gcoef bumpFlag B a b c (oxPerm2 y) = oxGenF gcoef bumpFlag B a b c y := by
  have h : oxPerm2 y = oxPerm1 (oxPerm3 y) := by funext i; fin_cases i <;> rfl
  rw [h, oxGenF_perm1, oxGenF_perm3]

/-! ## 3. Lifting fundamental-domain positivity to the whole box -/

/-- Bool check: the `p`-image of `bSub` lies inside `bSup`. -/
def boxPermSubB (p : Fin 6 → Fin 6) (bSub bSup : Box6) : Bool :=
  (List.finRange 6).all fun i =>
    (bSup.lo i).le (bSub.lo (p i)) && (bSub.hi (p i)).le (bSup.hi i)

/-- **Soundness of `boxPermSubB`** at the real level. -/
theorem boxPermSubB_sound {p : Fin 6 → Fin 6} {bSub bSup : Box6}
    (h : boxPermSubB p bSub bSup = true) {i : Fin 6} :
    ((bSup.lo i).toQ : ℝ) ≤ ((bSub.lo (p i)).toQ : ℝ) ∧
      ((bSub.hi (p i)).toQ : ℝ) ≤ ((bSup.hi i).toQ : ℝ) := by
  have h' := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at h'
  exact ⟨by exact_mod_cast (toQ_le _ _).mp h'.1, by exact_mod_cast (toQ_le _ _).mp h'.2⟩

/-- **`V4` lift**: positivity on the fundamental domain `y2 = min (y2,y3,y5,y6)`
implies positivity on the whole box (`StmtBridge573.v4_lift`, invariance
abstracted; `hBk` is the exact `boxPermSubB` invariance of `B`). -/
theorem ox_v4_lift {F : (Fin 6 → ℝ) → ℝ} {B : Box6}
    (hB1 : boxPermSubB oxIdx1 B B = true) (hB2 : boxPermSubB oxIdx2 B B = true)
    (hB3 : boxPermSubB oxIdx3 B B = true)
    (h1 : ∀ x, F (oxPerm1 x) = F x) (h2 : ∀ x, F (oxPerm2 x) = F x)
    (h3 : ∀ x, F (oxPerm3 x) = F x)
    (hv4 : ∀ x, B.mem x → (x 1 ≤ x 2 ∧ x 1 ≤ x 4 ∧ x 1 ≤ x 5) → 0 < F x) :
    ∀ x, B.mem x → 0 < F x := by
  intro x hx
  have m1 : B.mem (fun i => x (oxIdx1 i)) := by
    intro i; obtain ⟨a, b⟩ := boxPermSubB_sound hB1 (i := i)
    exact ⟨le_trans a (hx _).1, le_trans (hx _).2 b⟩
  have m2 : B.mem (fun i => x (oxIdx2 i)) := by
    intro i; obtain ⟨a, b⟩ := boxPermSubB_sound hB2 (i := i)
    exact ⟨le_trans a (hx _).1, le_trans (hx _).2 b⟩
  have m3 : B.mem (fun i => x (oxIdx3 i)) := by
    intro i; obtain ⟨a, b⟩ := boxPermSubB_sound hB3 (i := i)
    exact ⟨le_trans a (hx _).1, le_trans (hx _).2 b⟩
  by_cases h12 : x 1 ≤ x 2
  · by_cases h45 : x 4 ≤ x 5
    · by_cases h14 : x 1 ≤ x 4
      · exact hv4 x hx ⟨h12, h14, le_trans h14 h45⟩
      · have h41 : x 4 ≤ x 1 := le_of_not_ge h14
        rw [← h2 x, oxPerm2_eq]
        exact hv4 _ m2 ⟨h45, h41, le_trans h41 h12⟩
    · have h54 : x 5 ≤ x 4 := le_of_not_ge h45
      by_cases h15 : x 1 ≤ x 5
      · exact hv4 x hx ⟨h12, le_trans h15 h54, h15⟩
      · have h51 : x 5 ≤ x 1 := le_of_not_ge h15
        rw [← h3 x, oxPerm3_eq]
        exact hv4 _ m3 ⟨h54, le_trans h51 h12, h51⟩
  · have h21 : x 2 ≤ x 1 := le_of_not_ge h12
    by_cases h45 : x 4 ≤ x 5
    · by_cases h24 : x 2 ≤ x 4
      · rw [← h1 x, oxPerm1_eq]
        exact hv4 _ m1 ⟨h21, le_trans h24 h45, h24⟩
      · have h42 : x 4 ≤ x 2 := le_of_not_ge h24
        rw [← h2 x, oxPerm2_eq]
        exact hv4 _ m2 ⟨h45, le_trans h42 h21, h42⟩
    · have h54 : x 5 ≤ x 4 := le_of_not_ge h45
      by_cases h25 : x 2 ≤ x 5
      · rw [← h1 x, oxPerm1_eq]
        exact hv4 _ m1 ⟨h21, h25, le_trans h25 h54⟩
      · have h52 : x 5 ≤ x 2 := le_of_not_ge h25
        rw [← h3 x, oxPerm3_eq]
        exact hv4 _ m3 ⟨h54, h52, le_trans h52 h21⟩

/-! ## 4. Exact mirror-box reuse (M4a / M4b orbit leaves) -/

/-- **Mirror-box reuse**: a leaf positivity theorem on `bSup`, transported
along the index map `p` to any sub-box of the mirror image. -/
theorem ox_perm_subbox_pos {F : (Fin 6 → ℝ) → ℝ} (p : Fin 6 → Fin 6)
    (hF : ∀ x, F (fun i => x (p i)) = F x)
    {bSub bSup : Box6} (hsub : boxPermSubB p bSub bSup = true)
    (hpos : ∀ x, bSup.mem x → 0 < F x) :
    ∀ x, bSub.mem x → 0 < F x := by
  intro x hx
  rw [← hF x]
  refine hpos (fun i => x (p i)) fun i => ?_
  obtain ⟨h1, h2⟩ := boxPermSubB_sound hsub (i := i)
  exact ⟨le_trans h1 (hx (p i)).1, le_trans (hx (p i)).2 h2⟩

theorem ox_perm1_subbox {F : (Fin 6 → ℝ) → ℝ} (hF : ∀ x, F (oxPerm1 x) = F x)
    {bSub bSup : Box6} (hsub : boxPermSubB oxIdx1 bSub bSup = true)
    (hpos : ∀ x, bSup.mem x → 0 < F x) : ∀ x, bSub.mem x → 0 < F x :=
  ox_perm_subbox_pos oxIdx1 (fun x => by rw [← oxPerm1_eq]; exact hF x) hsub hpos
theorem ox_perm2_subbox {F : (Fin 6 → ℝ) → ℝ} (hF : ∀ x, F (oxPerm2 x) = F x)
    {bSub bSup : Box6} (hsub : boxPermSubB oxIdx2 bSub bSup = true)
    (hpos : ∀ x, bSup.mem x → 0 < F x) : ∀ x, bSub.mem x → 0 < F x :=
  ox_perm_subbox_pos oxIdx2 (fun x => by rw [← oxPerm2_eq]; exact hF x) hsub hpos
theorem ox_perm3_subbox {F : (Fin 6 → ℝ) → ℝ} (hF : ∀ x, F (oxPerm3 x) = F x)
    {bSub bSup : Box6} (hsub : boxPermSubB oxIdx3 bSub bSup = true)
    (hpos : ∀ x, bSup.mem x → 0 < F x) : ∀ x, bSub.mem x → 0 < F x :=
  ox_perm_subbox_pos oxIdx3 (fun x => by rw [← oxPerm3_eq]; exact hF x) hsub hpos

end Kepler.Text
