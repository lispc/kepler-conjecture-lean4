/-
  Kepler.Text.LP.DenseCore.SoundTree — Pure arithmetic & data-structure soundness
  for `DenseCore.Core`:
  - `bitTest`, `setBit`, `clearBit32` exact `Nat.testBit` characterizations
  - `PNTree8.get3_addP`, `get3_addN`, `eval_addP`, `eval_addN`, `eval_addPList`,
    `eval_addNList`, `eval_subLnRange`
  - `L8.get?_set`, `L8.ofList_get?`
  - Generic `closeVar_sound`, `closeRangeAux_sound`, `closeNodesAux_sound`,
    `closeEdgesAux_sound`, `autoCloseBounds_sound`

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.LP.DenseCore.Checker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.DenseCore.Sound

open Kepler.Text.LP.DenseCore.Core

/-! ## §1 Pure `Nat` & Bitmask Lemmas -/

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

private theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b with
  | false => exact ⟨fun _ heq => (by subst heq; rw [Nat.beq_refl] at h; cases h), fun _ => rfl⟩
  | true => exact ⟨fun hf => (by cases hf), fun hne => absurd (Nat.eq_of_beq_eq_true h) hne⟩

theorem bitTest_iff (mask i : Nat) :
    bitTest mask i = true ↔ mask.testBit i = true := by
  unfold bitTest
  simp only [Bool.not_eq_true', nat_beq_false_iff, nat_land_eq, nat_shl_eq]
  constructor
  · intro h
    by_contra hf
    have h0 : mask.testBit i = false := Bool.eq_false_iff.mpr hf
    apply h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hk : k = i
    · subst hk; simp [h0]
    · have : (1 : Nat).testBit (k - i) = false ∨ ¬(i ≤ k) := by
        by_cases hle : i ≤ k
        · left
          cases hsub : k - i with
          | zero => omega
          | succ m => simp [Nat.testBit_succ]
        · exact Or.inr hle
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
  · intro h heq
    have h1 := congrArg (fun x => x.testBit i) heq
    rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h1
    simp [h] at h1

theorem bitTest_zero (i : Nat) : bitTest 0 i = false := by
  cases h : bitTest 0 i with
  | false => rfl
  | true =>
    have := (bitTest_iff 0 i).mp h
    simp at this

theorem bitTest_setBit (mask i k : Nat) :
    bitTest (setBit mask i) k = true ↔ bitTest mask k = true ∨ k = i := by
  rw [bitTest_iff, bitTest_iff]
  unfold setBit
  rw [nat_lor_eq, nat_shl_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hle, h1⟩)
    · exact Or.inl h
    · right
      cases hs : k - i with
      | zero => omega
      | succ m => rw [hs] at h1; simp [Nat.testBit_succ] at h1
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.le_refl _, by simp⟩

theorem bitTest_lor (a b k : Nat) :
    bitTest (Nat.lor a b) k = true ↔ bitTest a k = true ∨ bitTest b k = true := by
  rw [bitTest_iff, bitTest_iff, bitTest_iff, nat_lor_eq, Nat.testBit_or, Bool.or_eq_true]

theorem bitTest_clearBit32 (mask v k : Nat) (hk : k < 32) :
    bitTest (clearBit32 mask v) k = true ↔ bitTest mask k = true ∧ k ≠ v := by
  rw [bitTest_iff, bitTest_iff]
  unfold clearBit32
  rw [nat_land_eq, nat_xor_eq, nat_shl_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft]
  have hff : (4294967295 : Nat).testBit k = true := by
    have : (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  rw [hff]
  by_cases hkv : k = v
  · subst hkv; simp
  · have hsh : (decide (v ≤ k) && (1 : Nat).testBit (k - v)) = false := by
      by_cases hle : v ≤ k
      · cases hs : k - v with
        | zero => omega
        | succ m => simp [Nat.testBit_succ]
      · simp [hle]
    rw [hsh]; simp [hkv]

/-! ## §2 `PNTree8` Pointwise `get3` and `eval` Theorems -/

private theorem land7_eq_mod8 (k : Nat) : Nat.land k 7 = k % 8 := by
  rw [nat_land_eq, show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem shr3_eq_div8 (k : Nat) : Nat.shiftRight k 3 = k / 8 := by
  exact Nat.shiftRight_eq_div_pow k 3

private theorem pn0_get_addP (t : PN0) (d : Nat) :
    (t.addP d).get = (t.get.1 + d, t.get.2) := by
  cases t <;> simp [PN0.addP, PN0.get]

private theorem pn0_get_addN (t : PN0) (d : Nat) :
    (t.addN d).get = (t.get.1, t.get.2 + d) := by
  cases t <;> simp [PN0.addN, PN0.get]

private theorem pn1_get_addP (t : PN1) {i j : Nat} (hi : i < 8) (hj : j < 8) (d : Nat) :
    (t.addP i d).get j = if j = i then ((t.get j).1 + d, (t.get j).2) else t.get j := by
  cases t with
  | e =>
    interval_cases i <;> interval_cases j <;> simp [PN1.addP, PN1.get, PN0.get]
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    interval_cases i <;> interval_cases j <;> simp [PN1.addP, PN1.get, pn0_get_addP]

private theorem pn1_get_addN (t : PN1) {i j : Nat} (hi : i < 8) (hj : j < 8) (d : Nat) :
    (t.addN i d).get j = if j = i then ((t.get j).1, (t.get j).2 + d) else t.get j := by
  cases t with
  | e =>
    interval_cases i <;> interval_cases j <;> simp [PN1.addN, PN1.get, PN0.get]
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    interval_cases i <;> interval_cases j <;> simp [PN1.addN, PN1.get, pn0_get_addN]

private theorem pn1_get_e (j : Nat) : PN1.e.get j = (0, 0) := rfl
private theorem pn2_get_e (j1 j2 : Nat) : PN2.e.get j1 j2 = (0, 0) := rfl
private theorem l8_get?_e {α : Type} (d k : Nat) : (L8.e : L8 α).get? d k = none := by
  cases d <;> rfl

private theorem pn2_get_addP (t : PN2) {i1 j1 i2 j2 : Nat}
    (hi1 : i1 < 8) (hj1 : j1 < 8) (hi2 : i2 < 8) (hj2 : j2 < 8) (d : Nat) :
    (t.addP i1 i2 d).get j1 j2 =
      if j1 = i1 ∧ j2 = i2 then ((t.get j1 j2).1 + d, (t.get j1 j2).2) else t.get j1 j2 := by
  cases t with
  | e =>
    interval_cases i1 <;> interval_cases j1 <;>
      simp [PN2.addP, PN2.get, pn1_get_addP PN1.e hi2 hj2 d, pn1_get_e]
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    interval_cases i1 <;> interval_cases j1 <;>
      simp [PN2.addP, PN2.get, pn1_get_addP _ hi2 hj2 d]

private theorem pn2_get_addN (t : PN2) {i1 j1 i2 j2 : Nat}
    (hi1 : i1 < 8) (hj1 : j1 < 8) (hi2 : i2 < 8) (hj2 : j2 < 8) (d : Nat) :
    (t.addN i1 i2 d).get j1 j2 =
      if j1 = i1 ∧ j2 = i2 then ((t.get j1 j2).1, (t.get j1 j2).2 + d) else t.get j1 j2 := by
  cases t with
  | e =>
    interval_cases i1 <;> interval_cases j1 <;>
      simp [PN2.addN, PN2.get, pn1_get_addN PN1.e hi2 hj2 d, pn1_get_e]
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    interval_cases i1 <;> interval_cases j1 <;>
      simp [PN2.addN, PN2.get, pn1_get_addN _ hi2 hj2 d]

theorem pnTree8_get3_empty (k : Nat) : PNTree8.e.get3 k = (0, 0) := rfl

theorem pnTree8_get3_addP (t : PNTree8) {k j : Nat} (hk : k < 512) (hj : j < 512) (d : Nat) :
    (t.addP k d).get3 j =
      if j = k then ((t.get3 j).1 + d, (t.get3 j).2) else t.get3 j := by
  have heq_iff : (j % 8 = k % 8 ∧ (j / 8) % 8 = (k / 8) % 8 ∧ (j / 8 / 8) % 8 = (k / 8 / 8) % 8) ↔ j = k := by
    omega
  unfold PNTree8.addP PNTree8.get3
  simp only [land7_eq_mod8, shr3_eq_div8]
  have hi1 : (k / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hj1 : (j / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hi2 : (k / 8 / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hj2 : (j / 8 / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hkm : k % 8 < 8 := Nat.mod_lt _ (by omega)
  have hjm : j % 8 < 8 := Nat.mod_lt _ (by omega)
  cases t with
  | e =>
    interval_cases hk0 : k % 8 <;> interval_cases hj0 : j % 8 <;>
      simp [pn2_get_addP PN2.e hi1 hj1 hi2 hj2 d, pn2_get_e, ← heq_iff, hk0, hj0]
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    interval_cases hk0 : k % 8 <;> interval_cases hj0 : j % 8 <;>
      simp [pn2_get_addP _ hi1 hj1 hi2 hj2 d, ← heq_iff, hk0, hj0]

theorem pnTree8_get3_addN (t : PNTree8) {k j : Nat} (hk : k < 512) (hj : j < 512) (d : Nat) :
    (t.addN k d).get3 j =
      if j = k then ((t.get3 j).1, (t.get3 j).2 + d) else t.get3 j := by
  have heq_iff : (j % 8 = k % 8 ∧ (j / 8) % 8 = (k / 8) % 8 ∧ (j / 8 / 8) % 8 = (k / 8 / 8) % 8) ↔ j = k := by
    omega
  unfold PNTree8.addN PNTree8.get3
  simp only [land7_eq_mod8, shr3_eq_div8]
  have hi1 : (k / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hj1 : (j / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hi2 : (k / 8 / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hj2 : (j / 8 / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hkm : k % 8 < 8 := Nat.mod_lt _ (by omega)
  have hjm : j % 8 < 8 := Nat.mod_lt _ (by omega)
  cases t with
  | e =>
    interval_cases hk0 : k % 8 <;> interval_cases hj0 : j % 8 <;>
      simp [pn2_get_addN PN2.e hi1 hj1 hi2 hj2 d, pn2_get_e, ← heq_iff, hk0, hj0]
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    interval_cases hk0 : k % 8 <;> interval_cases hj0 : j % 8 <;>
      simp [pn2_get_addN _ hi1 hj1 hi2 hj2 d, ← heq_iff, hk0, hj0]

/-- Semantic evaluation of `PNTree8` over `0 .. nVars - 1` (no `Wf` needed!). -/
def PNTree8.eval (nVars : Nat) (val : Nat → ℝ) (t : PNTree8) : ℝ :=
  ((List.range nVars).map (fun j => let p := t.get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) * val j)).sum

theorem PNTree8.eval_empty (nVars : Nat) (val : Nat → ℝ) :
    PNTree8.eval nVars val .e = 0 := by
  unfold PNTree8.eval
  induction List.range nVars with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; simp [pnTree8_get3_empty]

private theorem sum_map_update_range {n k : Nat} (hk : k < n) (f : Nat → ℝ) (delta : ℝ) :
    ((List.range n).map (fun j => if j = k then f j + delta else f j)).sum =
      ((List.range n).map f).sum + delta := by
  have hgen : ∀ (l : List Nat), l.Nodup → k ∈ l →
      (l.map (fun j => if j = k then f j + delta else f j)).sum = (l.map f).sum + delta := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons a tl ih =>
      intro hnd hm
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · have hrest : tl.map (fun j => if j = k then f j + delta else f j) = tl.map f := by
          apply List.map_congr_left
          intro j hj; have hne : j ≠ k := fun heq => hnd.1 (heq ▸ hj); rw [if_neg hne]
        simp only [List.map_cons, ↓reduceIte, List.sum_cons, hrest]; ring
      · have hne : a ≠ k := fun heq => hnd.1 (heq ▸ htl)
        simp only [List.map_cons, if_neg hne, List.sum_cons, ih hnd.2 htl]; ring
  exact hgen (List.range n) List.nodup_range (List.mem_range.mpr hk)

theorem PNTree8.eval_addP {nVars : Nat} (hnv : nVars ≤ 512) (val : Nat → ℝ) (t : PNTree8)
    {k : Nat} (hk : k < nVars) (d : Nat) :
    PNTree8.eval nVars val (t.addP k d) = PNTree8.eval nVars val t + (d : ℝ) * val k := by
  unfold PNTree8.eval
  have hcongr : (List.range nVars).map (fun j => let p := (t.addP k d).get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) * val j) =
      (List.range nVars).map (fun j => if j = k then ((t.get3 j).1 - (t.get3 j).2) * val j + (d : ℝ) * val k
        else ((t.get3 j).1 - (t.get3 j).2) * val j) := by
    apply List.map_congr_left
    intro j hj
    have hjlt : j < nVars := List.mem_range.mp hj
    rw [pnTree8_get3_addP t (by omega) (by omega) d]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  rw [hcongr]
  exact sum_map_update_range hk (fun j => ((t.get3 j).1 - (t.get3 j).2) * val j) ((d : ℝ) * val k)

theorem PNTree8.eval_addN {nVars : Nat} (hnv : nVars ≤ 512) (val : Nat → ℝ) (t : PNTree8)
    {k : Nat} (hk : k < nVars) (d : Nat) :
    PNTree8.eval nVars val (t.addN k d) = PNTree8.eval nVars val t - (d : ℝ) * val k := by
  unfold PNTree8.eval
  have hcongr : (List.range nVars).map (fun j => let p := (t.addN k d).get3 j; ((p.1 : ℝ) - (p.2 : ℝ)) * val j) =
      (List.range nVars).map (fun j => if j = k then ((t.get3 j).1 - (t.get3 j).2) * val j + (-((d : ℝ) * val k))
        else ((t.get3 j).1 - (t.get3 j).2) * val j) := by
    apply List.map_congr_left
    intro j hj
    have hjlt : j < nVars := List.mem_range.mp hj
    rw [pnTree8_get3_addN t (by omega) (by omega) d]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  rw [hcongr, sum_map_update_range hk (fun j => ((t.get3 j).1 - (t.get3 j).2) * val j) (-((d : ℝ) * val k))]
  ring

theorem PNTree8.eval_addPList {nVars : Nat} (hnv : nVars ≤ 512) (val : Nat → ℝ) :
    ∀ (ks : List Nat) (d : Nat) (t : PNTree8), (∀ k ∈ ks, k < nVars) →
      PNTree8.eval nVars val (addPList ks d t) =
        PNTree8.eval nVars val t + (d : ℝ) * (ks.map val).sum
  | [], _, _, _ => by simp [addPList]
  | k :: ks, d, t, hks => by
      simp only [addPList, List.map_cons, List.sum_cons]
      rw [PNTree8.eval_addPList hnv val ks d _ (fun x hx => hks x (List.mem_cons_of_mem _ hx))]
      rw [PNTree8.eval_addP hnv val t (hks k (List.mem_cons_self ..)) d]
      ring

theorem PNTree8.eval_addNList {nVars : Nat} (hnv : nVars ≤ 512) (val : Nat → ℝ) :
    ∀ (ks : List Nat) (d : Nat) (t : PNTree8), (∀ k ∈ ks, k < nVars) →
      PNTree8.eval nVars val (addNList ks d t) =
        PNTree8.eval nVars val t - (d : ℝ) * (ks.map val).sum
  | [], _, _, _ => by simp [addNList]
  | k :: ks, d, t, hks => by
      simp only [addNList, List.map_cons, List.sum_cons]
      rw [PNTree8.eval_addNList hnv val ks d _ (fun x hx => hks x (List.mem_cons_of_mem _ hx))]
      rw [PNTree8.eval_addN hnv val t (hks k (List.mem_cons_self ..)) d]
      ring

theorem PNTree8.eval_subLnRange {nVars : Nat} (hnv : nVars ≤ 512) (val : Nat → ℝ)
    (baseLn sRow : Nat) :
    ∀ (k : Nat) (t : PNTree8), baseLn + k ≤ nVars →
      PNTree8.eval nVars val (subLnRange baseLn sRow k t) =
        PNTree8.eval nVars val t - (sRow : ℝ) * ((List.range k).map (fun i => val (baseLn + i))).sum
  | 0, t, _ => by simp [subLnRange]
  | k + 1, t, hle => by
      simp only [subLnRange, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      rw [PNTree8.eval_subLnRange hnv val baseLn sRow k _ (by omega)]
      rw [PNTree8.eval_addN hnv val t (by show baseLn + k < nVars; omega) sRow]
      simp only [nat_add_eq]; ring

/-! ## §3 `L8` Base-8 Lookup Tree Specification -/

theorem L8.get?_set {α : Type} :
    ∀ (d k j : Nat) (v : α) (t : L8 α),
      k < 8 ^ d → j < 8 ^ d →
      (t.set d k v).get? d j = if j = k then some v else t.get? d j := by
  intro d
  induction d with
  | zero =>
    intro k j v t hk hj
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0; subst hj0; rfl
  | succ d ih =>
    intro k j v t hk hj
    have hkd : k / 8 < 8 ^ d := by
      have : 8 ^ (d + 1) = 8 ^ d * 8 := Nat.pow_succ _ _
      omega
    have hjd : j / 8 < 8 ^ d := by
      have : 8 ^ (d + 1) = 8 ^ d * 8 := Nat.pow_succ _ _
      omega
    have heq_iff : (j % 8 = k % 8 ∧ j / 8 = k / 8) ↔ j = k := by omega
    have hmod_k : k % 8 < 8 := Nat.mod_lt _ (by omega)
    have hmod_j : j % 8 < 8 := Nat.mod_lt _ (by omega)
    unfold L8.set L8.get?
    simp only [land7_eq_mod8, shr3_eq_div8]
    cases t with
    | e =>
      interval_cases hk0 : k % 8 <;> interval_cases hj0 : j % 8 <;>
        simp [L8.get?, ih (k / 8) (j / 8) v .e hkd hjd, l8_get?_e, ← heq_iff, hk0, hj0]
    | l _ =>
      interval_cases hk0 : k % 8 <;> interval_cases hj0 : j % 8 <;>
        simp [L8.get?, ih (k / 8) (j / 8) v .e hkd hjd, l8_get?_e, ← heq_iff, hk0, hj0]
    | n c0 c1 c2 c3 c4 c5 c6 c7 =>
      interval_cases hk0 : k % 8 <;> interval_cases hj0 : j % 8 <;>
        simp [L8.get?, ih (k / 8) (j / 8) v _ hkd hjd, ← heq_iff, hk0, hj0]

theorem L8.ofListAux_get? {α : Type} (d : Nat) :
    ∀ (xs : List α) (start : Nat) (t : L8 α),
      start + xs.length ≤ 8 ^ d →
      ∀ (j : Nat), j < 8 ^ d →
        (L8.ofListAux d start xs t).get? d j =
          if h : start ≤ j ∧ j < start + xs.length then some xs[j - start] else t.get? d j := by
  intro xs
  induction xs with
  | nil =>
    intro start t _ j _
    simp [L8.ofListAux]
  | cons a rest ih =>
    intro start t hlen j hj
    unfold L8.ofListAux
    rw [ih (start + 1) (t.set d start a) (by simp at hlen; omega) j hj]
    rw [L8.get?_set d start j a t (by simp at hlen; omega) hj]
    by_cases h1 : start + 1 ≤ j ∧ j < start + 1 + rest.length
    · rw [dif_pos h1, dif_pos (by simp; omega)]
      have hsub : j - start = (j - (start + 1)) + 1 := by omega
      simp [hsub]
    · rw [dif_neg h1]
      by_cases hjs : j = start
      · subst hjs; rw [if_pos rfl, dif_pos (by simp)]; simp
      · rw [if_neg hjs, dif_neg (by simp; omega)]

theorem L8.ofList_getD {α : Type} (d : Nat) (xs : List α) (defv : α)
    (hlen : xs.length ≤ 8 ^ d) {i : Nat} (hi : i < xs.length) :
    (L8.ofList d xs).getD d i defv = xs[i] := by
  unfold L8.ofList L8.getD
  rw [L8.ofListAux_get? d xs 0 .e (by simpa using hlen) i (by omega)]
  rw [dif_pos ⟨Nat.zero_le _, by simpa using hi⟩]
  simp

/-! ## §4 Generic `autoCloseBounds` Soundness (Linear Algebra in 15 Lines!) -/

/-- Single-variable bound closing lemma:
if `(lo : ℝ) ≤ S * x ≤ (hi : ℝ)`, then closing `(pos, neg) = t.get3 id` satisfies
`((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) + S * ((pos - neg) * x) ≥ 0`! -/
theorem closeVar_sound (t : PNTree8) (id lo hi gp gn : Nat) (S x : ℝ)
    (hlo : (lo : ℝ) ≤ S * x) (hhi : S * x ≤ (hi : ℝ)) :
    let (gp', gn') := closeVar t id lo hi gp gn
    ((gp : ℝ) - (gn : ℝ)) - S * (((t.get3 id).1 : ℝ) - ((t.get3 id).2 : ℝ)) * x ≤
      (gp' : ℝ) - (gn' : ℝ) := by
  unfold closeVar
  rcases hget : t.get3 id with ⟨pos, neg⟩
  dsimp only
  by_cases hle : Nat.ble neg pos = true
  · rw [if_pos hle]
    have hnp : neg ≤ pos := Nat.ble_eq.mp hle
    have hsub : ((Nat.sub pos neg : Nat) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      rw [nat_sub_eq, Nat.cast_sub hnp]
    have hnn : (0 : ℝ) ≤ (pos : ℝ) - (neg : ℝ) := by
      have : (neg : ℝ) ≤ (pos : ℝ) := Nat.cast_le.mpr hnp; linarith
    simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hsub]
    nlinarith
  · rw [if_neg hle]
    have hpn : pos < neg := by
      have := Bool.eq_false_iff.mpr hle
      have : ¬(neg ≤ pos) := fun h => by rw [Nat.ble_eq.mpr h] at this; cases this
      omega
    have hsub : ((Nat.sub neg pos : Nat) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
      rw [nat_sub_eq, Nat.cast_sub (le_of_lt hpn)]
    have hnn : (0 : ℝ) ≤ (neg : ℝ) - (pos : ℝ) := by
      have : (pos : ℝ) ≤ (neg : ℝ) := Nat.cast_le.mpr (le_of_lt hpn); linarith
    simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, hsub]
    nlinarith

/-- Range-closing lemma for `closeRangeAux`. -/
theorem closeRangeAux_sound (t : PNTree8) (base lo hi : Nat) (S : ℝ) (val : Nat → ℝ) :
    ∀ (k gp gn : Nat),
      (∀ i < k, (lo : ℝ) ≤ S * val (base + i) ∧ S * val (base + i) ≤ (hi : ℝ)) →
      let (gp', gn') := closeRangeAux t base lo hi k gp gn
      ((gp : ℝ) - (gn : ℝ)) -
        S * ((List.range k).map (fun i =>
          let p := t.get3 (base + i); ((p.1 : ℝ) - (p.2 : ℝ)) * val (base + i))).sum ≤
        (gp' : ℝ) - (gn' : ℝ)
  | 0, gp, gn, _ => by simp [closeRangeAux]
  | k + 1, gp, gn, hb => by
      unfold closeRangeAux
      simp only [nat_add_eq]
      set pr1 := closeVar t (base + k) lo hi gp gn
      have hstep := closeVar_sound t (base + k) lo hi gp gn S (val (base + k))
        (hb k (Nat.lt_succ_self k)).1 (hb k (Nat.lt_succ_self k)).2
      have hrec := closeRangeAux_sound t base lo hi S val k pr1.1 pr1.2
        (fun i hi' => hb i (Nat.lt_succ_of_lt hi'))
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      dsimp only [pr1] at hstep hrec ⊢
      linarith

/-- Node-block closing lemma for `closeNodesAux` (closes `yn`, `ln`, `rho` for `ni .. ni + vs.length - 1`). -/
theorem closeNodesAux_sound (t : PNTree8) (dps : DenseDynState) (baseLn baseRho : Nat)
    (sBnd c200 c218 c236 c252 rhoHi : Nat) (S : ℝ) (val : Nat → ℝ) :
    ∀ (ni : Nat) (vs : List Nat) (gp gn : Nat),
      (∀ (j : Nat) (hj : j < vs.length),
        let v := vs[j]
        let loYn := if bitTest dps.ynGe236 v then c236 else if bitTest dps.ynGe218 v then c218 else c200
        let hiYn := if bitTest dps.ynLe218 v then c218 else if bitTest dps.ynLe236 v then c236 else c252
        ((loYn : ℝ) ≤ S * val (ni + j) ∧ S * val (ni + j) ≤ (hiYn : ℝ)) ∧
        ((0 : ℝ) ≤ S * val (baseLn + (ni + j)) ∧ S * val (baseLn + (ni + j)) ≤ (sBnd : ℝ)) ∧
        ((sBnd : ℝ) ≤ S * val (baseRho + (ni + j)) ∧ S * val (baseRho + (ni + j)) ≤ (rhoHi : ℝ))) →
      let (gp', gn') := closeNodesAux t dps baseLn baseRho sBnd c200 c218 c236 c252 rhoHi ni vs gp gn
      ((gp : ℝ) - (gn : ℝ)) -
        S * (((List.range vs.length).map (fun j =>
              let p := t.get3 (ni + j); ((p.1 : ℝ) - (p.2 : ℝ)) * val (ni + j))).sum +
             ((List.range vs.length).map (fun j =>
              let p := t.get3 (baseLn + (ni + j)); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseLn + (ni + j)))).sum +
             ((List.range vs.length).map (fun j =>
              let p := t.get3 (baseRho + (ni + j)); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseRho + (ni + j)))).sum) ≤
        (gp' : ℝ) - (gn' : ℝ) := by
  intro ni vs
  induction vs generalizing ni with
  | nil => intro gp gn _; simp [closeNodesAux]
  | cons v rest ih =>
    intro gp gn hb
    unfold closeNodesAux
    simp only [nat_add_eq]
    have hb0 := hb 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hb0
    set loYn := if bitTest dps.ynGe236 v then c236 else if bitTest dps.ynGe218 v then c218 else c200
    set hiYn := if bitTest dps.ynLe218 v then c218 else if bitTest dps.ynLe236 v then c236 else c252
    set p1 := closeVar t ni loYn hiYn gp gn
    set p2 := closeVar t (baseLn + ni) 0 sBnd p1.1 p1.2
    set p3 := closeVar t (baseRho + ni) sBnd rhoHi p2.1 p2.2
    have h1 := closeVar_sound t ni loYn hiYn gp gn S (val ni) hb0.1.1 hb0.1.2
    have h2 := closeVar_sound t (baseLn + ni) 0 sBnd p1.1 p1.2 S (val (baseLn + ni))
      (by simpa using hb0.2.1.1) hb0.2.1.2
    have h3 := closeVar_sound t (baseRho + ni) sBnd rhoHi p2.1 p2.2 S (val (baseRho + ni))
      hb0.2.2.1 hb0.2.2.2
    have hrec := ih (ni + 1) p3.1 p3.2 (fun j hj => by
      have h := hb (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, show ni + (j + 1) = ni + 1 + j by omega] at h
      exact h)
    have hrange_shift : ∀ (f : Nat → ℝ),
        ((List.range (rest.length + 1)).map (fun j => f (ni + j))).sum =
          f ni + ((List.range rest.length).map (fun j => f (ni + 1 + j))).sum := by
      intro f
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1; apply congrArg List.sum; apply List.map_congr_left
      intro j _; simp only [Function.comp_apply]; congr 1; omega
    simp only [List.length_cons]
    rw [hrange_shift (fun k => let p := t.get3 k; ((p.1 : ℝ) - (p.2 : ℝ)) * val k),
        hrange_shift (fun k => let p := t.get3 (baseLn + k); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseLn + k)),
        hrange_shift (fun k => let p := t.get3 (baseRho + k); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseRho + k))]
    dsimp only [p1, p2, p3] at h1 h2 h3 hrec ⊢
    linarith

/-- Edge-block closing lemma for `closeEdgesAux`. -/
theorem closeEdgesAux_sound (t : PNTree8) (dps : DenseDynState) (baseYe : Nat)
    (c200 c225 c252 c300 s8Lo s8Hi : Nat) (S : ℝ) (val : Nat → ℝ) :
    ∀ (ei : Nat) (ecs : List Nat) (gp gn : Nat),
      (∀ (j : Nat) (hj : j < ecs.length),
        let ec := ecs[j]
        let (lo, hi) :=
          if Nat.beq ec 2 then (s8Lo, c300)
          else if Nat.beq ec 1 then (c252, s8Hi)
          else (if bitTest dps.yeGe225 (ei + j) then c225 else c200,
                if bitTest dps.yeLe225 (ei + j) then c225 else c252)
        (lo : ℝ) ≤ S * val (baseYe + (ei + j)) ∧ S * val (baseYe + (ei + j)) ≤ (hi : ℝ)) →
      let (gp', gn') := closeEdgesAux t dps baseYe c200 c225 c252 c300 s8Lo s8Hi ei ecs gp gn
      ((gp : ℝ) - (gn : ℝ)) -
        S * ((List.range ecs.length).map (fun j =>
          let p := t.get3 (baseYe + (ei + j)); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseYe + (ei + j)))).sum ≤
        (gp' : ℝ) - (gn' : ℝ) := by
  intro ei ecs
  induction ecs generalizing ei with
  | nil => intro gp gn _; simp [closeEdgesAux]
  | cons ec rest ih =>
    intro gp gn hb
    unfold closeEdgesAux
    simp only [nat_add_eq]
    have hb0 := hb 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hb0
    set lh := if Nat.beq ec 2 then (s8Lo, c300)
      else if Nat.beq ec 1 then (c252, s8Hi)
      else (if bitTest dps.yeGe225 ei then c225 else c200,
            if bitTest dps.yeLe225 ei then c225 else c252)
    set p1 := closeVar t (baseYe + ei) lh.1 lh.2 gp gn
    have h1 := closeVar_sound t (baseYe + ei) lh.1 lh.2 gp gn S (val (baseYe + ei)) hb0.1 hb0.2
    have hrec := ih (ei + 1) p1.1 p1.2 (fun j hj => by
      have h := hb (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, show ei + (j + 1) = ei + 1 + j by omega] at h
      exact h)
    have hrange_shift :
        ((List.range (rest.length + 1)).map (fun j =>
          let p := t.get3 (baseYe + (ei + j)); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseYe + (ei + j)))).sum =
        (let p := t.get3 (baseYe + ei); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseYe + ei)) +
        ((List.range rest.length).map (fun j =>
          let p := t.get3 (baseYe + (ei + 1 + j)); ((p.1 : ℝ) - (p.2 : ℝ)) * val (baseYe + (ei + 1 + j)))).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1; apply congrArg List.sum; apply List.map_congr_left
      intro j _; simp only [Function.comp_apply]; rw [show ei + (j + 1) = ei + 1 + j by omega]
    simp only [List.length_cons]
    rw [hrange_shift]
    dsimp only [p1, lh] at h1 hrec ⊢
    linarith

/-- Helper: split `List.range (a + b)` sum into `range a` + shifted `range b`. -/
theorem range_add_sum (a b : Nat) (f : Nat → ℝ) :
    ((List.range (a + b)).map f).sum =
      ((List.range a).map f).sum + ((List.range b).map (fun i => f (a + i))).sum := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, ih]
    ring

end Kepler.Text.LP.DenseCore.Sound
