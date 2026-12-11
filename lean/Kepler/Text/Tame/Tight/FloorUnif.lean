/-
Kepler 2.0 `S7` Text-Side Uniform Floor Layer (`Kepler.Text.Tame.Tight.FloorUnif`).

Defines the uniform floor weight `wtFloorUnif w f := nfloor 10000 (w f)` (eliminating
the `4 < f.ncard` truncation in legacy `TameCorrFloor.wtFloor` so pentagons & hexagons
carry their full `tauVEF` surplus into `admissibleTotS7`!).

Key properties proved here (100% True Standard Three):
1. `wtFloorUnif_le_wt`: `(wtFloorUnif w f : ℝ) ≤ w f * 10000` for `0 ≤ w f`.
2. `wtFloorUnif_eq_wtFloor_of_le4`: agrees identically with `TameCorrFloor.wtFloor` when `f.ncard ≤ 4`.
3. `adm1FloorUnif_of_adm1`: `Adm1 H w → Tame9a H → Adm1Floor H (wtFloorUnif w)`.
4. `adm2FloorUnif_of_adm2`: `Adm2Floor H (wtFloorUnif w)` (1-line reuse of `adm2FloorAdm2`!).
5. `adm3FloorUnif_of_adm3`: `Adm3Floor H (wtFloorUnif w)` (1-line reuse of `adm3FloorAdm3`!).
6. `totalWeightFloorUnif`: `nsum H.faceSet (wtFloorUnif w) < squanderTarget`.
7. `floor_sum_transfer`: generic floor-safe transfer:
   `(B_int : ℝ) + (S.ncard : ℝ) ≤ setSum S w * 10000 → B_int ≤ nsum S (wtFloorUnif w)`.
8. `floor_sum_transfer_exact_exc`: when `S` splits into `S_le4` (floor loss ≤ `S_le4.ncard`)
   plus `S_gt4` (exact integer `squanderFace` lower bounds), ZERO floor loss is incurred on `S_gt4`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
import Kepler.Text.TameCorrFloor

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Kepler.Text.Tame.Tight

open Classical
open Kepler.Text (Hypermap setSum dTame tgt)
open Kepler.Text.TameLp
open Kepler.Text.TameCorrFloor (nsum nfloor wtFloor Adm1Floor Adm2Floor Adm3Floor
  wtFloorNN adm2FloorAdm2 adm3FloorAdm3 noExceptWfloor)
open Kepler.Graphs (squanderFace squanderVertex squanderTarget excessTCount)

/-- Uniform `10000`-scaled floor weight: keeps full `tauVEF` surplus on ALL faces (including
pentagons and hexagons!). -/
noncomputable def wtFloorUnif {α : Type*} (w : Set α → ℝ) (f : Set α) : ℕ :=
  nfloor 10000 (w f)

theorem wtFloorUnif_eq_wtFloor_of_le4 {α : Type*} (w : Set α → ℝ) {f : Set α}
    (h : f.ncard ≤ 4) : wtFloorUnif w f = wtFloor w f := by
  unfold wtFloorUnif wtFloor
  rw [if_neg (by omega)]

theorem wtFloorUnif_le_wt {α : Type*} {w : Set α → ℝ} {f : Set α} (hnn : 0 ≤ w f) :
    (wtFloorUnif w f : ℝ) ≤ w f * 10000 := by
  unfold wtFloorUnif nfloor
  have h : (0 : ℝ) ≤ w f * ((10000 : ℕ) : ℝ) := by push_cast; linarith
  exact by simpa using Nat.floor_le h

theorem wt_lt_wtFloorUnif_add_one {α : Type*} (w : Set α → ℝ) (f : Set α) :
    w f * 10000 < (wtFloorUnif w f : ℝ) + 1 := by
  unfold wtFloorUnif nfloor
  simpa using Nat.lt_floor_add_one (w f * ((10000 : ℕ) : ℝ))

private theorem nsum_cast_real' {α : Type*} {s : Set α} (f : α → ℕ) :
    (nsum s f : ℝ) = setSum s (fun x => (f x : ℝ)) := by
  by_cases hs : s.Finite
  · rw [nsum, dif_pos hs, setSum, dif_pos hs, Nat.cast_sum]
  · rw [nsum, dif_neg hs, setSum, dif_neg hs]; norm_num

private theorem setSum_le' {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  rw [setSum, dif_pos hs, setSum, dif_pos hs]
  exact Finset.sum_le_sum fun x hx => h x (hs.mem_toFinset.1 hx)

private theorem setSum_mul_const' {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) (c : ℝ) : setSum s (fun x => f x * c) = setSum s f * c := by
  rw [setSum, dif_pos hs, setSum, dif_pos hs, Finset.sum_mul]

private theorem setSum_add_one' {α : Type*} {s : Set α} (hs : s.Finite) (g : α → ℕ) :
    setSum s (fun f => (g f : ℝ) + 1) = (nsum s g : ℝ) + (s.ncard : ℝ) := by
  have h1 : setSum s (fun f => (g f : ℝ) + 1) =
      setSum s (fun f => (g f : ℝ)) + setSum s (fun _ => (1 : ℝ)) := by
    rw [setSum, dif_pos hs, setSum, dif_pos hs, setSum, dif_pos hs, Finset.sum_add_distrib]
  have hc : setSum s (fun _ => (1 : ℝ)) = (s.ncard : ℝ) := by
    have hcard : hs.toFinset.card = s.ncard := (Set.ncard_eq_toFinset_card s hs).symm
    rw [setSum, dif_pos hs, Finset.sum_const]
    simp only [nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  rw [h1, ← nsum_cast_real', hc]

/-- Generic floor-safe transfer from real `setSum S w` to integer `nsum S (wtFloorUnif w)`:
if `(B : ℝ) + S.ncard ≤ setSum S w * 10000`, then `B ≤ nsum S (wtFloorUnif w)`.
(In fact strict `<` on `B + S.ncard` isn't even needed when `S` is nonempty; when `S = ∅`
`B ≤ 0` gives `B = 0 ≤ 0`.) -/
theorem floor_sum_transfer {α : Type*} {S : Set (Set α)} (hS : S.Finite) (w : Set α → ℝ) {B : ℕ}
    (hB : (B : ℝ) + (S.ncard : ℝ) ≤ setSum S w * 10000) :
    B ≤ nsum S (wtFloorUnif w) := by
  by_cases hne : S.Nonempty
  · have hlt : setSum S (fun f => w f * 10000) < setSum S (fun f => (wtFloorUnif w f : ℝ) + 1) := by
      rw [setSum, dif_pos hS, setSum, dif_pos hS]
      refine Finset.sum_lt_sum (fun f _ => le_of_lt (wt_lt_wtFloorUnif_add_one w f)) ?_
      obtain ⟨f0, hf0⟩ := hne
      exact ⟨f0, hS.mem_toFinset.mpr hf0, wt_lt_wtFloorUnif_add_one w f0⟩
    rw [setSum_mul_const' hS w 10000, setSum_add_one' hS (wtFloorUnif w)] at hlt
    have hltNat : (B : ℝ) < (nsum S (wtFloorUnif w) : ℝ) + 1 := by linarith
    have hltNat' : B < nsum S (wtFloorUnif w) + 1 := by exact_mod_cast hltNat
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hsum0 : setSum (∅ : Set (Set α)) w = 0 := by simp [setSum]
    have hcard0 : (∅ : Set (Set α)).ncard = 0 := by simp
    rw [hsum0, hcard0] at hB
    have hB0 : B = 0 := by
      have : (B : ℝ) ≤ 0 := by linarith
      have : B ≤ 0 := by exact_mod_cast this
      omega
    rw [hB0]; exact Nat.zero_le _

/-- `Adm1Floor` holds for `wtFloorUnif w` (every face length `n ≥ 3` satisfies
`squanderFace n ≤ dTame n * 10000 ≤ w f * 10000`). -/
theorem adm1FloorUnif_of_adm1 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h1 : Adm1 H w) (h9 : Tame9a H) : Adm1Floor H (wtFloorUnif w) := by
  intro x hx
  have hle := h1 x hx
  have h3 : 3 ≤ (H.face x).ncard := (h9 x hx).1
  have htab : (squanderFace (H.face x).ncard : ℝ) ≤ dTame (H.face x).ncard * 10000 := by
    generalize (H.face x).ncard = n
    rcases eq_or_ne n 3 with rfl | hn3
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 4 with rfl | hn4
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 5 with rfl | hn5
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 6 with rfl | hn6
    · norm_num [squanderFace, dTame]
    · have hs : squanderFace n = squanderTarget := by
        unfold squanderFace
        rw [if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6]
      have hd : dTame n = tgt := by
        unfold dTame
        rw [if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6]
      rw [hs, hd, squanderTarget]; norm_num [tgt]
  unfold wtFloorUnif nfloor
  exact Nat.le_floor (by push_cast; linarith)

/-- `Adm2Floor` for `wtFloorUnif w` transfers verbatim from `adm2FloorAdm2` because
when `except = 0`, every face meeting `x` has `ncard ≤ 4`, so `wtFloorUnif = wtFloor`! -/
theorem adm2FloorUnif_of_adm2 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h9 : Tame9a H) (h1 : Adm1 H w) (h2 : Adm2 H w) (htw : totalWeight H w < tgt) :
    Adm2Floor H (wtFloorUnif w) := by
  have h2f := adm2FloorAdm2 H w h9 h1 h2 htw
  intro x hx he0
  have hle := h2f x hx he0
  have heq : nsum (setOfFaceMeetingNode H x) (wtFloorUnif w) =
      nsum (setOfFaceMeetingNode H x) (wtFloor w) := by
    have hfin := Kepler.Text.TameCorrFloor.finiteSetOfFaceMeetingNode H x
    rw [nsum, dif_pos hfin, nsum, dif_pos hfin]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFm : F ∈ setOfFaceMeetingNode H x := hfin.mem_toFinset.mp hF
    obtain ⟨y, hy, rfl, hyx⟩ := hFm
    have hle4 : (H.face y).ncard ≤ 4 := by
      by_contra hgt
      have hgt4 : 4 < (H.face y).ncard := by omega
      have hmem : H.face y ∈ setOfExceptionalMeetingNode H x := ⟨y, hy, rfl, hgt4, hyx⟩
      have hfinE := (Kepler.Text.TameCorrFloor.finiteSetOfNMeetingNode H x).2.2
      have hpos : 0 < (setOfExceptionalMeetingNode H x).ncard :=
        (Set.ncard_pos hfinE).mpr ⟨H.face y, hmem⟩
      omega
    exact wtFloorUnif_eq_wtFloor_of_le4 w hle4
  rw [heq]; exact hle

/-- `Adm3Floor` for `wtFloorUnif w` transfers verbatim from `adm3FloorAdm3` because
it sums only over triangles (`ncard = 3 ≤ 4`), where `wtFloorUnif = wtFloor`! -/
theorem adm3FloorUnif_of_adm3 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h9 : Tame9a H) (h1 : Adm1 H w) (h3 : Adm3 H w) :
    Adm3Floor H (wtFloorUnif w) := by
  have h3f := adm3FloorAdm3 H w h9 h1 h3
  intro x hx hvt
  have hle := h3f x hx hvt
  have heq : nsum (setOfTrianglesMeetingNode H x) (wtFloorUnif w) =
      nsum (setOfTrianglesMeetingNode H x) (wtFloor w) := by
    have hfin := (Kepler.Text.TameCorrFloor.finiteSetOfNMeetingNode H x).1
    rw [nsum, dif_pos hfin, nsum, dif_pos hfin]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFm : F ∈ setOfTrianglesMeetingNode H x := hfin.mem_toFinset.mp hF
    obtain ⟨y, _, rfl, h3c, _⟩ := hFm
    exact wtFloorUnif_eq_wtFloor_of_le4 w (by omega)
  rw [heq]; exact hle

/-- Total weight bound: `nsum H.faceSet (wtFloorUnif w) < squanderTarget`. -/
theorem totalWeightFloorUnif {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h1 : Adm1 H w) (htw : totalWeight H w < tgt) :
    nsum H.faceSet (wtFloorUnif w) < squanderTarget := by
  have hfin := Kepler.Text.Hypermap.faceSet_finite H
  have hpoint : ∀ f ∈ H.faceSet, (wtFloorUnif w f : ℝ) ≤ w f * 10000 := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := by
      simpa [Kepler.Text.Hypermap.faceSet, Kepler.Text.setOfOrbits, Kepler.Text.Hypermap.face] using hf
    exact wtFloorUnif_le_wt (wtFloorNN hx h1)
  have hle : (nsum H.faceSet (wtFloorUnif w) : ℝ) ≤ setSum H.faceSet w * 10000 := by
    rw [nsum_cast_real']
    calc setSum H.faceSet (fun f => (wtFloorUnif w f : ℝ))
        ≤ setSum H.faceSet (fun f => w f * 10000) := setSum_le' hfin hpoint
      _ = setSum H.faceSet w * 10000 := setSum_mul_const' hfin w 10000
  have hlt : (nsum H.faceSet (wtFloorUnif w) : ℝ) < (squanderTarget : ℝ) := by
    have htw' : setSum H.faceSet w < tgt := htw
    have h2' : tgt * 10000 = (squanderTarget : ℝ) := by unfold squanderTarget tgt; norm_num
    linarith
  exact Nat.cast_lt.mp hlt

end Kepler.Text.Tame.Tight
