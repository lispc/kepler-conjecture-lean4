/-
Kepler.Nli.RestCompact.SharedW0 — Exported W0 Shared Lemmas & Reusable
Downward-Fermat Cascade Combinators (shared by `CloseW0` AND future `W1-W3` lanes!).

Exports:
1. `sh_D1_M0_MSSSSS`: `∂gamma4/∂y1 > 0` on `[2*h0, 2*hplus] × [2, 2*hminus]^5`
   and monotone reduction `gamma4(2*h0, y2..y6) ≤ gamma4(y1, y2..y6)`.
2. `sh_DFERM_MSSMSS`: universal `6D → 2D` wing collapse on `M × S^2 × M × S^2`
   for `gamma4 / 2 + c(y1, y4) > 0 ∨ rad2 > 2` (arbitrary `c : ℝ → ℝ → ℝ`),
   using all 3 bands (`m1m1`, `m1m0`, `m0m0`) + `S4` involution `(3,1,5,0,4,2)` for `m0m1`!
3. `sh_GAMMA3F_0090`: `gamma3f y1 y2 y6 √2 lmfun > 0.009 ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2`
   on `[2*hminus, 2*hplus] × [2, 2*hminus]^2`.
4. Reusable combinators `pin_axis_down_left`, `fermat_v4_rad2_face_eval`,
   `v4_fermat_cascade_4` for `CloseW0` and `W1-W3`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
import Kepler.Nli.Engines.RestCompact.Flat56Bridge
import Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS
import Kepler.Nli.RestCompact.Shards.SH_DFERM_MSSMSS
import Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090

namespace Kepler.Nli.RestCompact.SharedW0

open Kepler.Text
open Kepler.Text.TaylorSecond.Wt0Jet (QR QR.toQ)
open Kepler.OxIslandBridge
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

/-! ## 0. Rational Constant Helpers -/

theorem fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

@[simp] theorem wt0QR_toQ_toR (n : Int) (d : Nat) :
    (({ n := n, d := d } : QR).toQ : ℝ) = (n : ℝ) / ((d + 1 : Nat) : ℝ) := by
  unfold QR.toQ; push_cast; rfl

@[simp] theorem tQR_toQ_eq_qrToQ (q : OxI.QR) :
    (tQR q).toQ = qrToQ q := rfl

@[simp] theorem qrToQ_toR (n : Int) (d : Nat) :
    (qrToQ ⟨n, d⟩ : ℝ) = (n : ℝ) / ((d + 1 : Nat) : ℝ) := by
  unfold qrToQ tQR QR.toQ; push_cast; rfl

@[simp] theorem tQR_toQ_toR (n : Int) (d : Nat) :
    ((tQR ⟨n, d⟩).toQ : ℝ) = (n : ℝ) / ((d + 1 : Nat) : ℝ) := by
  unfold tQR QR.toQ; push_cast; rfl

theorem permAct_cOxIdx1_vec6 (a b c d e f : ℝ) :
    permAct cOxIdx1 (vec6 a b c d e f) = vec6 a c b d f e := by
  funext i; fin_cases i <;> rfl

theorem permAct_cOxIdx2_vec6 (a b c d e f : ℝ) :
    permAct cOxIdx2 (vec6 a b c d e f) = vec6 a e f d b c := by
  funext i; fin_cases i <;> rfl

theorem permAct_cOxIdx3_vec6 (a b c d e f : ℝ) :
    permAct cOxIdx3 (vec6 a b c d e f) = vec6 a f e d c b := by
  funext i; fin_cases i <;> rfl

theorem two_hminus_lo_rat : (4927 / 2000 : ℝ) ≤ 2 * hminus := by
  linarith [nb17_two_hminus_bounds.1]

theorem two_hminus_hi_rat : 2 * hminus ≤ (15397 / 6250 : ℝ) := by
  linarith [nb17_two_hminus_bounds.2]

theorem two_h0_rat : (63 / 25 : ℝ) = 2 * h0 := by
  unfold h0; norm_num

theorem two_hplus_rat : (6627 / 2500 : ℝ) = 2 * hplus := by
  unfold hplus; norm_num

theorem sqrt8_lt_rat : Real.sqrt 8 < (22627417 / 8000000 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22627417 / 8000000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt8_le_rat : Real.sqrt 8 ≤ (22627417 / 8000000 : ℝ) :=
  le_of_lt sqrt8_lt_rat

theorem two_hminus_lt_two_h0 : 2 * hminus < 2 * h0 := by
  linarith [nb17_two_hminus_bounds.2, two_h0_eq]

theorem two_h0_lt_two_hplus : 2 * h0 < 2 * hplus := by
  linarith [two_h0_eq, two_hplus_eq]

theorem restBoxDom_of_rat {b : CBox6}
    (h0 : (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ))
    (hi : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) :
    RestBoxDom b := ⟨h0, hi⟩

theorem tBox_pos_of_ge2 {b : CBox6} (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) :
    ∀ x, (tBox b).mem x → ∀ i : Fin 6, 0 < x i := fun x hx i => by
  have h1 : (qrToQ (b.lo i) : ℝ) ≤ x i := (hx i).1
  have h2 := hlo i
  linarith

theorem tBox_del_of_wide8001 {b : CBox6}
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ))
    (h0h : (qrToQ (b.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 22627417 / 8000000) :
    ∀ x, (tBox b).mem x → 0 < deltaXY x := fun x hx =>
  dX_box_pos_wide8001 (le_trans h0l (hx 0).1) (le_trans (hx 0).2 h0h)
    (fun i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩)

/-! ## 1. Reusable 1D Pinning & `V4` Fermat Cascade Combinators -/

/-- Universal 1D downward-pinning helper on axis `k` (`0` or `3`):
if `0 < restGamma4F cfg + c_const ∨ G` holds at `x k = a_k`, and on `(a_k, b_k]` either
`0 < restDerivTarget k cfg x` or `0 < restGamma4F cfg x + c_const` or `G x`, then
`0 < restGamma4F cfg x + c_const ∨ G x` holds on all of `[a_k, b_k]`! -/
theorem pin_axis_down_left (k : Fin 6) (cfg : RestFormulaCfg)
    {G : (Fin 6 → ℝ) → Prop} {a b : Fin 6 → ℝ} {c_const : ℝ}
    (hpos : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → ∀ i : Fin 6, 0 < y i)
    (hdel : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → 0 < deltaXY y)
    (hlm : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → ∀ i : Fin 6,
      if cfg.lmMask i then y i ≤ 2 * h0 else 2 * h0 ≤ y i)
    (hgt : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → a k < y k → cfg.lmMask k = false → 2 * h0 < y k)
    (hG_down : ∀ y z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ y i) → (∀ i, y i ≤ b i) →
      (∀ i, i ≠ k → z i = y i) → G z → G y)
    (hface : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → y k = a k → 0 < restGamma4F cfg y + c_const ∨ G y)
    (hbulk : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → a k < y k →
      0 < restGamma4F cfg y + c_const ∨ G y ∨ 0 < restDerivTarget k cfg y) :
    ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → 0 < restGamma4F cfg y + c_const ∨ G y := by
  have hF_cont : ContinuousOn (fun y => restGamma4F cfg y + c_const)
      (Set.pi Set.univ fun i => Set.Icc (a i) (b i)) :=
    (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
      (fun y hy => hpos y (fun i => hy i (Set.mem_univ i)))
      (fun y hy => hdel y (fun i => hy i (Set.mem_univ i)))).add continuousOn_const
  refine pos_of_downward_fermat_left (S := {k}) hF_cont ?_ ?_ ?_
  · intro y z hzy hyb hfix hGz
    exact hG_down y z hzy hyb (fun i hi => hfix i (by simpa using hi)) hGz
  · intro j hj y hy hyj
    have hjk : j = k := Finset.mem_singleton.mp hj
    subst hjk; exact hface y hy hyj
  · intro y hy hlt
    have hltk : a k < y k := hlt k (Finset.mem_singleton_self k)
    rcases hbulk y hy hltk with hF | hG | hD
    · exact Or.inl hF
    · exact Or.inr (Or.inl hG)
    · right; right
      refine ⟨k, Finset.mem_singleton_self k, restDerivTarget k cfg y / Real.sqrt (deltaXY y), ?_, ?_⟩
      · exact (restGamma4F_hasDerivWithinAt_axis k cfg y (hpos y hy) (hdel y hy)
          (hlm y hy) (hgt y hy hltk)).add_const c_const
      · exact div_pos hD (Real.sqrt_pos.mpr (hdel y hy))

/-- Orbit-reduced `V4` Fermat face evaluator (for `cgs = [.rad2Gt2]`):
discharges `SymInvariantOn .v4 (tBox root).mem Goal` automatically for ANY subset `S ⊆ {1, 2, 4, 5}`
whose complement in `{1, 2, 4, 5}` is pinned to `hi i ≤ 2`! -/
theorem fermat_v4_rad2_face_eval (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .v4 root tree)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x, (tBox root).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
     (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
     yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := by
    intro p hp i
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
      simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp x _ hpx hGp
    have hp_invol : ∀ i : Fin 6, p (p i) = i := by
      intro i; rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
    have hp_wing : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) →
        (p i = 1 ∨ p i = 2 ∨ p i = 4 ∨ p i = 5) := by
      intro i hi; rcases hp with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;> simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6]
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩ | hrad
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · right; left
        exact ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩
      · right; right; left
        refine ⟨p k, hpres k hkS, ?_⟩
        rwa [restDerivTarget_perm_V4_all k cfg p hp (hlm_p p hp) x] at hD
      · right; right; right
        have hinv := (v4_perm_invariants p hp x).2.1
        rwa [hinv] at hrad
    · push Not at hpres
      obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hpk_wing := hp_wing k (hS_sub k hkS)
      have hhi_pk := hpin (p k) hpk_wing hpk_not
      have hpx_pk := (hpx (p k)).2
      have hval : permAct p x (p k) = x k := by unfold permAct; rw [hp_invol k]
      rw [hval] at hpx_pk
      exact Or.inl ⟨k, hkS, le_trans hpx_pk hhi_pk⟩
  have hmain := restSpec_tree_sound_goal_any specs [.rad2Gt2] [] .v4 root tree Goal hchk
    (fun _ => restBoxDom_of_rat h0l hlo)
    (tBox_pos_of_ge2 hlo)
    (tBox_del_of_wide8001 h0l h0h hlo hhi)
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | gamma3f _ _ _ =>
        rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h
      | cosDih _ _ =>
        rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · simp only [List.mem_singleton] at hcg; subst hcg
        exact Or.inr (Or.inr (Or.inr hcgp))
      · cases hp)
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)),
     hsym_step cOxIdx3 (Or.inr (Or.inr rfl))⟩
    (fun _ _ _ _ hc => by cases hc)
  intro x hx hdom hgt
  have hG := hmain x hx (fun _ => hdom)
  rcases hG with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

/-- Universal 4-wing (`{1, 2, 4, 5}`) `V4` Downward-Fermat cascade combinator!
Works with BOTH `useRad2 = true` (`G = rad2 > 2`) and `useRad2 = false` (`G = False`),
and arbitrary extra term `c_extra : ℝ → ℝ → ℝ` depending ONLY on `(x 0, x 3)`! -/
theorem v4_fermat_cascade_4 (cfg : RestFormulaCfg) (useRad2 : Bool)
    (c_extra : ℝ → ℝ → ℝ) (y1 y4 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (h4l : (2 : ℝ) ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm3 : if cfg.lmMask 3 then y4 ≤ 2 * h0 else 2 * h0 ≤ y4)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hbase :
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) + c_extra y1 y4 ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 2 y4 2 2 > 2))
    (h235 : ∀ y6, 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) + c_extra y1 y4 ∨
      0 < restDerivTarget 5 cfg (vec6 y1 2 2 y4 2 y6) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 2 y4 2 y6 > 2))
    (h23 : ∀ y5 y6, 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 2 y4 y5 y6 > 2))
    (h25 : ∀ y3 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({2, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 y3 y4 2 y6 > 2))
    (h26 : ∀ y3 y5, 2 < y3 → y3 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) + c_extra y1 y4 ∨
      (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 y3 y4 y5 2 > 2))
    (h2 : ∀ y3 y5 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 y3 y4 y5 y6 > 2))
    (hnone : ∀ y2 y3 y5 y6, 2 < y2 → y2 ≤ 2 * hminus → 2 < y3 → y3 ≤ 2 * hminus →
        2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2)) :
    ∀ y2 y3 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) + c_extra y1 y4 ∨
      (useRad2 = true ∧ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2) := by
  let P : (Fin 6 → ℝ) → Prop := fun x =>
    0 < restGamma4F cfg x + c_extra y1 y4 ∨
    (useRad2 = true ∧ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
  have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x, P (permAct p x) → P x := by
    intro p hp x hPx
    rcases hPx with hF | ⟨hr, hrad⟩
    · exact Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF)
    · exact Or.inr ⟨hr, by rwa [(v4_perm_invariants p hp x).2.1] at hrad⟩
  have hrun : ∀ (S : Finset (Fin 6)) (b : Fin 6 → ℝ),
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
      b 0 = y1 → b 3 = y4 →
      (∀ i ∈ ({1, 2, 4, 5} : Finset (Fin 6)), b i = (if i ∈ S then 2 * hminus else 2)) →
      (∀ k ∈ S, ∀ x, (∀ i, (if i = 0 then y1 else if i = 3 then y4 else 2) ≤ x i ∧ x i ≤ b i) → x k = 2 → P x) →
      (∀ x, (∀ i, (if i = 0 then y1 else if i = 3 then y4 else 2) ≤ x i ∧ x i ≤ b i) →
        (∀ k ∈ S, 2 < x k) →
        0 < restGamma4F cfg x + c_extra y1 y4 ∨
        (useRad2 = true ∧ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) ∨
        (∃ k ∈ S, 0 < restDerivTarget k cfg x)) →
      ∀ x, (∀ i, (if i = 0 then y1 else if i = 3 then y4 else 2) ≤ x i ∧ x i ≤ b i) → P x := by
    intro S b hS_sub hb0 hb3 hb_wing hfaces hbulk
    let a : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then y4 else 2
    have hdom_all : ∀ z, (∀ i, a i ≤ z i ∧ z i ≤ b i) → RestCornerDom z := by
      intro z hz
      have hz0 : z 0 = y1 := le_antisymm (by have := (hz 0).2; rwa [hb0] at this) (by simpa [a] using (hz 0).1)
      have hz3 : z 3 = y4 := le_antisymm (by have := (hz 3).2; rwa [hb3] at this) (by simpa [a] using (hz 3).1)
      refine restCornerDom_of_bounds (by linarith) (by linarith) (fun i => ?_)
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by linarith [hz0], by linarith [hz0, two_hplus_le_sqrt8, two_hplus_eq]⟩
      · have hbi : b 1 ≤ 2 * hminus := by rw [hb_wing 1 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        exact ⟨by simpa [a] using (hz 1).1, le_trans (le_trans (hz 1).2 hbi) two_hminus_le_sqrt8⟩
      · have hbi : b 2 ≤ 2 * hminus := by rw [hb_wing 2 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        exact ⟨by simpa [a] using (hz 2).1, le_trans (le_trans (hz 2).2 hbi) two_hminus_le_sqrt8⟩
      · exact ⟨by linarith [hz3], by linarith [hz3]⟩
      · have hbi : b 4 ≤ 2 * hminus := by rw [hb_wing 4 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        exact ⟨by simpa [a] using (hz 4).1, le_trans (le_trans (hz 4).2 hbi) two_hminus_le_sqrt8⟩
      · have hbi : b 5 ≤ 2 * hminus := by rw [hb_wing 5 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        exact ⟨by simpa [a] using (hz 5).1, le_trans (le_trans (hz 5).2 hbi) two_hminus_le_sqrt8⟩
    have hpos_all : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → ∀ i : Fin 6, 0 < z i := fun z hz i =>
      by linarith [((hdom_all z hz).2.2.1 i).1]
    have hdel_all : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → 0 < deltaXY z := fun z hz =>
      (hdom_all z hz).2.2.2
    have hlm_all : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → ∀ i : Fin 6,
        if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := by
      intro z hz i
      have hz0 : z 0 = y1 := le_antisymm (by have := (hz 0).2; rwa [hb0] at this) (by simpa [a] using (hz 0).1)
      have hz3 : z 3 = y4 := le_antisymm (by have := (hz 3).2; rwa [hb3] at this) (by simpa [a] using (hz 3).1)
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · rwa [hz0]
      · simp only [hlm_v4.1, ↓reduceIte]
        have hbi : b 1 ≤ 2 * hminus := by rw [hb_wing 1 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        linarith [(hz 1).2, two_hminus_lt_two_h0]
      · simp only [hlm_v4.2.1, ↓reduceIte]
        have hbi : b 2 ≤ 2 * hminus := by rw [hb_wing 2 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        linarith [(hz 2).2, two_hminus_lt_two_h0]
      · rwa [hz3]
      · simp only [hlm_v4.2.2.1, ↓reduceIte]
        have hbi : b 4 ≤ 2 * hminus := by rw [hb_wing 4 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        linarith [(hz 4).2, two_hminus_lt_two_h0]
      · simp only [hlm_v4.2.2.2, ↓reduceIte]
        have hbi : b 5 ≤ 2 * hminus := by rw [hb_wing 5 (by decide)]; split_ifs <;> linarith [nb17_two_hminus_bounds.1]
        linarith [(hz 5).2, two_hminus_lt_two_h0]
    refine pos_of_downward_fermat_left (S := S)
      ((restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
        (fun z hz => hpos_all z (fun i => hz i (Set.mem_univ i)))
        (fun z hz => hdel_all z (fun i => hz i (Set.mem_univ i)))).add continuousOn_const)
      ?_ ?_ ?_
    · intro y z hzy hyb _ ⟨hr, hGz⟩
      refine ⟨hr, rad2Gt2_downward (hdom_all y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
        (hdom_all z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy i).2) hGz⟩
    · intro k hkS z hz hzk
      have hak : (if k = 0 then y1 else if k = 3 then y4 else 2) = 2 := by
        rcases hS_sub k hkS with rfl | rfl | rfl | rfl <;> rfl
      exact hfaces k hkS z hz (by rwa [hak] at hzk)
    · intro z hz hgt
      have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by
        have hak : (if k = 0 then y1 else if k = 3 then y4 else 2) = 2 := by
          rcases hS_sub k hkS with rfl | rfl | rfl | rfl <;> rfl
        have := hgt k hkS; rwa [hak] at this
      rcases hbulk z hz hgt2 with hF | hG | ⟨k, hkS, hD⟩
      · exact Or.inl hF
      · exact Or.inr (Or.inl hG)
      · right; right
        have hlmk : cfg.lmMask k = true := by
          rcases hS_sub k hkS with rfl | rfl | rfl | rfl
          · exact hlm_v4.1
          · exact hlm_v4.2.1
          · exact hlm_v4.2.2.1
          · exact hlm_v4.2.2.2
        refine ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z), ?_, ?_⟩
        · exact (restGamma4F_hasDerivWithinAt_axis k cfg z (hpos_all z hz) (hdel_all z hz)
            (hlm_all z hz) (fun h => by rw [hlmk] at h; cases h)).add_const (c_extra y1 y4)
        · exact div_pos hD (Real.sqrt_pos.mpr (hdel_all z hz))
  -- Helper: canonical vector equality
  have hvec_eq : ∀ z : Fin 6 → ℝ, z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z => by
    funext i; fin_cases i <;> rfl
  -- Step 1: 1-free face {5} (p235) + V4 copies {4}, {2}, {1}
  have hf_5 : ∀ y6, 2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 2 y4 2 y6) := by
    intro y6 h6l h6h
    refine hrun {5} (vec6 y1 2 2 y4 2 (2 * hminus)) (by intro k hk; simp at hk; simp [hk]) rfl rfl
      (by intro i hi; fin_cases i <;> simp [vec6] at hi ⊢)
      (by intro k hk z hz hzk
          have hk5 : k = 5 := Finset.mem_singleton.mp hk; subst hk5
          have hzeq : z = vec6 y1 2 2 y4 2 2 := by
            funext i; fin_cases i
            · exact le_antisymm (hz 0).2 (by simpa [vec6] using (hz 0).1)
            · exact le_antisymm (hz 1).2 (by simpa [vec6] using (hz 1).1)
            · exact le_antisymm (hz 2).2 (by simpa [vec6] using (hz 2).1)
            · exact le_antisymm (hz 3).2 (by simpa [vec6] using (hz 3).1)
            · exact le_antisymm (hz 4).2 (by simpa [vec6] using (hz 4).1)
            · exact hzk
          rw [hzeq]; exact hbase)
      (by intro z hz hgt
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz2 : z 2 = 2 := le_antisymm (hz 2).2 (by simpa using (hz 2).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          have hz4 : z 4 = 2 := le_antisymm (hz 4).2 (by simpa using (hz 4).1)
          have hzeq : z = vec6 y1 2 2 y4 2 (z 5) := by
            funext i; fin_cases i <;> simp [vec6, hz0, hz1, hz2, hz3, hz4]
          rw [hzeq]
          rcases h235 (z 5) (hgt 5 (by decide)) (hz 5).2 with hF | hD | hR
          · exact Or.inl hF
          · exact Or.inr (Or.inr ⟨5, by decide, hD⟩)
          · exact Or.inr (Or.inl hR))
      (vec6 y1 2 2 y4 2 y6) (by intro i; fin_cases i <;> simp [vec6, h6l, h6h])
  have hf_4 : ∀ y5, 2 ≤ y5 → y5 ≤ 2 * hminus → P (vec6 y1 2 2 y4 y5 2) := fun y5 h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf_5 y5 h5l h5h)
  have hf_2 : ∀ y3, 2 ≤ y3 → y3 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 2 2) := fun y3 h3l h3h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf_5 y3 h3l h3h)
  have hf_1 : ∀ y2, 2 ≤ y2 → y2 ≤ 2 * hminus → P (vec6 y1 y2 2 y4 2 2) := fun y2 h2l h2h =>
    hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact hf_5 y2 h2l h2h)
  -- Step 2: 2-free faces {4,5}, {2,5}, {2,4} + V4 copies {1,2}, {1,4}, {1,5}
  have hf_45 : ∀ y5 y6, 2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 2 y4 y5 y6) := by
    intro y5 y6 h5l h5h h6l h6h
    refine hrun {4, 5} (vec6 y1 2 2 y4 (2 * hminus) (2 * hminus)) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp) rfl rfl
      (by intro i hi; fin_cases i <;> simp [vec6] at hi ⊢)
      (by intro k hk z hz hzk
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz2 : z 2 = 2 := le_antisymm (hz 2).2 (by simpa using (hz 2).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · rw [hvec_eq z, hz0, hz1, hz2, hz3, hzk]; exact hf_5 (z 5) (by simpa using (hz 5).1) (hz 5).2
          · rw [hvec_eq z, hz0, hz1, hz2, hz3, hzk]; exact hf_4 (z 4) (by simpa using (hz 4).1) (hz 4).2)
      (by intro z hz hgt
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz2 : z 2 = 2 := le_antisymm (hz 2).2 (by simpa using (hz 2).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          rw [hvec_eq z, hz0, hz1, hz2, hz3]
          rcases h23 (z 4) (z 5) (hgt 4 (by decide)) (hz 4).2 (hgt 5 (by decide)) (hz 5).2 with hF | hD | hR
          · exact Or.inl hF
          · exact Or.inr (Or.inr hD)
          · exact Or.inr (Or.inl hR))
      (vec6 y1 2 2 y4 y5 y6) (by intro i; fin_cases i <;> simp [vec6, h5l, h5h, h6l, h6h])
  have hf_12 : ∀ y2 y3, 2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus → P (vec6 y1 y2 y3 y4 2 2) := fun y2 y3 h2l h2h h3l h3h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf_45 y2 y3 h2l h2h h3l h3h)
  have hf_25 : ∀ y3 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 2 y6) := by
    intro y3 y6 h3l h3h h6l h6h
    refine hrun {2, 5} (vec6 y1 2 (2 * hminus) y4 2 (2 * hminus)) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp) rfl rfl
      (by intro i hi; fin_cases i <;> simp [vec6] at hi ⊢)
      (by intro k hk z hz hzk
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          have hz4 : z 4 = 2 := le_antisymm (hz 4).2 (by simpa using (hz 4).1)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · rw [hvec_eq z, hz0, hz1, hz3, hz4, hzk]; exact hf_5 (z 5) (by simpa using (hz 5).1) (hz 5).2
          · rw [hvec_eq z, hz0, hz1, hz3, hz4, hzk]; exact hf_2 (z 2) (by simpa using (hz 2).1) (hz 2).2)
      (by intro z hz hgt
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          have hz4 : z 4 = 2 := le_antisymm (hz 4).2 (by simpa using (hz 4).1)
          rw [hvec_eq z, hz0, hz1, hz3, hz4]
          rcases h25 (z 2) (z 5) (hgt 2 (by decide)) (hz 2).2 (hgt 5 (by decide)) (hz 5).2 with hF | hD | hR
          · exact Or.inl hF
          · exact Or.inr (Or.inr hD)
          · exact Or.inr (Or.inl hR))
      (vec6 y1 2 y3 y4 2 y6) (by intro i; fin_cases i <;> simp [vec6, h3l, h3h, h6l, h6h])
  have hf_14 : ∀ y2 y5, 2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus → P (vec6 y1 y2 2 y4 y5 2) := fun y2 y5 h2l h2h h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf_25 y2 y5 h2l h2h h5l h5h)
  have hf_24 : ∀ y3 y5, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 y5 2) := by
    intro y3 y5 h3l h3h h5l h5h
    refine hrun {2, 4} (vec6 y1 2 (2 * hminus) y4 (2 * hminus) 2) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp) rfl rfl
      (by intro i hi; fin_cases i <;> simp [vec6] at hi ⊢)
      (by intro k hk z hz hzk
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          have hz5 : z 5 = 2 := le_antisymm (hz 5).2 (by simpa using (hz 5).1)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · rw [hvec_eq z, hz0, hz1, hz3, hz5, hzk]; exact hf_4 (z 4) (by simpa using (hz 4).1) (hz 4).2
          · rw [hvec_eq z, hz0, hz1, hz3, hz5, hzk]; exact hf_2 (z 2) (by simpa using (hz 2).1) (hz 2).2)
      (by intro z hz hgt
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          have hz5 : z 5 = 2 := le_antisymm (hz 5).2 (by simpa using (hz 5).1)
          rw [hvec_eq z, hz0, hz1, hz3, hz5]
          rcases h26 (z 2) (z 4) (hgt 2 (by decide)) (hz 2).2 (hgt 4 (by decide)) (hz 4).2 with hF | hD | hR
          · exact Or.inl hF
          · exact Or.inr (Or.inr hD)
          · exact Or.inr (Or.inl hR))
      (vec6 y1 2 y3 y4 y5 2) (by intro i; fin_cases i <;> simp [vec6, h3l, h3h, h5l, h5h])
  have hf_15 : ∀ y2 y6, 2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 y2 2 y4 2 y6) := fun y2 y6 h2l h2h h6l h6h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf_24 y2 y6 h2l h2h h6l h6h)
  -- Step 3: 3-free face {2,4,5} + V4 copies {1,4,5}, {1,2,5}, {1,2,4}
  have hf_245 : ∀ y3 y5 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 y5 y6) := by
    intro y3 y5 y6 h3l h3h h5l h5h h6l h6h
    refine hrun {2, 4, 5} (vec6 y1 2 (2 * hminus) y4 (2 * hminus) (2 * hminus))
      (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp) rfl rfl
      (by intro i hi; fin_cases i <;> simp [vec6] at hi ⊢)
      (by intro k hk z hz hzk
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · rw [hvec_eq z, hz0, hz1, hz3, hzk]; exact hf_45 (z 4) (z 5) (by simpa using (hz 4).1) (hz 4).2 (by simpa using (hz 5).1) (hz 5).2
          · rw [hvec_eq z, hz0, hz1, hz3, hzk]; exact hf_25 (z 2) (z 5) (by simpa using (hz 2).1) (hz 2).2 (by simpa using (hz 5).1) (hz 5).2
          · rw [hvec_eq z, hz0, hz1, hz3, hzk]; exact hf_24 (z 2) (z 4) (by simpa using (hz 2).1) (hz 2).2 (by simpa using (hz 4).1) (hz 4).2)
      (by intro z hz hgt
          have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
          have hz1 : z 1 = 2 := le_antisymm (hz 1).2 (by simpa using (hz 1).1)
          have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
          rw [hvec_eq z, hz0, hz1, hz3]
          rcases h2 (z 2) (z 4) (z 5) (hgt 2 (by decide)) (hz 2).2 (hgt 4 (by decide)) (hz 4).2 (hgt 5 (by decide)) (hz 5).2 with hF | hD | hR
          · exact Or.inl hF
          · exact Or.inr (Or.inr hD)
          · exact Or.inr (Or.inl hR))
      (vec6 y1 2 y3 y4 y5 y6) (by intro i; fin_cases i <;> simp [vec6, h3l, h3h, h5l, h5h, h6l, h6h])
  have hf_145 : ∀ y2 y5 y6, 2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 y2 2 y4 y5 y6) := fun y2 y5 y6 h2l h2h h5l h5h h6l h6h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf_245 y2 y6 y5 h2l h2h h6l h6h h5l h5h)
  have hf_125 : ∀ y2 y3 y6, 2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 y2 y3 y4 2 y6) := fun y2 y3 y6 h2l h2h h3l h3h h6l h6h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf_245 y6 y2 y3 h6l h6h h2l h2h h3l h3h)
  have hf_124 : ∀ y2 y3 y5, 2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → P (vec6 y1 y2 y3 y4 y5 2) := fun y2 y3 y5 h2l h2h h3l h3h h5l h5h =>
    hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact hf_245 y5 y3 y2 h5l h5h h3l h3h h2l h2h)
  -- Step 4: 4-free bulk {1,2,4,5}
  intro y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h
  refine hrun {1, 2, 4, 5} (vec6 y1 (2 * hminus) (2 * hminus) y4 (2 * hminus) (2 * hminus))
    (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp) rfl rfl
    (by intro i hi; fin_cases i <;> simp [vec6] at hi ⊢)
    (by intro k hk z hz hzk
        have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
        have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · rw [hvec_eq z, hz0, hz3, hzk]; exact hf_245 (z 2) (z 4) (z 5) (by simpa using (hz 2).1) (hz 2).2 (by simpa using (hz 4).1) (hz 4).2 (by simpa using (hz 5).1) (hz 5).2
        · rw [hvec_eq z, hz0, hz3, hzk]; exact hf_145 (z 1) (z 4) (z 5) (by simpa using (hz 1).1) (hz 1).2 (by simpa using (hz 4).1) (hz 4).2 (by simpa using (hz 5).1) (hz 5).2
        · rw [hvec_eq z, hz0, hz3, hzk]; exact hf_125 (z 1) (z 2) (z 5) (by simpa using (hz 1).1) (hz 1).2 (by simpa using (hz 2).1) (hz 2).2 (by simpa using (hz 5).1) (hz 5).2
        · rw [hvec_eq z, hz0, hz3, hzk]; exact hf_124 (z 1) (z 2) (z 4) (by simpa using (hz 1).1) (hz 1).2 (by simpa using (hz 2).1) (hz 2).2 (by simpa using (hz 4).1) (hz 4).2)
    (by intro z hz hgt
        have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (by simpa using (hz 0).1)
        have hz3 : z 3 = y4 := le_antisymm (hz 3).2 (by simpa using (hz 3).1)
        rw [hvec_eq z, hz0, hz3]
        rcases hnone (z 1) (z 2) (z 4) (z 5) (hgt 1 (by decide)) (hz 1).2 (hgt 2 (by decide)) (hz 2).2
          (hgt 4 (by decide)) (hz 4).2 (hgt 5 (by decide)) (hz 5).2 with hF | hD | hR
        · exact Or.inl hF
        · exact Or.inr (Or.inr hD)
        · exact Or.inr (Or.inl hR))
    (vec6 y1 y2 y3 y4 y5 y6) (by intro i; fin_cases i <;> simp [vec6, h2l, h2h, h3l, h3h, h5l, h5h, h6l, h6h])

/-! ## 2. Shared Lemma 1: `SH_D1_M0_MSSSSS` -/

noncomputable def sh_D1_M0_cfg : RestFormulaCfg :=
  ⟨⟨(1 : Int), 0⟩, vec6 false true true true true true, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩, false⟩

theorem sh_D1_M0_MSSSSS_deriv (x : Fin 6 → ℝ)
    (h0l : 2 * h0 ≤ x 0) (h0h : x 0 ≤ 2 * hplus)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 2 * hminus)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 2 * hminus)
    (h3l : 2 ≤ x 3) (h3h : x 3 ≤ 2 * hminus)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 2 * hminus)
    (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 2 * hminus) :
    0 < restDerivTarget 0 sh_D1_M0_cfg x := by
  have hchk := Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_ok_any
  have hmem : (tBox Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box).mem x := by
    intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box,
        Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS_S00.d1_m0_msssss_p0_b0, tBox, vec6, tQR_toQ_toR];
       norm_num)
    · exact ⟨by linarith [two_h0_rat], by linarith [two_hplus_rat]⟩
    · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
    · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
    · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
    · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
    · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
  have hgoal := restDeriv_tree_sound_any 0 sh_D1_M0_cfg [] [] .v4
    Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box
    Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_tree
    hchk (fun h => absurd rfl h)
    (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box,
      Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS_S00.d1_m0_msssss_p0_b0, vec6, qrToQ_toR] <;> norm_num))
    (tBox_del_of_wide8001
      (by simp [Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box,
        Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS_S00.d1_m0_msssss_p0_b0, vec6, qrToQ_toR]; norm_num)
      (by simp [Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box,
        Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS_S00.d1_m0_msssss_p0_b0, vec6, qrToQ_toR]; norm_num)
      (fun i => by fin_cases i <;> simp [Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box,
        Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS_S00.d1_m0_msssss_p0_b0, vec6, qrToQ_toR] <;> norm_num)
      (fun i => by fin_cases i <;> simp [Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS.d1_m0_msssss_box,
        Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS_S00.d1_m0_msssss_p0_b0, vec6, qrToQ_toR] <;> norm_num))
    (by
      refine ⟨?_, ?_, ?_⟩ <;> (
        intro y hy
        rcases hy with ⟨F, hFm, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
        · simp only [List.mem_singleton] at hFm; subst hFm
          exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by
            rwa [restDerivTarget_perm_V4 0 (Or.inl rfl) sh_D1_M0_cfg ⟨rfl, rfl, rfl⟩ _ (by simp) y] at hFp⟩
        · cases hc
        · cases ho))
    x hmem (fun h => absurd rfl h)
  rcases hgoal with ⟨F, hFm, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hFm; subst hFm; exact hFp
  · cases hc
  · cases ho

/-- **Shared Lemma `SH_D1_M0_MSSSSS`** (exported for `BIXPCGW9455898160` & `W1` `GLFVCVK4` Part E2):
on `[2*h0, 2*hplus] × [2, 2*hminus]^5`, `gamma4fgcy` is monotone increasing in `y1` from `2*h0`. -/
theorem sh_D1_M0_MSSSSS (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy (2 * h0) y2 y3 y4 y5 y6 lmfun ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hF_eq : ∀ t, restGamma4F sh_D1_M0_cfg (vec6 t y2 y3 y4 y5 y6) = gamma4fgcy t y2 y3 y4 y5 y6 lmfun := fun t => by
    unfold restGamma4F sh_D1_M0_cfg; simp [vec6, qrToQ_toR]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpin := pin_axis_down_left 0 sh_D1_M0_cfg (G := fun _ => False)
    (a := vec6 (2 * h0) y2 y3 y4 y5 y6) (b := vec6 (2 * hplus) y2 y3 y4 y5 y6)
    (c_const := -gamma4fgcy (2 * h0) y2 y3 y4 y5 y6 lmfun + ε)
    (fun y hy i => by
      have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3; have h4 := hy 4; have h5 := hy 5
      simp only [vec6] at h0 h1 h2 h3 h4 h5
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · linarith [h0.1, two_h0_eq]
      · linarith [h1.1]
      · linarith [h2.1]
      · linarith [h3.1]
      · linarith [h4.1]
      · linarith [h5.1])
    (fun y hy => by
      have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3; have h4 := hy 4; have h5 := hy 5
      simp only [vec6] at h0 h1 h2 h3 h4 h5
      refine dX_box_pos_wide8001 (by linarith [h0.1, two_h0_eq]) (by linarith [h0.2, two_hplus_eq]) (fun i => ?_)
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by linarith [h0.1, two_h0_eq], by linarith [h0.2, two_hplus_eq]⟩
      · exact ⟨by linarith [h1.1], by linarith [h1.2, two_hminus_hi_rat]⟩
      · exact ⟨by linarith [h2.1], by linarith [h2.2, two_hminus_hi_rat]⟩
      · exact ⟨by linarith [h3.1], by linarith [h3.2, two_hminus_hi_rat]⟩
      · exact ⟨by linarith [h4.1], by linarith [h4.2, two_hminus_hi_rat]⟩
      · exact ⟨by linarith [h5.1], by linarith [h5.2, two_hminus_hi_rat]⟩)
    (fun y hy i => by
      have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3; have h4 := hy 4; have h5 := hy 5
      simp only [vec6] at h0 h1 h2 h3 h4 h5
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [sh_D1_M0_cfg, vec6, Bool.false_eq_true, ↓reduceIte]
      · exact h0.1
      · linarith [h1.2, two_hminus_lt_two_h0]
      · linarith [h2.2, two_hminus_lt_two_h0]
      · linarith [h3.2, two_hminus_lt_two_h0]
      · linarith [h4.2, two_hminus_lt_two_h0]
      · linarith [h5.2, two_hminus_lt_two_h0])
    (fun y _ hlt _ => by simpa [vec6] using hlt)
    (fun _ _ _ _ _ h => h)
    (fun y hy hy0 => by
      left
      have heq : y = vec6 (2 * h0) y2 y3 y4 y5 y6 := by
        funext i; fin_cases i
        · simpa [vec6] using hy0
        · exact le_antisymm (hy 1).2 (hy 1).1
        · exact le_antisymm (hy 2).2 (hy 2).1
        · exact le_antisymm (hy 3).2 (hy 3).1
        · exact le_antisymm (hy 4).2 (hy 4).1
        · exact le_antisymm (hy 5).2 (hy 5).1
      rw [heq, hF_eq]; linarith)
    (fun y hy _ => by
      have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3; have h4 := hy 4; have h5 := hy 5
      simp only [vec6] at h0 h1 h2 h3 h4 h5
      exact Or.inr (Or.inr (sh_D1_M0_MSSSSS_deriv y h0.1 h0.2
        (by linarith [h1.1]) (by linarith [h1.2])
        (by linarith [h2.1]) (by linarith [h2.2])
        (by linarith [h3.1]) (by linarith [h3.2])
        (by linarith [h4.1]) (by linarith [h4.2])
        (by linarith [h5.1]) (by linarith [h5.2]))))
    (vec6 y1 y2 y3 y4 y5 y6) (by intro i; fin_cases i <;> simp [vec6, h1l, h1h])
  rcases hpin with hpos | hF
  · rw [hF_eq] at hpos; linarith
  · exact False.elim hF

/-! ## 3. Shared Lemma 2: `SH_GAMMA3F_0090` -/

private theorem gamma3fTarget_perm_z2_15_24 (lmY1 : Bool) (cC : ℝ) (x : Fin 6 → ℝ) :
    gamma3fTarget lmY1 0 cC (permAct cOxIdx3 x) = gamma3fTarget lmY1 0 cC x := by
  have hd_eq : ∀ {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ},
      a1 * a1 = b1 * b1 →
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 h1 hd hd4; unfold dihY dihXf; rw [hd, hd4, h1]
  unfold gamma3fTarget permAct cOxIdx3 vec6; dsimp only
  rw [show deltaX 2 2 2 (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) =
      deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) by unfold deltaX; ring,
      hd_eq (b1 := Real.sqrt 2) (b2 := Real.sqrt 2) (b3 := Real.sqrt 2) (b4 := x 0) (b5 := x 1) (b6 := x 5) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring),
      hd_eq (a1 := Real.sqrt 2) (a2 := Real.sqrt 2) (a3 := Real.sqrt 2) (a4 := x 5) (a5 := x 1) (a6 := x 0)
            (b1 := Real.sqrt 2) (b2 := Real.sqrt 2) (b3 := Real.sqrt 2) (b4 := x 5) (b5 := x 0) (b6 := x 1) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring),
      hd_eq (a1 := Real.sqrt 2) (a2 := Real.sqrt 2) (a3 := Real.sqrt 2) (a4 := x 1) (a5 := x 0) (a6 := x 5)
            (b1 := Real.sqrt 2) (b2 := Real.sqrt 2) (b3 := Real.sqrt 2) (b4 := x 1) (b5 := x 5) (b6 := x 0) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring),
      hd_eq (b1 := x 0) (b2 := Real.sqrt 2) (b3 := x 1) (b4 := Real.sqrt 2) (b5 := x 5) (b6 := Real.sqrt 2) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)]
  cases lmY1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private theorem eta_y_swap23 (a b c : ℝ) : eta_y a c b = eta_y a b c := by
  unfold eta_y etaY etaX upsX; ring_nf

/-- **Shared Lemma `SH_GAMMA3F_0090`** (exported for `FHBVYXZb` & `QITNPEA5400790175b`):
on `[2*hminus, 2*hplus] × [2, 2*hminus]^2`,
`gamma3f y1 y2 y6 √2 lmfun > 0.009 ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2`. -/
theorem sh_GAMMA3F_0090 (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0.009 ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  let x : Fin 6 → ℝ := vec6 y1 y2 2 2 2 y6
  have hdom : RestCornerDom x := restCornerDom_of_hminus h1l h1h (fun i => by
    fin_cases i <;> simp only [x, vec6]
    · exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans h1h two_hplus_le_sqrt8⟩
    · exact ⟨h2l, le_trans h2h two_hminus_le_sqrt8⟩
    · exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
    · exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
    · exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
    · exact ⟨h6l, le_trans h6h two_hminus_le_sqrt8⟩)
  have hsym : ∀ lmY1 : Bool, SymInvariant .z2_15_24
      (RestTreeGoal [gamma3fTarget lmY1 (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ ⟨-9, 999⟩ : ℝ)] [.eta126Gt] []) := by
    intro lmY1 z hz
    have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by rw [qrToQ_toR]; norm_num
    rcases hz with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hFm; subst hFm
      rw [h0] at hFp ⊢
      exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by rwa [gamma3fTarget_perm_z2_15_24 lmY1 _ z] at hFp⟩
    · simp only [List.mem_singleton] at hcg; subst hcg
      right; left; refine ⟨.eta126Gt, List.mem_singleton.mpr rfl, ?_⟩
      change eta_y (z 0) (z 1) (z 5) ^ 2 > 1.34 ^ 2
      change eta_y (z 0) (z 5) (z 1) ^ 2 > 1.34 ^ 2 at hcgp
      rwa [eta_y_swap23] at hcgp
    · cases ho
  have hdel3_of : ∀ z : Fin 6 → ℝ,
      (2 ≤ z 0 ∧ z 0 ≤ 2.6508) → (2 ≤ z 1 ∧ z 1 ≤ 2.46352) → (2 ≤ z 5 ∧ z 5 ≤ 2.46352) →
      RestTreeActive [.eta126Gt] [] z → 0 < deltaX 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := by
    intro z h0 h1 h5 hact
    have hnot : ¬ (eta_y (z 0) (z 1) (z 5) ^ 2 > 1.34 ^ 2) :=
      hact.1 .eta126Gt (List.mem_singleton.mpr rfl)
    have hle : eta_y (z 0) (z 1) (z 5) ^ 2 ≤ (1.34 : ℝ) ^ 2 := le_of_not_gt hnot
    have hs8 : (2.6508 : ℝ) ≤ Real.sqrt 8 := by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]
    rw [eta_y_sq_eq h0.1 (by linarith) h1.1 (by linarith) h5.1 (by linarith)] at hle
    have hu : 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) :=
      upsX_pos_4_8 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    have hmul : (z 0 * z 0) * (z 1 * z 1) * (z 5 * z 5) ≤ (134 / 100 : ℝ) ^ 2 * upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := by
      have hdiv := (div_le_iff₀ hu).mp hle
      norm_num at hdiv ⊢; linarith
    exact gamma3f_delta3_pos_of_eta2_le h0.1 (by linarith) h1.1 (by linarith) h5.1 (by linarith) hmul
  have hg3_bridge : ∀ lmY1 : Bool, (if lmY1 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1) →
      0 < gamma3fTarget lmY1 (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ ⟨-9, 999⟩ : ℝ) x →
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0.009 := by
    intro lmY1 hlm hpos
    have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by rw [qrToQ_toR]; norm_num
    have hc : (qrToQ ⟨-9, 999⟩ : ℝ) = -9 / 1000 := by rw [qrToQ_toR]; norm_num
    rw [h0, hc, ← gamma3fExpr_eq_gamma3fTarget lmY1 0 (-9 / 1000) x hlm
      (le_trans h2h (le_of_lt two_hminus_lt_two_h0)) (le_trans h6h (le_of_lt two_hminus_lt_two_h0))] at hpos
    have heq : gamma3fExpr y1 y2 y6 lmfun = gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
      unfold gamma3fExpr gamma3f vol3r vol3f; rfl
    simp only [x, vec6, zero_mul, sub_zero, heq] at hpos
    linarith
  by_cases hy1 : y1 ≤ 2 * h0
  · have hmem : (tBox Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_box).mem x := by
      intro i; fin_cases i <;>
        simp only [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_db0, tBox, x, vec6, qrToQ_toR]
      · exact ⟨by linarith [two_hminus_lo_rat], by linarith [two_h0_rat]⟩
      · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
      · norm_num
      · norm_num
      · norm_num
      · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
    have hg := gamma3f_tree_sound_any true ⟨0, 0⟩ ⟨-9, 999⟩ [.eta126Gt] [] .z2_15_24
      Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_box
      Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_tree
      Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_ok_any
      (fun _ => restBoxDom_of_rat
        (by simp [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_db0, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_db0, vec6, qrToQ_toR] <;> norm_num))
      (fun z hz => by
        have h0 := (hz 0).1; have h1 := (hz 1).1; have h5 := (hz 5).1
        simp only [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_db0, tBox, vec6, qrToQ_toR] at h0 h1 h5
        exact ⟨by linarith, by linarith, by linarith⟩)
      (fun z hz hact => by
        have h0 := hz 0; have h1 := hz 1; have h5 := hz 5
        simp only [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m1_db0, tBox, vec6, qrToQ_toR] at h0 h1 h5
        exact hdel3_of z ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hact)
      (hsym true) x hmem (fun _ => hdom)
    rcases hg with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hFm; subst hFm
      exact Or.inl (hg3_bridge true (by simpa using hy1) hFp)
    · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
    · cases ho
  · have hy1ge : 2 * h0 ≤ y1 := le_of_not_ge hy1
    have hmem : (tBox Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_box).mem x := by
      intro i; fin_cases i <;>
        simp only [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_db0, tBox, x, vec6, qrToQ_toR]
      · exact ⟨by linarith [two_h0_rat], by linarith [two_hplus_rat]⟩
      · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
      · norm_num
      · norm_num
      · norm_num
      · exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
    have hg := gamma3f_tree_sound_any false ⟨0, 0⟩ ⟨-9, 999⟩ [.eta126Gt] [] .z2_15_24
      Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_box
      Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_tree
      Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_ok_any
      (fun _ => restBoxDom_of_rat
        (by simp [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_db0, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_db0, vec6, qrToQ_toR] <;> norm_num))
      (fun z hz => by
        have h0 := (hz 0).1; have h1 := (hz 1).1; have h5 := (hz 5).1
        simp only [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_db0, tBox, vec6, qrToQ_toR] at h0 h1 h5
        exact ⟨by linarith, by linarith, by linarith⟩)
      (fun z hz hact => by
        have h0 := hz 0; have h1 := hz 1; have h5 := hz 5
        simp only [Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_box,
          Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090.gamma3f_0090_m0_db0, tBox, vec6, qrToQ_toR] at h0 h1 h5
        exact hdel3_of z ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hact)
      (hsym false) x hmem (fun _ => hdom)
    rcases hg with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hFm; subst hFm
      exact Or.inl (hg3_bridge false (by simpa using hy1ge) hFp)
    · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
    · cases ho

/-! ## 4. Shared Lemma 3: `SH_DFERM_MSSMSS` -/

private noncomputable def mssmss_cfg (b0 b3 : Bool) : RestFormulaCfg :=
  ⟨⟨(1 : Int), 1⟩, vec6 b0 true true b3 true true, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩, false⟩

private theorem mssmss_restGamma4F_eq (b0 b3 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (mssmss_cfg b0 b3) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  unfold restGamma4F mssmss_cfg; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; ring

private theorem mssmss_band_close (b0 b3 : Bool)
    (c : ℝ → ℝ → ℝ) (y1 y4 : ℝ)
    (h1l : if b0 then 2 * hminus ≤ y1 else 2 * h0 ≤ y1)
    (h1h : if b0 then y1 ≤ 2 * h0 else y1 ≤ 2 * hplus)
    (h4l : if b3 then 2 * hminus ≤ y4 else 2 * h0 ≤ y4)
    (h4h : if b3 then y4 ≤ 2 * h0 else y4 ≤ 2 * hplus)
    (h2d : gamma4fgcy y1 2 2 y4 2 2 lmfun / 2 + c y1 y4 > 0 ∨ yOfX rad2X y1 2 2 y4 2 2 > 2)
    (s_none s_2 s_23 s_25 s_26 s_235 : List RestDagSpec)
    (b_none b_2 b_23 b_25 b_26 b_235 : CBox6)
    (t_none t_2 t_23 t_25 t_26 t_235 : RestTree)
    (ok_none : checkRestTreeAny (s_none.map RestDagSpec.mkFn) [.rad2Gt2] [] .v4 b_none t_none)
    (ok_2    : checkRestTreeAny (s_2.map RestDagSpec.mkFn)    [.rad2Gt2] [] .v4 b_2 t_2)
    (ok_23   : checkRestTreeAny (s_23.map RestDagSpec.mkFn)   [.rad2Gt2] [] .v4 b_23 t_23)
    (ok_25   : checkRestTreeAny (s_25.map RestDagSpec.mkFn)   [.rad2Gt2] [] .v4 b_25 t_25)
    (ok_26   : checkRestTreeAny (s_26.map RestDagSpec.mkFn)   [.rad2Gt2] [] .v4 b_26 t_26)
    (ok_235  : checkRestTreeAny (s_235.map RestDagSpec.mkFn)  [.rad2Gt2] [] .v4 b_235 t_235)
    (hs_none : ∀ s ∈ s_none, ∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), s = .deriv k (mssmss_cfg b0 b3))
    (hs_2    : ∀ s ∈ s_2,    ∃ k ∈ ({2, 4, 5} : Finset (Fin 6)),    s = .deriv k (mssmss_cfg b0 b3))
    (hs_23   : ∀ s ∈ s_23,   ∃ k ∈ ({4, 5} : Finset (Fin 6)),       s = .deriv k (mssmss_cfg b0 b3))
    (hs_25   : ∀ s ∈ s_25,   ∃ k ∈ ({2, 5} : Finset (Fin 6)),       s = .deriv k (mssmss_cfg b0 b3))
    (hs_26   : ∀ s ∈ s_26,   ∃ k ∈ ({2, 4} : Finset (Fin 6)),       s = .deriv k (mssmss_cfg b0 b3))
    (hs_235  : ∀ s ∈ s_235,  ∃ k ∈ ({5} : Finset (Fin 6)),          s = .deriv k (mssmss_cfg b0 b3))
    (hb_none : b_none = ⟨vec6 (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩,
                         vec6 (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨15397, 6249⟩ ⟨15397, 6249⟩ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩)
    (hb_2    : b_2    = ⟨vec6 (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩,
                         vec6 (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨2, 0⟩ ⟨15397, 6249⟩ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩)
    (hb_23   : b_23   = ⟨vec6 (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩,
                         vec6 (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩)
    (hb_25   : b_25   = ⟨vec6 (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩,
                         vec6 (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨2, 0⟩ ⟨15397, 6249⟩ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨2, 0⟩ ⟨15397, 6249⟩⟩)
    (hb_26   : b_26   = ⟨vec6 (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩,
                         vec6 (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨2, 0⟩ ⟨15397, 6249⟩ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨15397, 6249⟩ ⟨2, 0⟩⟩)
    (hb_235  : b_235  = ⟨vec6 (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) ⟨2, 0⟩ ⟨2, 0⟩,
                         vec6 (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨2, 0⟩ ⟨2, 0⟩ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) ⟨2, 0⟩ ⟨15397, 6249⟩⟩) :
    ∀ y2 y3 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + c y1 y4 > 0 ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  have hy1_rng : (2.4635 : ℝ) ≤ y1 ∧ y1 ≤ 2.6508 := by
    cases b0 <;> simp only [↓reduceIte, Bool.false_eq_true] at h1l h1h
    · exact ⟨by linarith [two_h0_eq], by linarith [two_hplus_eq]⟩
    · exact ⟨by linarith [nb17_two_hminus_bounds.1], by linarith [two_h0_eq]⟩
  have hy4_rng : (2 : ℝ) ≤ y4 ∧ y4 ≤ Real.sqrt 8 := by
    cases b3 <;> simp only [↓reduceIte, Bool.false_eq_true] at h4l h4h
    · exact ⟨by linarith [two_h0_eq], le_trans h4h two_hplus_le_sqrt8⟩
    · exact ⟨by linarith [nb17_two_hminus_bounds.1], by linarith [two_h0_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
  have h1_box : (qrToQ (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) : ℝ) ≤ y1 ∧
      y1 ≤ (qrToQ (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) : ℝ) := by
    cases b0 <;> simp only [↓reduceIte, Bool.false_eq_true, qrToQ_toR] at h1l h1h ⊢
    · exact ⟨by linarith [two_h0_rat], by linarith [two_hplus_rat]⟩
    · exact ⟨by linarith [two_hminus_lo_rat], by linarith [two_h0_rat]⟩
  have h4_box : (qrToQ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) : ℝ) ≤ y4 ∧
      y4 ≤ (qrToQ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) : ℝ) := by
    cases b3 <;> simp only [↓reduceIte, Bool.false_eq_true, qrToQ_toR] at h4l h4h ⊢
    · exact ⟨by linarith [two_h0_rat], by linarith [two_hplus_rat]⟩
    · exact ⟨by linarith [two_hminus_lo_rat], by linarith [two_h0_rat]⟩
  have hdom_mk : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      RestCornerDom (vec6 y1 a2 a3 y4 a5 a6) := fun a2 a3 a5 a6 h2l h2h h3l h3h h5l h5h h6l h6h =>
    restCornerDom_of_bounds hy1_rng.1 hy1_rng.2 (fun i => by
      fin_cases i <;> simp only [vec6]
      · exact ⟨by linarith, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
      · exact ⟨h2l, le_trans h2h two_hminus_le_sqrt8⟩
      · exact ⟨h3l, le_trans h3h two_hminus_le_sqrt8⟩
      · exact hy4_rng
      · exact ⟨h5l, le_trans h5h two_hminus_le_sqrt8⟩
      · exact ⟨h6l, le_trans h6h two_hminus_le_sqrt8⟩)
  have h0l_r : (2.4635 : ℝ) ≤ (qrToQ (if b0 then ⟨4927, 1999⟩ else ⟨63, 24⟩) : ℝ) := by
    cases b0 <;> simp [qrToQ_toR] <;> norm_num
  have h0h_r : (qrToQ (if b0 then ⟨63, 24⟩ else ⟨6627, 2499⟩) : ℝ) ≤ 2.6508 := by
    cases b0 <;> simp [qrToQ_toR] <;> norm_num
  have h4lo_r : (2 : ℝ) ≤ (qrToQ (if b3 then ⟨4927, 1999⟩ else ⟨63, 24⟩) : ℝ) := by
    cases b3 <;> simp [qrToQ_toR] <;> norm_num
  have h4hi_r : (qrToQ (if b3 then ⟨63, 24⟩ else ⟨6627, 2499⟩) : ℝ) ≤ 22627417 / 8000000 := by
    cases b3 <;> simp [qrToQ_toR] <;> norm_num
  have h2m_r : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hrun_face : ∀ (S : Finset (Fin 6)) (specs : List RestDagSpec) (box : CBox6) (tree : RestTree),
      checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .v4 box tree →
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
      (∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (box.hi i) : ℝ) ≤ 2) →
      (∀ s ∈ specs, ∃ k ∈ S, s = .deriv k (mssmss_cfg b0 b3)) →
      (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ) → (qrToQ (box.hi 0) : ℝ) ≤ 2.6508 →
      (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ)) →
      (∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000) →
      ∀ x, (tBox box).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
        (∃ k ∈ S, 0 < restDerivTarget k (mssmss_cfg b0 b3) x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
    intro S specs box tree hok hS hpin hs h0l' h0h' hlo' hhi' x hx hd hgt
    have hev := fermat_v4_rad2_face_eval (mssmss_cfg b0 b3) S specs box tree hok hS hpin
      ⟨rfl, rfl, rfl, rfl⟩ (fun s hsm => Or.inl (hs s hsm)) h0l' h0h' hlo' hhi'
      (fun s hsm => by obtain ⟨_, _, rfl⟩ := hs s hsm; trivial) x hx hd hgt
    rcases hev with ⟨hmem, _⟩ | hD | hR
    · obtain ⟨_, _, hc⟩ := hs _ hmem; cases hc
    · exact Or.inl hD
    · exact Or.inr hR
  have hcas := v4_fermat_cascade_4 (mssmss_cfg b0 b3) true c y1 y4 hy1_rng.1 hy1_rng.2 hy4_rng.1 hy4_rng.2
    (by simp [mssmss_cfg]; cases b0 <;> simp at h1l h1h ⊢ <;> assumption)
    (by simp [mssmss_cfg]; cases b3 <;> simp at h4l h4h ⊢ <;> assumption)
    ⟨rfl, rfl, rfl, rfl⟩
    (by rw [mssmss_restGamma4F_eq]; rcases h2d with h | h; exact Or.inl h; exact Or.inr ⟨rfl, h⟩)
    (fun y6 h6l h6h => by
      have hres := hrun_face {5} s_235 b_235 t_235 ok_235 (by intro k hk; simp at hk; simp [hk])
        (by intro i hi hni; subst hb_235; rcases hi with rfl | rfl | rfl | rfl <;> simp [vec6, qrToQ_toR] at hni ⊢)
        hs_235 (by subst hb_235; exact h0l_r) (by subst hb_235; exact h0h_r)
        (fun i => by subst hb_235; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0l_r, h4lo_r])
        (fun i => by subst hb_235; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0h_r, h4hi_r])
        (vec6 y1 2 2 y4 2 y6)
        (by subst hb_235; intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact h1_box | exact h4_box | (simp [tBox, vec6]; try (norm_num; constructor <;> linarith [two_hminus_hi_rat])))
        (hdom_mk 2 2 2 y6 le_rfl h2m_r le_rfl h2m_r le_rfl h2m_r (le_of_lt h6l) h6h)
        (by intro k hk; simp at hk; subst hk; exact h6l)
      rcases hres with ⟨k, hk, hD⟩ | hR
      · simp at hk; subst hk; exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr ⟨rfl, hR⟩))
    (fun y5 y6 h5l h5h h6l h6h => by
      have hres := hrun_face {4, 5} s_23 b_23 t_23 ok_23 (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; subst hb_23; rcases hi with rfl | rfl | rfl | rfl <;> simp [vec6, qrToQ_toR] at hni ⊢)
        hs_23 (by subst hb_23; exact h0l_r) (by subst hb_23; exact h0h_r)
        (fun i => by subst hb_23; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0l_r, h4lo_r])
        (fun i => by subst hb_23; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0h_r, h4hi_r])
        (vec6 y1 2 2 y4 y5 y6)
        (by subst hb_23; intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact h1_box | exact h4_box | (simp [tBox, vec6]; try (norm_num; constructor <;> linarith [two_hminus_hi_rat])))
        (hdom_mk 2 2 y5 y6 le_rfl h2m_r le_rfl h2m_r (le_of_lt h5l) h5h (le_of_lt h6l) h6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
      rcases hres with hD | hR; exact Or.inr (Or.inl hD); exact Or.inr (Or.inr ⟨rfl, hR⟩))
    (fun y3 y6 h3l h3h h6l h6h => by
      have hres := hrun_face {2, 5} s_25 b_25 t_25 ok_25 (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; subst hb_25; rcases hi with rfl | rfl | rfl | rfl <;> simp [vec6, qrToQ_toR] at hni ⊢)
        hs_25 (by subst hb_25; exact h0l_r) (by subst hb_25; exact h0h_r)
        (fun i => by subst hb_25; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0l_r, h4lo_r])
        (fun i => by subst hb_25; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0h_r, h4hi_r])
        (vec6 y1 2 y3 y4 2 y6)
        (by subst hb_25; intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact h1_box | exact h4_box | (simp [tBox, vec6]; try (norm_num; constructor <;> linarith [two_hminus_hi_rat])))
        (hdom_mk 2 y3 2 y6 le_rfl h2m_r (le_of_lt h3l) h3h le_rfl h2m_r (le_of_lt h6l) h6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
      rcases hres with hD | hR; exact Or.inr (Or.inl hD); exact Or.inr (Or.inr ⟨rfl, hR⟩))
    (fun y3 y5 h3l h3h h5l h5h => by
      have hres := hrun_face {2, 4} s_26 b_26 t_26 ok_26 (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; subst hb_26; rcases hi with rfl | rfl | rfl | rfl <;> simp [vec6, qrToQ_toR] at hni ⊢)
        hs_26 (by subst hb_26; exact h0l_r) (by subst hb_26; exact h0h_r)
        (fun i => by subst hb_26; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0l_r, h4lo_r])
        (fun i => by subst hb_26; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0h_r, h4hi_r])
        (vec6 y1 2 y3 y4 y5 2)
        (by subst hb_26; intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact h1_box | exact h4_box | (simp [tBox, vec6]; try (norm_num; constructor <;> linarith [two_hminus_hi_rat])))
        (hdom_mk 2 y3 y5 2 le_rfl h2m_r (le_of_lt h3l) h3h (le_of_lt h5l) h5h le_rfl h2m_r)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
      rcases hres with hD | hR; exact Or.inr (Or.inl hD); exact Or.inr (Or.inr ⟨rfl, hR⟩))
    (fun y3 y5 y6 h3l h3h h5l h5h h6l h6h => by
      have hres := hrun_face {2, 4, 5} s_2 b_2 t_2 ok_2 (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
        (by intro i hi hni; subst hb_2; rcases hi with rfl | rfl | rfl | rfl <;> simp [vec6, qrToQ_toR] at hni ⊢)
        hs_2 (by subst hb_2; exact h0l_r) (by subst hb_2; exact h0h_r)
        (fun i => by subst hb_2; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0l_r, h4lo_r])
        (fun i => by subst hb_2; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0h_r, h4hi_r])
        (vec6 y1 2 y3 y4 y5 y6)
        (by subst hb_2; intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact h1_box | exact h4_box | (simp [tBox, vec6]; try (norm_num; constructor <;> linarith [two_hminus_hi_rat])))
        (hdom_mk 2 y3 y5 y6 le_rfl h2m_r (le_of_lt h3l) h3h (le_of_lt h5l) h5h (le_of_lt h6l) h6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption)
      rcases hres with hD | hR; exact Or.inr (Or.inl hD); exact Or.inr (Or.inr ⟨rfl, hR⟩))
    (fun y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h => by
      have hres := hrun_face {1, 2, 4, 5} s_none b_none t_none ok_none (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
        hs_none (by subst hb_none; exact h0l_r) (by subst hb_none; exact h0h_r)
        (fun i => by subst hb_none; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0l_r, h4lo_r])
        (fun i => by subst hb_none; fin_cases i <;> simp [vec6, qrToQ_toR] <;> linarith [h0h_r, h4hi_r])
        (vec6 y1 y2 y3 y4 y5 y6)
        (by subst hb_none; intro i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact h1_box | exact h4_box | (simp [tBox, vec6]; try (norm_num; constructor <;> linarith [two_hminus_hi_rat])))
        (hdom_mk y2 y3 y5 y6 (le_of_lt h2l) h2h (le_of_lt h3l) h3h (le_of_lt h5l) h5h (le_of_lt h6l) h6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption)
      rcases hres with hD | hR; exact Or.inr (Or.inl hD); exact Or.inr (Or.inr ⟨rfl, hR⟩))
  intro y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h
  rcases hcas y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h with hF | ⟨_, hR⟩
  · rw [mssmss_restGamma4F_eq] at hF; exact Or.inl hF
  · exact Or.inr hR

/-- **Shared Lemma `SH_DFERM_MSSMSS`** (exported for `GLFVCVK4a8328676778` & `QITNPEA5400790175b`):
universal 6D → 2D collapse on `M × S^2 × M × S^2` for ANY `c : ℝ → ℝ → ℝ`! -/
theorem sh_DFERM_MSSMSS (c : ℝ → ℝ → ℝ)
    (h2d : ∀ y1 y4 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus → 2 * hminus ≤ y4 → y4 ≤ 2 * hplus →
      gamma4fgcy y1 2 2 y4 2 2 lmfun / 2 + c y1 y4 > 0 ∨ yOfX rad2X y1 2 2 y4 2 2 > 2) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 * hminus ≤ y4 → y4 ≤ 2 * hplus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + c y1 y4 > 0 ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  open Kepler.Nli.RestCompact.Shards.SH_DFERM_MSSMSS in
  have hm1m0 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, ∀ f : ℝ → ℝ → ℝ,
      2 * hminus ≤ a1 → a1 ≤ 2 * h0 → 2 * h0 ≤ a4 → a4 ≤ 2 * hplus →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      (gamma4fgcy a1 2 2 a4 2 2 lmfun / 2 + f a1 a4 > 0 ∨ yOfX rad2X a1 2 2 a4 2 2 > 2) →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / 2 + f a1 a4 > 0 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
    intro a1 a2 a3 a4 a5 a6 f ha1l ha1h ha4l ha4h ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h h2d'
    exact mssmss_band_close true false f a1 a4 ha1l ha1h ha4l ha4h h2d'
      [.deriv 1 (mssmss_cfg true false), .deriv 2 (mssmss_cfg true false)]
      [.deriv 2 (mssmss_cfg true false), .deriv 4 (mssmss_cfg true false)]
      [.deriv 4 (mssmss_cfg true false)]
      [.deriv 2 (mssmss_cfg true false)]
      [.deriv 2 (mssmss_cfg true false)]
      [.deriv 5 (mssmss_cfg true false)]
      mssmss_m1m0_pnone_f2356_box mssmss_m1m0_p2_f356_box mssmss_m1m0_p23_f56_box
      mssmss_m1m0_p25_f36_box mssmss_m1m0_p26_f35_box mssmss_m1m0_p235_f6_box
      mssmss_m1m0_pnone_f2356_tree mssmss_m1m0_p2_f356_tree mssmss_m1m0_p23_f56_tree
      mssmss_m1m0_p25_f36_tree mssmss_m1m0_p26_f35_tree mssmss_m1m0_p235_f6_tree
      mssmss_m1m0_pnone_f2356_ok_any mssmss_m1m0_p2_f356_ok_any mssmss_m1m0_p23_f56_ok_any
      mssmss_m1m0_p25_f36_ok_any mssmss_m1m0_p26_f35_ok_any mssmss_m1m0_p235_f6_ok_any
      (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact ⟨1, by decide, rfl⟩; exact ⟨2, by decide, rfl⟩)
      (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact ⟨2, by decide, rfl⟩; exact ⟨4, by decide, rfl⟩)
      (by intro s hs; simp at hs; subst hs; exact ⟨4, by decide, rfl⟩)
      (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
      (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
      (by intro s hs; simp at hs; subst hs; exact ⟨5, by decide, rfl⟩)
      rfl rfl rfl rfl rfl rfl a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
  open Kepler.Nli.RestCompact.Shards.SH_DFERM_MSSMSS in
  by_cases hy1 : y1 ≤ 2 * h0
  · by_cases hy4 : y4 ≤ 2 * h0
    · -- m1m1
      exact mssmss_band_close true true c y1 y4 h1l hy1 h4l hy4 (h2d y1 y4 h1l h1h h4l h4h)
        [.deriv 1 (mssmss_cfg true true), .deriv 2 (mssmss_cfg true true), .deriv 5 (mssmss_cfg true true)]
        [.deriv 2 (mssmss_cfg true true), .deriv 4 (mssmss_cfg true true), .deriv 5 (mssmss_cfg true true)]
        [.deriv 4 (mssmss_cfg true true)]
        [.deriv 2 (mssmss_cfg true true)]
        [.deriv 2 (mssmss_cfg true true)]
        [.deriv 5 (mssmss_cfg true true)]
        mssmss_m1m1_pnone_f2356_box mssmss_m1m1_p2_f356_box mssmss_m1m1_p23_f56_box
        mssmss_m1m1_p25_f36_box mssmss_m1m1_p26_f35_box mssmss_m1m1_p235_f6_box
        mssmss_m1m1_pnone_f2356_tree mssmss_m1m1_p2_f356_tree mssmss_m1m1_p23_f56_tree
        mssmss_m1m1_p25_f36_tree mssmss_m1m1_p26_f35_tree mssmss_m1m1_p235_f6_tree
        mssmss_m1m1_pnone_f2356_ok_any mssmss_m1m1_p2_f356_ok_any mssmss_m1m1_p23_f56_ok_any
        mssmss_m1m1_p25_f36_ok_any mssmss_m1m1_p26_f35_ok_any mssmss_m1m1_p235_f6_ok_any
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact ⟨1, by decide, rfl⟩; exact ⟨2, by decide, rfl⟩; exact ⟨5, by decide, rfl⟩)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact ⟨2, by decide, rfl⟩; exact ⟨4, by decide, rfl⟩; exact ⟨5, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨4, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨5, by decide, rfl⟩)
        rfl rfl rfl rfl rfl rfl y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h
    · -- m1m0
      exact hm1m0 y1 y2 y3 y4 y5 y6 c h1l hy1 (le_of_not_ge hy4) h4h h2l h2h h3l h3h h5l h5h h6l h6h
        (h2d y1 y4 h1l h1h h4l h4h)
  · by_cases hy4 : y4 ≤ 2 * h0
    · -- m0m1 via S4 involution (3,1,5,0,4,2) on m1m0!
      have hres := hm1m0 y4 y2 y6 y1 y5 y3 (fun a b => c b a)
        h4l hy4 (le_of_not_ge hy1) h1h h2l h2h h6l h6h h5l h5h h3l h3h
        (by
          rw [gamma4fgcy_s4Swap14, rad2X_s4Swap14]
          exact h2d y1 y4 h1l h1h h4l h4h)
      rwa [gamma4fgcy_s4Swap14, rad2X_s4Swap14] at hres
    · -- m0m0
      exact mssmss_band_close false false c y1 y4 (le_of_not_ge hy1) h1h (le_of_not_ge hy4) h4h (h2d y1 y4 h1l h1h h4l h4h)
        [.deriv 1 (mssmss_cfg false false), .deriv 2 (mssmss_cfg false false)]
        [.deriv 2 (mssmss_cfg false false), .deriv 4 (mssmss_cfg false false), .deriv 5 (mssmss_cfg false false)]
        [.deriv 4 (mssmss_cfg false false)]
        [.deriv 2 (mssmss_cfg false false)]
        [.deriv 2 (mssmss_cfg false false)]
        [.deriv 5 (mssmss_cfg false false)]
        mssmss_m0m0_pnone_f2356_box mssmss_m0m0_p2_f356_box mssmss_m0m0_p23_f56_box
        mssmss_m0m0_p25_f36_box mssmss_m0m0_p26_f35_box mssmss_m0m0_p235_f6_box
        mssmss_m0m0_pnone_f2356_tree mssmss_m0m0_p2_f356_tree mssmss_m0m0_p23_f56_tree
        mssmss_m0m0_p25_f36_tree mssmss_m0m0_p26_f35_tree mssmss_m0m0_p235_f6_tree
        mssmss_m0m0_pnone_f2356_ok_any mssmss_m0m0_p2_f356_ok_any mssmss_m0m0_p23_f56_ok_any
        mssmss_m0m0_p25_f36_ok_any mssmss_m0m0_p26_f35_ok_any mssmss_m0m0_p235_f6_ok_any
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact ⟨1, by decide, rfl⟩; exact ⟨2, by decide, rfl⟩)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact ⟨2, by decide, rfl⟩; exact ⟨4, by decide, rfl⟩; exact ⟨5, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨4, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨2, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact ⟨5, by decide, rfl⟩)
        rfl rfl rfl rfl rfl rfl y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h

end Kepler.Nli.RestCompact.SharedW0
