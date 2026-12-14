/-
Kepler.Text.Local.LA35.Qknvmlb3Endgame — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.Qknvmlb3Kit

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
open scoped BigOperators
namespace Kepler.Text

/-! ## The `k' = 3` tau3-azimuth transport (window specialization of HOL
8445-9059 `SUM_AZIM_EQ_ANGLE_EQ4`; the slot pi-bounds come from the
definitional convexity conjuncts plus the diagonal azimuth split). -/

private theorem slots3_le4 {s : ScsV39} {vv : ℕ → V3} {k p q : ℕ}
    (hk : s.k = k) (hscs : isScsV39 s) (hBB : BBsV39 s vv) (hk3 : 3 < k)
    (hconv : ConvexLocalFan (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))))
    (hper : Periodic vv k)
    (hinjM : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hMM : vv ∈ MMsV39 s) (hbm4 : s.bm p q < 4)
    (hd1 : ¬(p % k = q % k)) (hd2 : ¬((p + 1) % k = q % k))
    (hpq2 : (p % k + 2) % k = q % k)
    (E' : Set (Set V3))
    (hE' : Set.range (fun i => {vv (i % 3 + p % k), vv ((i + 1) % 3 + p % k)}) = E') :
    tau3 (vv (p % k)) (vv (1 % 3 + p % k)) (vv (2 % 3 + p % k))
      = ∑ i ∈ Finset.range 3, rhoFun (norm (vv (i % 3 + p % k))) *
          azimInFan (vv (i % 3 + p % k), vv ((i + 1) % 3 + p % k)) E'
        - (Real.pi + sol0) := by
  have hk0 : 0 < k := by omega
  have hq' : q % k < k := Nat.mod_lt q hk0
  have hsub : Set.range vv ⊆ ballAnnulus := hBB.1
  -- the three window vertices and the master transports
  have hw1 : vv (1 % 3 + p % k) = vv (p % k + 1) := by
    rw [show (1:ℕ) % 3 = 1 from rfl, Nat.add_comm]
  have hw2 : vv (2 % 3 + p % k) = vv (q % k) := by
    rw [show (2:ℕ) % 3 = 2 from rfl, Nat.add_comm,
      ← periodic_mod_eq_p23 hper (p % k + 2), hpq2]
  have hw3 : vv (3 % 3 + p % k) = vv (p % k) := by
    rw [show (3:ℕ) % 3 = 0 from rfl, Nat.zero_add]
  have hw4 : vv (4 % 3 + p % k) = vv (p % k + 1) := by
    rw [show (4:ℕ) % 3 = 1 from rfl, Nat.add_comm]
  -- distance facts
  have twoLe : ∀ x y : ℕ, ¬(x % k = y % k) → 2 ≤ dist (vv x) (vv y) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdiag2, -, -, -, -, -⟩ := hscs
    rw [hk] at hdiag2
    intro x y hne
    have hxk : x % k < k := Nat.mod_lt x hk0
    have hyk : y % k < k := Nat.mod_lt y hk0
    have h1 : (2 : ℝ) ≤ s.a (x % k) (y % k) := hdiag2 (x % k) (y % k) ⟨hxk, hyk, hne⟩
    have h2 : s.a (x % k) (y % k) ≤ dist (vv (x % k)) (vv (y % k)) :=
      (hBB.2.2.1 (x % k) (y % k)).1
    have h3 : dist (vv (x % k)) (vv (y % k)) = dist (vv x) (vv y) := by
      rw [periodic_mod_eq_p23 hper x, periodic_mod_eq_p23 hper y]
    rw [← h3]
    exact h1.trans h2
  have hduv1 : dist (vv (p % k)) (vv (p % k + 1)) ≤ cstab :=
    distPairCstab_le4 hk hscs hBB hk3 (p % k)
  have hdv1w : dist (vv (p % k + 1)) (vv (p % k + 2)) ≤ cstab :=
    distPairCstab_le4 hk hscs hBB hk3 (p % k + 1)
  have hduw : dist (vv (p % k)) (vv (q % k)) < 4 :=
    distDiag4_le4 hk hscs hMM hk0 hbm4
  have hne01 : ¬((p % k) % k = (p % k + 1) % k) :=
    stepNe_le4 (k := k) (i := p % k) (t := 1) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  -- non-collinearity kit (Collinear3 is set-based, so argument swaps are rfl)
  have hnorm362 : ∀ x : ℕ, ‖vv x - vv (x + 1)‖ ≤ 3.62 := by
    intro x
    have hd := distPairCstab_le4 hk hscs hBB hk3 x
    rw [dist_eq_norm] at hd
    have hc : (cstab:ℝ) = 3.01 := rfl
    exact hd.trans (by rw [hc]; norm_num)
  have hnc01 : ¬ Collinear3 0 (vv (p % k)) (vv (p % k + 1)) :=
    NONPARALLEL_BALL_ANNULUS362 (hsub (Set.mem_range_self (p % k)))
      (hsub (Set.mem_range_self (p % k + 1))) (twoLe (p % k) (p % k + 1) hne01)
      (hnorm362 (p % k))
  have hnc0w : ¬ Collinear3 0 (vv (p % k)) (vv (q % k)) :=
    noncollAnnulus4_le4 (hsub (Set.mem_range_self (p % k)))
      (hsub (Set.mem_range_self (q % k)))
      (twoLe (p % k) (q % k) (fun hh => hd1 (by
        rw [Nat.mod_eq_of_lt (Nat.mod_lt p hk0), Nat.mod_eq_of_lt hq'] at hh
        exact hh)))
      hduw
  have hnc1w : ¬ Collinear3 0 (vv (p % k + 1)) (vv (q % k)) := by
    have hd : dist (vv (p % k + 1)) (vv (q % k)) ≤ cstab := by
      have h2 := hdv1w
      have hq2 : vv (p % k + 2) = vv (q % k) := by
        rw [← periodic_mod_eq_p23 hper (p % k + 2), hpq2]
      rw [hq2] at h2
      exact h2
    have hne1w : ¬((p % k + 1) % k = q % k) := by
      have htr : (p + 1) % k = (p % k + 1) % k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show (1:ℕ) < k from by omega)]
      rw [← htr]
      exact hd2
    have h2 := twoLe (p % k + 1) (q % k) (fun hh => hne1w
      (by rw [Nat.mod_eq_of_lt hq'] at hh; exact hh))
    have hd3 : ‖vv (p % k + 1) - vv (q % k)‖ ≤ 3.62 := by
      rw [dist_eq_norm] at hd
      exact le_trans hd (by norm_num [cstab])
    exact NONPARALLEL_BALL_ANNULUS362 (hsub (Set.mem_range_self (p % k + 1)))
      (hsub (Set.mem_range_self (q % k))) h2 hd3
  -- master darts and their azimuth values
  have hdart0 : (vv (p % k), vv (p % k + 1)) ∈
      (Set.range fun i => (vv i, vv (i + 1))) := Set.mem_range.mpr ⟨p % k, rfl⟩
  have hdart1 : (vv (p % k + 1), vv (p % k + 2)) ∈
      (Set.range fun i => (vv i, vv (i + 1))) := Set.mem_range.mpr ⟨p % k + 1, rfl⟩
  have hdartq : (vv (q % k), vv (q % k + 1)) ∈
      (Set.range fun i => (vv i, vv (i + 1))) := Set.mem_range.mpr ⟨q % k, rfl⟩
  have hval0 : azimInFan (vv (p % k), vv (p % k + 1))
      (Set.range fun i => {vv i, vv (i + 1)})
      = azim 0 (vv (p % k)) (vv (p % k + 1)) (vv (p % k + k - 1)) :=
    azimInFanVal_le4 (by omega) hper hinjM rfl (p % k)
  have hval1 : azimInFan (vv (p % k + 1), vv (p % k + 2))
      (Set.range fun i => {vv i, vv (i + 1)})
      = azim 0 (vv (p % k + 1)) (vv (q % k)) (vv (p % k)) := by
    have hin := azimInFanVal_le4 (by omega) hper hinjM rfl (p % k + 1)
    have hvt2 : vv (p % k + 2) = vv (q % k) := by
      rw [← periodic_mod_eq_p23 hper (p % k + 2), hpq2]
    have hvt3 : vv (p % k + 1 + k - 1) = vv (p % k) := by
      rw [show p % k + 1 + k - 1 = p % k + k from by omega, vvAddK_le4 hper (p % k)]
    rw [hin, hvt2, hvt3]
  have hvalq : azimInFan (vv (q % k), vv (q % k + 1))
      (Set.range fun i => {vv i, vv (i + 1)})
      = azim 0 (vv (q % k)) (vv (q % k + 1)) (vv (q % k + k - 1)) :=
    azimInFanVal_le4 (by omega) hper hinjM rfl (q % k)
  -- the diagonal azimuth splits at the two diag darts
  have htr : ∀ hh : (p % k) % k = (q % k) % k, p % k = q % k :=
    fun hh => (Nat.mod_eq_of_lt (Nat.mod_lt p hk0)).symm.trans
      (hh.trans (Nat.mod_eq_of_lt hq'))
  have hduws : dist (vv (q % k)) (vv (p % k)) < 4 := by
    rw [dist_comm]
    exact hduw
  have hsplitu := by
    refine splitDart_le4 hk hscs hBB hk3 hconv hper hinjM hduw
      (twoLe (p % k) (q % k) (fun hh => hd1 (htr hh)))
      (fun hh => hd1 (htr hh))
  have hsplitq := by
    refine splitDart_le4 hk hscs hBB hk3 hconv hper hinjM hduws
      (twoLe (q % k) (p % k) (fun hh => hd1 (htr hh.symm)))
      (fun hh => hd1 (htr hh.symm))
  -- slot bounds
  have hpiA : azim 0 (vv (p % k)) (vv (p % k + 1)) (vv (q % k)) ≤ Real.pi := by
    obtain ⟨-, hconv2⟩ := hconv
    have hwedge := (wedgeMem_le4 (hk3 := by omega) hper hinjM rfl
      (hz := (hconv2 (vv (p % k), vv (p % k + 1)) hdart0).2
        (Set.mem_range_self (q % k)))).2
    have hpi := (hconv2 (vv (p % k), vv (p % k + 1)) hdart0).1
    rw [hval0] at hpi
    exact le_trans hwedge hpi
  have hpiB : azim 0 (vv (p % k + 1)) (vv (q % k)) (vv (p % k)) ≤ Real.pi := by
    obtain ⟨-, hconv2⟩ := hconv
    have hpi := (hconv2 (vv (p % k + 1), vv (p % k + 2)) hdart1).1
    rw [hval1] at hpi
    exact hpi
  have hpiC : azim 0 (vv (q % k)) (vv (p % k)) (vv (p % k + 1)) ≤ Real.pi := by
    have hsplit := hsplitq
    obtain ⟨-, hconv2⟩ := hconv
    have hwedge := (wedgeMem_le4 (hk3 := by omega) hper hinjM rfl
      (hz := (hconv2 (vv (q % k), vv (q % k + 1)) hdartq).2
        (Set.mem_range_self (p % k)))).2
    have hvtq : vv (q % k + k - 1) = vv (p % k + 1) := by
      have hpredq : (q % k + k - 1) % k = (p % k + 1) % k := by
        have hstep : (q % k + k - 1 + 1) % k = (p % k + 1 + 1) % k := by
          have e1 : q % k + k - 1 + 1 = q % k + k := by omega
          have e2 : (q % k + k) % k = q % k := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hq']
          have e3 : (p % k + 1 + 1) % k = (p % k + 2) % k := rfl
          rw [e1, e2, e3, hpq2]
        exact vvModPred_le4 hk0 hstep
      rw [← periodic_mod_eq_p23 hper (q % k + k - 1), hpredq,
        periodic_mod_eq_p23 hper (p % k + 1)]
    rw [hvtq] at hsplit
    have hge : (0:ℝ) ≤ azim 0 (vv (q % k)) (vv (q % k + 1)) (vv (p % k)) :=
      azim_nonneg _ _ _ _
    have hL : azim 0 (vv (q % k)) (vv (q % k + 1)) (vv (q % k + k - 1)) ≤ Real.pi := by
      rw [← hvalq]
      exact (hconv2 (vv (q % k), vv (q % k + 1)) hdartq).1
    have hL' : azim 0 (vv (q % k)) (vv (q % k + 1)) (vv (p % k + 1)) ≤ Real.pi := by
      rw [← hvtq]
      exact hL
    linarith
  -- the dihV = azim bridges
  have hslotA : azim 0 (vv (p % k)) (vv (p % k + 1)) (vv (q % k))
      = dihV 0 (vv (p % k)) (vv (p % k + 1)) (vv (q % k)) :=
    azimEqDihv_le4 hnc01 hnc0w hpiA
  have hslotB : azim 0 (vv (p % k + 1)) (vv (q % k)) (vv (p % k))
      = dihV 0 (vv (p % k + 1)) (vv (q % k)) (vv (p % k)) :=
    azimEqDihv_le4 hnc1w (fun hh => hnc01 (coll3_swap_le4 hh)) hpiB
  have hslotC : azim 0 (vv (q % k)) (vv (p % k)) (vv (p % k + 1))
      = dihV 0 (vv (q % k)) (vv (p % k)) (vv (p % k + 1)) :=
    azimEqDihv_le4 (fun hh => hnc0w (coll3_swap_le4 hh))
      (fun hh => hnc1w (coll3_swap_le4 hh)) hpiC
  -- the window sum in azimuth form
  have hwper : Periodic (fun i => vv (i % 3 + p % k)) 3 := perWin_le4 (by norm_num) hper
  have hwinj : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ j →
      vv (i % 3 + p % k) ≠ vv (j % 3 + p % k) := by
    intro i j hi hj hne he
    exact hne (injWin_le4 hk0 (by norm_num) (by omega) hper hinjM hi hj he)
  have hvalw0 : rhoFun (norm (vv (0 % 3 + p % k))) *
      azimInFan (vv (0 % 3 + p % k), vv ((0 + 1) % 3 + p % k)) E'
      = rhoFun (norm (vv (p % k))) * azim 0 (vv (p % k)) (vv (p % k + 1)) (vv (q % k)) := by
    have hin := azimInFanVal_le4 (by norm_num) hwper hwinj hE' 0
    have hw0 : vv (0 % 3 + p % k) = vv (p % k) := by
      rw [show (0:ℕ) % 3 = 0 from rfl, Nat.zero_add]
    have hwt1 : vv ((0 + 1) % 3 + p % k) = vv (p % k + 1) := by
      rw [show (0:ℕ) + 1 = 1 from rfl, Nat.add_comm]
    have hwt2 : vv ((0 + 3 - 1) % 3 + p % k) = vv (q % k) := by
      rw [show (0 + 3 - 1) % 3 = 2 from rfl]
      exact hw2
    rw [hin, hw0, hwt1, hwt2]
  have hvalw1 : rhoFun (norm (vv (1 % 3 + p % k))) *
      azimInFan (vv (1 % 3 + p % k), vv ((1 + 1) % 3 + p % k)) E'
      = rhoFun (norm (vv (p % k + 1))) * azim 0 (vv (p % k + 1)) (vv (q % k)) (vv (p % k)) := by
    have hin := azimInFanVal_le4 (by norm_num) hwper hwinj hE' 1
    have hwt1 : vv ((1 + 1) % 3 + p % k) = vv (q % k) := by
      rw [show (1 + 1) % 3 = 2 from rfl]
      exact hw2
    have hwt2 : vv ((1 + 3 - 1) % 3 + p % k) = vv (p % k) := by
      rw [show (1 + 3 - 1) % 3 = 0 from rfl]
      exact hw3
    rw [hin, hw1, hwt1, hwt2]
  have hvalw2 : rhoFun (norm (vv (2 % 3 + p % k))) *
      azimInFan (vv (2 % 3 + p % k), vv ((2 + 1) % 3 + p % k)) E'
      = rhoFun (norm (vv (q % k))) * azim 0 (vv (q % k)) (vv (p % k)) (vv (p % k + 1)) := by
    have hin := azimInFanVal_le4 (by norm_num) hwper hwinj hE' 2
    have hwt1 : vv ((2 + 1) % 3 + p % k) = vv (p % k) := by
      rw [show (2 + 1) % 3 = 0 from rfl]
      exact hw3
    have hwt2 : vv ((2 + 3 - 1) % 3 + p % k) = vv (p % k + 1) := by
      rw [show (2 + 3 - 1) % 3 = 1 from rfl]
      exact hw4
    rw [hin, hw2, hwt1, hwt2]
  have hsum : ∑ i ∈ Finset.range 3, rhoFun (norm (vv (i % 3 + p % k))) *
        azimInFan (vv (i % 3 + p % k), vv ((i + 1) % 3 + p % k)) E'
      = rhoFun (norm (vv (p % k))) * azim 0 (vv (p % k)) (vv (p % k + 1)) (vv (q % k))
        + rhoFun (norm (vv (p % k + 1))) * azim 0 (vv (p % k + 1)) (vv (q % k)) (vv (p % k))
        + rhoFun (norm (vv (q % k))) * azim 0 (vv (q % k)) (vv (p % k)) (vv (p % k + 1)) := by
    rw [SUM_NUMSEG2_p35]
    rw [hvalw0, hvalw1, hvalw2]
  -- final assembly: tau3 unfold + the three bridges
  rw [hw1, hw2, SUM_NUMSEG2_p35, hvalw0, hvalw1, hvalw2, tau3,
    hslotA, hslotB, hslotC, rho_rho_fun, rho_rho_fun, rho_rho_fun]

private theorem winSum_le4 (vv : ℕ → V3) (G : ℕ → ℝ) (k a b k' : ℕ)
    (E' : Set (Set V3))
    (hk0 : 0 < k) (hk2 : 2 ≤ k) (ha : a < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hk'3 : 3 ≤ k') (hk'v : k' = (b + 1 + (k - a)) % k)
    (hb : b < k)
    (hE' : Set.range (fun i => ({vv (i % k' + a), vv ((i + 1) % k' + a)} : Set V3)) = E')
    (hGper : Periodic G k)
    (hGdef : ∀ i, G i = rhoFun (norm (vv i)) * azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1))) :
    (∑ i ∈ Finset.range k',
        rhoFun (norm (vv (i % k' + a))) *
          azimInFan (vv (i % k' + a), vv ((i + 1) % k' + a)) E')
      = rhoFun (norm (vv a)) * azim 0 (vv a) (vv (a + 1)) (vv b)
        + (∑ t ∈ Finset.range (k' - 2), G (a + 1 + t)
          + rhoFun (norm (vv b)) * azim 0 (vv b) (vv a) (vv (b + k - 1))) := by
  have hk'0 : 0 < k' := lt_of_le_of_lt (by norm_num) hk'3
  have hp' : Periodic (fun i => vv (i % k' + a)) k' := by
    intro i
    show vv ((i + k') % k' + a) = vv (i % k' + a)
    rw [Nat.add_mod_right]
  -- the window size is one of the two arc lengths
  have hcaseA : a < b → k' = b + 1 - a := by
    intro hlt
    have hdegen : ¬(a = 0 ∧ b = k - 1) := by
      rintro ⟨ha0, hb1⟩
      rw [ha0, hb1] at hk'v
      rw [show k - 1 + 1 + (k - 0) = k + k from by omega, Nat.add_mod_right,
        Nat.mod_self] at hk'v
      omega
    have hv : b + 1 + (k - a) = (b + 1 - a) + k := by omega
    rw [hk'v, hv, Nat.add_mod_right]
    refine Nat.mod_eq_of_lt ?_
    rcases Nat.lt_or_ge (b + 1 - a) k with hlt2 | hge2
    · exact hlt2
    · exact absurd (by omega : a = 0 ∧ b = k - 1) hdegen
  have hcaseB : ¬(b ≤ a ∧ a ≤ b + 1) := by
    rintro ⟨h1, h2⟩
    have hv : b + 1 + (k - a) = k ∨ b + 1 + (k - a) = k + 1 := by omega
    rcases hv with hv | hv
    · rw [hv] at hk'v
      rw [Nat.mod_self] at hk'v
      omega
    · rw [hv, show k + 1 = 1 + k from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (1:ℕ) < k)] at hk'v
      omega
  have hcaseC : b + 2 ≤ a → k' = k + b + 1 - a := by
    intro hbig
    have hvlt : b + 1 + (k - a) < k := by omega
    rw [hk'v, Nat.mod_eq_of_lt hvlt]
    omega
  have hk'c : k' = b + 1 - a ∨ k' = k + b + 1 - a := by
    rcases Nat.lt_or_ge a b with hlt | hge
    · exact Or.inl (hcaseA hlt)
    · rcases Nat.lt_or_ge b (a - 1) with h2 | h2
      · exact Or.inr (hcaseC (by omega))
      · have h3 : a ≤ b + 1 := by omega
        exact absurd ⟨hge, h3⟩ hcaseB
  have hndegen : ¬(k' = b + 1 - a ∧ a = 0 ∧ b = k - 1) := by
    have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le b) hb
    have hmodlt := Nat.mod_lt (b + 1 + (k - a)) hkpos
    rintro ⟨h1, ha0, hb1⟩
    omega
  have hk'k : k' < k := by
    rcases hk'c with h | h
    · by_contra hge
      exact hndegen ⟨h, by omega, by omega⟩
    · omega
  have hinj' : ∀ i j : ℕ, i < k' → j < k' → i ≠ j →
      vv (i % k' + a) ≠ vv (j % k' + a) := by
    intro i j hi hj hne he
    refine hne ?_
    have hmod : (i % k' + a) % k = (j % k' + a) % k := vvModEq_le4 hk0 hper hinj he
    have h1 : i % k' % k = j % k' % k := modAddCancel_le4 hmod
    have hik : i % k' < k' := Nat.mod_lt i hk'0
    have hjk : j % k' < k' := Nat.mod_lt j hk'0
    have e1 : i % k' % k = i % k' := Nat.mod_eq_of_lt (lt_of_lt_of_le hik (Nat.le_of_lt hk'k))
    have e2 : j % k' % k = j % k' := Nat.mod_eq_of_lt (lt_of_lt_of_le hjk (Nat.le_of_lt hk'k))
    rw [e1, e2, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
    exact h1
  have hpk : ∀ i : ℕ, vv ((i + k) % k) = vv i := by
    intro i
    rw [Nat.add_mod_right]
    exact periodic_mod_eq_p23 hper i
  have hpk2 : ∀ i : ℕ, vv (i + k) = vv i := fun i =>
    (periodic_mod_eq_p23 hper (i + k)).symm.trans (hpk i)
  -- the two residue transports
  have t1 : vv (a + k' - 1) = vv b := by
    rcases hk'c with hk'c | hk'c
    · rw [hk'c, show a + (b + 1 - a) - 1 = b from by omega]
    · rw [hk'c, show a + (k + b + 1 - a) - 1 = b + k from by omega, hpk2 b]
  have t3 : vv (a + k' - 2) = vv (b + k - 1) := by
    rcases hk'c with hk'c | hk'c
    · rw [hk'c, show a + (b + 1 - a) - 2 = b - 1 from by omega,
        show b + k - 1 = b - 1 + k from by omega, hpk2 (b - 1)]
    · rw [hk'c, show a + (k + b + 1 - a) - 2 = b + k - 1 from by omega]
  -- index reductions inside the window
  have hred1 : ∀ t : ℕ, t < k' - 2 → (1 + t) % k' = 1 + t := fun t ht =>
    Nat.mod_eq_of_lt (by omega)
  have hred2 : ∀ t : ℕ, t < k' - 2 → (1 + t + 1) % k' = 2 + t := fun t ht => by
    rw [show 1 + t + 1 = 2 + t from by ring]
    exact Nat.mod_eq_of_lt (by omega)
  have hred3 : ∀ t : ℕ, t < k' - 2 → t % k' = t := fun t ht =>
    Nat.mod_eq_of_lt (by omega)
  have hred4 : ∀ t : ℕ, t < k' - 2 → (1 + t + k' - 1) % k' = t := by
    intro t ht
    rw [show 1 + t + k' - 1 = t + k' from by omega, Nat.add_mod_right]
    exact hred3 t ht
  set f : ℕ → ℝ := fun i => rhoFun (norm (vv (i % k' + a))) *
    azimInFan (vv (i % k' + a), vv ((i + 1) % k' + a)) E' with hfdef
  have peel : ∀ (g : ℕ → ℝ) (m : ℕ), 2 ≤ m →
      ∑ i ∈ Finset.range m, g i = g 0 + (∑ i ∈ Finset.range (m - 2), g (1 + i) + g (m - 1)) := by
    intro g m hm2
    have e1 : m = 1 + (m - 1) := by omega
    conv_lhs => rw [e1]
    rw [Finset.sum_range_add, Finset.sum_range_one]
    have e2 : m - 1 = (m - 2) + 1 := by omega
    rw [e2, Finset.sum_range_succ]
    try rw [show 1 + (m - 2) = m - 1 from by omega]
    try rw [show m - 2 + 1 = m - 1 from by omega]
  have hf0 : f 0 = rhoFun (norm (vv a)) * azim 0 (vv a) (vv (a + 1)) (vv b) := by
    show rhoFun (norm (vv (0 % k' + a))) *
        azimInFan (vv (0 % k' + a), vv ((0 + 1) % k' + a)) E'
      = rhoFun (norm (vv a)) * azim 0 (vv a) (vv (a + 1)) (vv b)
    rw [azimInFanVal_le4 hk'3 hp' hinj' hE' 0]
    simp only [Nat.zero_mod, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (show (1:ℕ) < k' by omega),
      Nat.mod_eq_of_lt (show k' - 1 < k' by omega),
      Nat.add_comm 1 a, Nat.add_comm (k' - 1) a,
      show a + (k' - 1) = a + k' - 1 from by omega, t1]
  have hfl : f (k' - 1) = rhoFun (norm (vv b)) * azim 0 (vv b) (vv a) (vv (b + k - 1)) := by
    show rhoFun (norm (vv ((k' - 1) % k' + a))) *
        azimInFan (vv ((k' - 1) % k' + a), vv ((k' - 1 + 1) % k' + a)) E'
      = rhoFun (norm (vv b)) * azim 0 (vv b) (vv a) (vv (b + k - 1))
    rw [azimInFanVal_le4 hk'3 hp' hinj' hE' (k' - 1),
      show (k' - 1) % k' = k' - 1 from Nat.mod_eq_of_lt (by omega),
      show (k' - 1 + 1) % k' = 0 from by rw [show k' - 1 + 1 = k' from by omega, Nat.mod_self],
      Nat.zero_add,
      show (k' - 1 + k' - 1) % k' = k' - 2 from by
        rw [show k' - 1 + k' - 1 = (k' - 2) + k' from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)],
      Nat.add_comm (k' - 1) a, show a + (k' - 1) = a + k' - 1 from by omega, t1,
      Nat.add_comm (k' - 2) a, show a + (k' - 2) = a + k' - 2 from by omega, t3]
  have hfi : ∀ t : ℕ, t < k' - 2 → f (1 + t) = G (a + 1 + t) := by
    intro t ht
    show rhoFun (norm (vv ((1 + t) % k' + a))) *
        azimInFan (vv ((1 + t) % k' + a), vv ((1 + t + 1) % k' + a)) E'
      = G (a + 1 + t)
    rw [azimInFanVal_le4 hk'3 hp' hinj' hE' (1 + t), hred1 t ht, hred2 t ht, hred4 t ht,
      hGdef (a + 1 + t),
      show 1 + t + a = a + 1 + t from by ring,
      show 2 + t + a = a + 1 + t + 1 from by omega,
      show a + 1 + t + k - 1 = a + t + k from by omega, vvAddK_le4 hper (a + t),
      Nat.add_comm t a]
  have hint : ∑ i ∈ Finset.range (k' - 2), f (1 + i)
      = ∑ i ∈ Finset.range (k' - 2), G (a + 1 + i) :=
    Finset.sum_congr rfl fun t ht => hfi t (Finset.mem_range.mp ht)
  rw [peel f k' (by omega), hf0, hfl, hint]

/-- The final assembly: `tausplit_le4`.  The two giants are this with the
branch flag `hj` dropped (it is not consumed). -/
private theorem tausplit_le4 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (vv vv' vv'' : ℕ → V3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hd : s.d ≤ d' + d'') :
    taustarV39 s' vv' + taustarV39 s'' vv'' ≤ taustarV39 s vv := by
  subst hvv'
  subst hvv''
  have hsl0 := hsl
  simp only [isScsSliceV39] at hsl
  obtain ⟨hpair, hd1, hd2, hds, hbm, hk4, hear⟩ := hsl
  -- master facts
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk3s : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have hdiag0 := hdiag
  obtain ⟨hdiagA, hdiagB, hdiagC⟩ := hdiag0
  have hBB : BBsV39 s vv := hMM.1.1.1
  have hper : Periodic vv s.k := hBB.2.1
  have hdiag1 : ¬(p % s.k = q % s.k) := hdiagA
  have hdiag2 : ¬((p + 1) % s.k = q % s.k) := hdiagB
  have hdiag3 : ¬(p % s.k = (q + 1) % s.k) := hdiagC
  have hinjM : ∀ i j, i < s.k → j < s.k → i ≠ j → vv i ≠ vv j := fun i j hi hj hne he =>
    vvInjAux_p35 s vv hscs hBB i j hi hj hne he
  have hconv : ConvexLocalFan (Set.range vv)
      (Set.range fun i => ({vv i, vv (i + 1)} : Set V3))
      (Set.range fun i => (vv i, vv (i + 1))) := by
    rcases hBB.2.2.2 with hle | hfan
    · exact absurd hle (by omega)
    · exact hfan
  have hp'k : p % s.k < s.k := Nat.mod_lt _ hk0
  have hq'k : q % s.k < s.k := Nat.mod_lt _ hk0
  set E : Set (Set V3) := Set.range fun i => ({vv i, vv (i + 1)} : Set V3) with hEdef
  set FF : Set (V3 × V3) := Set.range fun i => (vv i, vv (i + 1)) with hFFdef
  set G : ℕ → ℝ := fun i => rhoFun (norm (vv i)) * azim 0 (vv i) (vv (i + 1))
    (vv (i + s.k - 1)) with hGdef
  have hGdefi : ∀ i, G i = rhoFun (norm (vv i)) * azim 0 (vv i) (vv (i + 1))
      (vv (i + s.k - 1)) := fun i => by rw [hGdef]
  have hGper : Periodic G s.k := by
    intro i
    show rhoFun (norm (vv (i + s.k))) * azim 0 (vv (i + s.k)) (vv (i + s.k + 1))
        (vv (i + s.k + s.k - 1))
      = rhoFun (norm (vv i)) * azim 0 (vv i) (vv (i + 1)) (vv (i + s.k - 1))
    rw [show i + s.k + s.k - 1 = i + s.k - 1 + s.k from by omega,
      vvAddK_le4 hper (i + s.k - 1),
      show i + s.k + 1 = i + 1 + s.k from by omega, vvAddK_le4 hper (i + 1),
      vvAddK_le4 hper i]
  -- window sizes and residue normalizations
  have hsk' : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by rw [← hs']; simp only [scsHalfSliceV39]
  have hsk'' : s''.k = (p + 1 + (s.k - q % s.k)) % s.k := by
    rw [← hs'']; simp only [scsHalfSliceV39]
  have e1' : (q % s.k + 1 + (s.k - p % s.k)) % s.k = (q + 1 + (s.k - p % s.k)) % s.k := by
    have hL : (q % s.k + (1 + (s.k - p % s.k))) % s.k
        = (q % s.k % s.k + (1 + (s.k - p % s.k)) % s.k) % s.k := Nat.add_mod _ _ _
    have hR : (q + (1 + (s.k - p % s.k))) % s.k
        = (q % s.k + (1 + (s.k - p % s.k)) % s.k) % s.k := Nat.add_mod _ _ _
    rw [Nat.add_assoc, Nat.add_assoc, hL, hR, Nat.mod_mod]
  have e2' : (p % s.k + 1 + (s.k - q % s.k)) % s.k = (p + 1 + (s.k - q % s.k)) % s.k := by
    have hL : (p % s.k + (1 + (s.k - q % s.k))) % s.k
        = (p % s.k % s.k + (1 + (s.k - q % s.k)) % s.k) % s.k := Nat.add_mod _ _ _
    have hR : (p + (1 + (s.k - q % s.k))) % s.k
        = (p % s.k + (1 + (s.k - q % s.k)) % s.k) % s.k := Nat.add_mod _ _ _
    rw [Nat.add_assoc, Nat.add_assoc, hL, hR, Nat.mod_mod]
  have hsk'q : s'.k = (q % s.k + 1 + (s.k - p % s.k)) % s.k := by rw [hsk', ← e1']
  have hsk''q : s''.k = (p % s.k + 1 + (s.k - q % s.k)) % s.k := by rw [hsk'', ← e2']
  have hge' := SCS_K_PRIME_LE_GE_p35 s p q d' mkj hscs hdiag s' hs'.symm
  have hge'' := SCS_K_PRIME_LE_GE_p35 s q p d'' mkj hscs
    (⟨fun h => hdiag.1 h.symm, fun h => hdiag.2.2 h.symm, fun h => hdiag.2.1 h.symm⟩ :
      scsDiag s.k q p) s'' hs''.symm
  have hk'0 : 0 < s'.k := lt_of_le_of_lt (by norm_num) hge'.1
  have hk'k : s'.k < s.k := hge'.2.2
  have hk''0 : 0 < s''.k := lt_of_le_of_lt (by norm_num) hge''.1
  have hk''k : s''.k < s.k := hge''.2.2
  have hsumkk : s'.k + s''.k = s.k + 2 := by
    have hk6 : s.k ≤ 6 := hscs.2.2.1
    rcases (by omega : s.k = 4 ∨ s.k = 5 ∨ s.k = 6) with hk | hk | hk
    · rw [hk] at hdiagA hdiagB hdiagC hsk'q hsk''q ⊢
      have e1 : (p + 1) % 4 = (p % 4 + 1) % 4 := by simp [Nat.add_mod]
      have e2 : (q + 1) % 4 = (q % 4 + 1) % 4 := by simp [Nat.add_mod]
      rw [e1] at hdiagB
      rw [e2] at hdiagC
      have hb1 : p % 4 < 4 := Nat.mod_lt _ (by omega)
      have hb2 : q % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases p % 4 <;> interval_cases q % 4 <;> omega
    · rw [hk] at hdiagA hdiagB hdiagC hsk'q hsk''q ⊢
      have e1 : (p + 1) % 5 = (p % 5 + 1) % 5 := by simp [Nat.add_mod]
      have e2 : (q + 1) % 5 = (q % 5 + 1) % 5 := by simp [Nat.add_mod]
      rw [e1] at hdiagB
      rw [e2] at hdiagC
      have hb1 : p % 5 < 5 := Nat.mod_lt _ (by omega)
      have hb2 : q % 5 < 5 := Nat.mod_lt _ (by omega)
      interval_cases p % 5 <;> interval_cases q % 5 <;> omega
    · rw [hk] at hdiagA hdiagB hdiagC hsk'q hsk''q ⊢
      have e1 : (p + 1) % 6 = (p % 6 + 1) % 6 := by simp [Nat.add_mod]
      have e2 : (q + 1) % 6 = (q % 6 + 1) % 6 := by simp [Nat.add_mod]
      rw [e1] at hdiagB
      rw [e2] at hdiagC
      have hb1 : p % 6 < 6 := Nat.mod_lt _ (by omega)
      have hb2 : q % 6 < 6 := Nat.mod_lt _ (by omega)
      interval_cases p % 6 <;> interval_cases q % 6 <;> omega
  have hcast : (Real.pi + sol0) * ((s'.k - 2 : ℕ) : ℝ)
      + (Real.pi + sol0) * ((s''.k - 2 : ℕ) : ℝ)
      = (Real.pi + sol0) * ((s.k - 2 : ℕ) : ℝ) := by
    have hn2 : s'.k - 2 + (s''.k - 2) = s.k - 2 := by omega
    rw [← mul_add, ← Nat.cast_add, hn2]
  -- window periodicity / injectivity / edge-dart sets
  have hper' : Periodic (fun i => vv (i % s'.k + p % s.k)) s'.k := perWin_le4 hk'0 hper
  have hinj' : ∀ i j : ℕ, i < s'.k → j < s'.k → i ≠ j →
      vv (i % s'.k + p % s.k) ≠ vv (j % s'.k + p % s.k) := fun i j hi hj hne he =>
    hne (injWin_le4 hk0 hk'0 hk'k hper hinjM hi hj he)
  have hper'' : Periodic (fun i => vv (i % s''.k + q % s.k)) s''.k := perWin_le4 hk''0 hper
  have hinj'' : ∀ i j : ℕ, i < s''.k → j < s''.k → i ≠ j →
      vv (i % s''.k + q % s.k) ≠ vv (j % s''.k + q % s.k) := fun i j hi hj hne he =>
    hne (injWin_le4 hk0 hk''0 hk''k hper hinjM hi hj he)
  set E' : Set (Set V3) := Set.range fun i =>
    ({vv (i % s'.k + p % s.k), vv ((i + 1) % s'.k + p % s.k)} : Set V3) with hE'def
  set FF' : Set (V3 × V3) := Set.range fun i =>
    (vv (i % s'.k + p % s.k), vv ((i + 1) % s'.k + p % s.k)) with hFF'def
  set E'' : Set (Set V3) := Set.range fun i =>
    ({vv (i % s''.k + q % s.k), vv ((i + 1) % s''.k + q % s.k)} : Set V3) with hE''def
  set FF'' : Set (V3 × V3) := Set.range fun i =>
    (vv (i % s''.k + q % s.k), vv ((i + 1) % s''.k + q % s.k)) with hFF''def
  -- the k' = 3 slot transports (slots3)
  have hslot' : s'.k = 3 → tau3 (vv (0 % s'.k + p % s.k)) (vv (1 % s'.k + p % s.k))
      (vv (2 % s'.k + p % s.k))
      = ∑ i ∈ Finset.range s'.k, rhoFun (norm (vv (i % s'.k + p % s.k))) *
          azimInFan (vv (i % s'.k + p % s.k), vv ((i + 1) % s'.k + p % s.k)) E'
        - (Real.pi + sol0) := by
    intro hk'3
    have hpq2 : (p % s.k + 2) % s.k = q % s.k := by
      have hk3' : (q % s.k + 1 + (s.k - p % s.k)) % s.k = 3 := by rw [← hsk'q, hk'3]
      rcases Nat.lt_or_ge (q % s.k + 1) (p % s.k) with hlt | hge
      · have hvlt : q % s.k + 1 + (s.k - p % s.k) < s.k := by omega
        rw [Nat.mod_eq_of_lt hvlt] at hk3'
        rw [show p % s.k + 2 = q % s.k + s.k from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hq'k]
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt
        · rw [show q % s.k + 1 + (s.k - p % s.k) = s.k from by omega, Nat.mod_self] at hk3'
          omega
        · have hv2 : q % s.k + 1 + (s.k - p % s.k)
              = (q % s.k + 1 - p % s.k) + s.k := by omega
          rw [hv2, Nat.add_mod_right] at hk3'
          rcases (by omega :
              q % s.k + 1 - p % s.k < s.k ∨ q % s.k + 1 - p % s.k = s.k) with hc | hc
          · rw [Nat.mod_eq_of_lt hc] at hk3'
            rw [show p % s.k + 2 = q % s.k from by omega,
              Nat.mod_eq_of_lt hq'k]
          · rw [hc, Nat.mod_self] at hk3'
            omega
    rw [hk'3, Nat.zero_mod, Nat.zero_add]
    refine slots3_le4 rfl hscs hBB hk3s hconv hper hinjM hMM hbm hdiag1 hdiag2 hpq2 E' ?_
    rw [hE'def]
    rw [hk'3]
  have hslot'' : s''.k = 3 → tau3 (vv (0 % s''.k + q % s.k)) (vv (1 % s''.k + q % s.k))
      (vv (2 % s''.k + q % s.k))
      = ∑ i ∈ Finset.range s''.k, rhoFun (norm (vv (i % s''.k + q % s.k))) *
          azimInFan (vv (i % s''.k + q % s.k), vv ((i + 1) % s''.k + q % s.k)) E''
        - (Real.pi + sol0) := by
    intro hk''3
    have hpq2 : (q % s.k + 2) % s.k = p % s.k := by
      have hk3'' : (p % s.k + 1 + (s.k - q % s.k)) % s.k = 3 := by rw [← hsk''q, hk''3]
      rcases Nat.lt_or_ge (p % s.k + 1) (q % s.k) with hlt | hge
      · have hvlt : p % s.k + 1 + (s.k - q % s.k) < s.k := by omega
        rw [Nat.mod_eq_of_lt hvlt] at hk3''
        rw [show q % s.k + 2 = p % s.k + s.k from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hp'k]
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt
        · rw [show p % s.k + 1 + (s.k - q % s.k) = s.k from by omega, Nat.mod_self] at hk3''
          omega
        · have hv2 : p % s.k + 1 + (s.k - q % s.k)
              = (p % s.k + 1 - q % s.k) + s.k := by omega
          rw [hv2, Nat.add_mod_right] at hk3''
          rcases (by omega :
              p % s.k + 1 - q % s.k < s.k ∨ p % s.k + 1 - q % s.k = s.k) with hc | hc
          · rw [Nat.mod_eq_of_lt hc] at hk3''
            rw [show q % s.k + 2 = p % s.k from by omega,
              Nat.mod_eq_of_lt hp'k]
          · rw [hc, Nat.mod_self] at hk3''
            omega
    have hsyml : s.bm q p = s.bm p q := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsym, -, -, -, -, -, -, -, -⟩ := hscs
      exact (hsym q p).2.2.1
    rw [hk''3, Nat.zero_mod, Nat.zero_add]
    refine slots3_le4 rfl hscs hBB hk3s hconv hper hinjM hMM (by rw [hsyml]; exact hbm)
      (fun h => hdiag1 h.symm) (fun h => hdiag3 h.symm) hpq2 E'' ?_
    rw [hE''def]
    rw [hk''3]
  -- the three halfTau instances
  have hm : taustarV39 s vv
      = ∑ i ∈ Finset.range s.k, rhoFun (norm (vv i)) * azimInFan (vv i, vv (i + 1)) E
        - (Real.pi + sol0) * ((s.k - 2 : ℕ) : ℝ) - dsvV39 s vv :=
    halfTau_le4 vv s.k E FF s rfl (le_of_lt hk3s) hper hinjM rfl rfl
      (fun h3 => absurd h3 (by omega))
  have hmsum : ∑ i ∈ Finset.range s.k, rhoFun (norm (vv i)) * azimInFan (vv i, vv (i + 1)) E
      = ∑ i ∈ Finset.range s.k, G i :=
    Finset.sum_congr rfl fun i _ => by
      rw [azimInFanVal_le4 (le_of_lt hk3s) hper hinjM rfl i]
  have hm' : taustarV39 s' (fun i => vv (i % s'.k + p % s.k))
      = ∑ i ∈ Finset.range s'.k, rhoFun (norm (vv (i % s'.k + p % s.k))) *
          azimInFan (vv (i % s'.k + p % s.k), vv ((i + 1) % s'.k + p % s.k)) E'
        - (Real.pi + sol0) * ((s'.k - 2 : ℕ) : ℝ)
        - dsvV39 s' (fun i => vv (i % s'.k + p % s.k)) :=
    halfTau_le4 (fun i => vv (i % s'.k + p % s.k)) s'.k E' FF' s' rfl hge'.1 hper' hinj'
      rfl rfl hslot'
  have hm'' : taustarV39 s'' (fun i => vv (i % s''.k + q % s.k))
      = ∑ i ∈ Finset.range s''.k, rhoFun (norm (vv (i % s''.k + q % s.k))) *
          azimInFan (vv (i % s''.k + q % s.k), vv ((i + 1) % s''.k + q % s.k)) E''
        - (Real.pi + sol0) * ((s''.k - 2 : ℕ) : ℝ)
        - dsvV39 s'' (fun i => vv (i % s''.k + q % s.k)) :=
    halfTau_le4 (fun i => vv (i % s''.k + q % s.k)) s''.k E'' FF'' s'' rfl hge''.1 hper''
      hinj'' rfl rfl hslot''
  -- the two diagonal corner splits
  have hduw4 : dist (vv (p % s.k)) (vv (q % s.k)) < 4 := distDiag4_le4 rfl hscs hMM hk0 hbm
  have h2pq : 2 ≤ dist (vv (p % s.k)) (vv (q % s.k)) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdiag2, -, -, -, -, -⟩ := hscs
    have h1 : (2 : ℝ) ≤ s.a (p % s.k) (q % s.k) :=
      hdiag2 (p % s.k) (q % s.k) ⟨hp'k, hq'k, fun h => hdiag1 h⟩
    have h2 := (hBB.2.2.1 (p % s.k) (q % s.k)).1
    exact h1.trans h2
  have hne2 : ¬((p % s.k) % s.k = (q % s.k) % s.k) := by
    intro h
    refine hdiag.1 ?_
    rwa [Nat.mod_eq_of_lt hp'k, Nat.mod_eq_of_lt hq'k] at h
  have hspl_p := splitDart_le4 rfl hscs hBB hk3s hconv hper hinjM hduw4 h2pq hne2
  have hduw4' : dist (vv (q % s.k)) (vv (p % s.k)) < 4 := by rw [dist_comm]; exact hduw4
  have h2qp : 2 ≤ dist (vv (q % s.k)) (vv (p % s.k)) := by rw [dist_comm]; exact h2pq
  have hne2' : ¬((q % s.k) % s.k = (p % s.k) % s.k) := by
    intro h
    refine hdiag1 ?_
    rw [Nat.mod_eq_of_lt hp'k, Nat.mod_eq_of_lt hq'k] at h
    exact h.symm
  have hspl_q := splitDart_le4 rfl hscs hBB hk3s hconv hper hinjM hduw4' h2qp hne2'
  have hGa' : G (p % s.k)
      = rhoFun (norm (vv (p % s.k))) * azim 0 (vv (p % s.k)) (vv (p % s.k + 1)) (vv (q % s.k))
        + rhoFun (norm (vv (p % s.k))) * azim 0 (vv (p % s.k)) (vv (q % s.k))
          (vv (p % s.k + s.k - 1)) := by
    rw [hGdefi (p % s.k), hspl_p, mul_add]
  have hGb' : G (q % s.k)
      = rhoFun (norm (vv (q % s.k))) * azim 0 (vv (q % s.k)) (vv (q % s.k + 1)) (vv (p % s.k))
        + rhoFun (norm (vv (q % s.k))) * azim 0 (vv (q % s.k)) (vv (p % s.k))
          (vv (q % s.k + s.k - 1)) := by
    rw [hGdefi (q % s.k), hspl_q, mul_add]
  -- the window azimuth-sum identities
  have hw' := winSum_le4 vv G s.k (p % s.k) (q % s.k) s'.k E' hk0 (by omega) hp'k hper
    hinjM hge'.1 (by rw [hsk', ← e1']) hq'k (by rw [hE'def]) hGper hGdefi
  have hw'' := winSum_le4 vv G s.k (q % s.k) (p % s.k) s''.k E'' hk0 (by omega) hq'k hper
    hinjM hge''.1 (by rw [hsk'', ← e2']) hp'k (by rw [hE''def]) hGper hGdefi
  -- dsv superadditivity and the metric bookkeeping
  have hq2 := QKNVMLB2_p35 s s' s'' p q d' d'' mkj vv (fun i => vv (i % s'.k + p % s.k))
    (fun i => vv (i % s''.k + q % s.k)) hs' hs'' rfl rfl hMM hscs hdiag hsl0 hd
  have hS' : (∑ i ∈ Finset.range s'.k, rhoFun (norm (vv (i % s'.k + p % s.k))) *
        azimInFan (vv (i % s'.k + p % s.k), vv ((i + 1) % s'.k + p % s.k)) E')
      + (∑ i ∈ Finset.range s''.k, rhoFun (norm (vv (i % s''.k + q % s.k))) *
        azimInFan (vv (i % s''.k + q % s.k), vv ((i + 1) % s''.k + q % s.k)) E'')
      = ∑ i ∈ Finset.range s.k, G i := by
    have peelG : ∀ (c m : ℕ), 2 ≤ m →
        ∑ i ∈ Finset.range m, G (c + i)
          = G c + (∑ i ∈ Finset.range (m - 2), G (c + 1 + i) + G (c + (m - 1))) := by
      intro c m hm2
      have e1 : m = 1 + (m - 1) := by omega
      conv_lhs => rw [e1]
      rw [Finset.sum_range_add, Finset.sum_range_one, Nat.add_zero]
      have e2 : m - 1 = (m - 2) + 1 := by omega
      rw [e2, Finset.sum_range_succ, show 1 + (m - 2) = m - 1 from by omega, Nat.add_zero]
      rw [show m - 2 + 1 = m - 1 from by omega,
        Finset.sum_congr rfl fun x _ =>
          (by rw [← Nat.add_assoc] : G (c + (1 + x)) = G (c + 1 + x))]
    rcases Nat.lt_or_ge (p % s.k) (q % s.k) with hlt | hge
    · -- p-window is the short arc: k' = q' + 1 - p', k'' = p' + 1 + (s.k - q')
      have hv : q % s.k + 1 + (s.k - p % s.k) = (q % s.k + 1 - p % s.k) + s.k := by omega
      have hk'c : s'.k = q % s.k + 1 - p % s.k := by
        have h5 : s'.k = (q % s.k + 1 - p % s.k) % s.k := by
          rw [hsk', ← e1', hv, Nat.add_mod_right]
        have hdegen1 : ¬(p % s.k = 0 ∧ q % s.k = s.k - 1) := by
          rintro ⟨h1, h2⟩
          have hq1 : (q % s.k + 1) % s.k = (q + 1) % s.k := Nat.mod_add_mod q s.k 1
          have h9 : (q % s.k + 1) % s.k = 0 := by
            rw [h2, show s.k - 1 + 1 = s.k from by omega, Nat.mod_self]
          refine hdiagC ?_
          rw [h1]
          exact (hq1.symm.trans h9).symm
        have h6 : (q % s.k + 1 - p % s.k) % s.k = q % s.k + 1 - p % s.k :=
          Nat.mod_eq_of_lt (by omega)
        rw [h5, h6]
      have hgap1 : p % s.k + 2 ≤ q % s.k := by omega
      have hv2 : p % s.k + 1 + (s.k - q % s.k) < s.k := by omega
      have hk''c : s''.k = s.k + p % s.k + 1 - q % s.k := by
        rw [hsk'', ← e2', Nat.mod_eq_of_lt hv2]
        omega
      have arc1 : ∑ i ∈ Finset.range s'.k, G (p % s.k + i)
          = G (p % s.k) + (∑ t ∈ Finset.range (s'.k - 2), G (p % s.k + 1 + t)
            + G (q % s.k)) := by
        rw [hk'c, peelG (p % s.k) _ (by omega),
          show p % s.k + (q % s.k + 1 - p % s.k - 1) = q % s.k from by omega]
      have arc2 : ∑ j ∈ Finset.range s''.k, G (q % s.k + j)
          = G (q % s.k) + (∑ t ∈ Finset.range (s''.k - 2), G (q % s.k + 1 + t)
            + G (p % s.k)) := by
        rw [hk''c, peelG (q % s.k) _ (by omega),
          show q % s.k + (s.k + p % s.k + 1 - q % s.k - 1) = p % s.k + s.k from by omega,
          hGper (p % s.k)]
      have hspl := sumSplit_le4 G s.k (p % s.k) (q % s.k) hk0 hGper hlt hq'k
      rw [← hk'c, ← hk''c] at hspl
      rw [hw', hw'']
      linarith
    · -- q-window is the short arc: k'' = p' + 1 - q', k' = s.k + q' + 1 - p'
      rcases Nat.lt_or_ge (p % s.k) (q % s.k + 2) with h12 | h12
      · -- p' = q' + 1 forces k' = 0, contradicting 3 ≤ k'
        have hp12 : p % s.k = q % s.k + 1 := by omega
        rw [show q % s.k + 1 + (s.k - p % s.k) = s.k from by omega,
          Nat.mod_self] at hsk'q
        exact absurd hsk'q.symm (by have hk3 := hge'.1; omega)
      · have hv : q % s.k + 1 + (s.k - p % s.k) < s.k := by omega
        have hk'c : s'.k = s.k + q % s.k + 1 - p % s.k := by
          rw [hsk', ← e1', Nat.mod_eq_of_lt hv]
          omega
        have hp20 : ¬(p % s.k = s.k - 1 ∧ q % s.k = 0) := by
          rintro ⟨h1, h2⟩
          have h3 : s''.k = (p % s.k + 1 + (s.k - q % s.k)) % s.k := hsk''q
          rw [show p % s.k + 1 + (s.k - q % s.k) = s.k + s.k from by omega,
            Nat.add_mod_right, Nat.mod_self] at h3
          omega
        have hdegen2 : ¬(q % s.k = 0 ∧ p % s.k = s.k - 1) := by
          rintro ⟨h2, h1⟩
          have hp1 : (p % s.k + 1) % s.k = 0 := by
            rw [h1, show s.k - 1 + 1 = s.k from by omega, Nat.mod_self]
          have hp1' : (p % s.k + 1) % s.k = (p + 1) % s.k := Nat.mod_add_mod p s.k 1
          refine hdiagB ?_
          rw [← hp1', hp1]
          exact h2.symm
        have hlt2k : p % s.k + 1 - q % s.k < s.k := by omega
        have hv2 : p % s.k + 1 + (s.k - q % s.k) = (p % s.k + 1 - q % s.k) + s.k := by omega
        have hk''c : s''.k = p % s.k + 1 - q % s.k := by
          rw [hsk'', ← e2', hv2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2k]
        have arc1 : ∑ j ∈ Finset.range s''.k, G (q % s.k + j)
            = G (q % s.k) + (∑ t ∈ Finset.range (s''.k - 2), G (q % s.k + 1 + t)
              + G (p % s.k)) := by
          rw [hk''c, peelG (q % s.k) _ (by omega),
            show q % s.k + (p % s.k + 1 - q % s.k - 1) = p % s.k from by omega]
        have arc2 : ∑ i ∈ Finset.range s'.k, G (p % s.k + i)
            = G (p % s.k) + (∑ t ∈ Finset.range (s'.k - 2), G (p % s.k + 1 + t)
              + G (q % s.k)) := by
          rw [hk'c, peelG (p % s.k) _ (by omega),
            show p % s.k + (s.k + q % s.k + 1 - p % s.k - 1) = q % s.k + s.k from by omega,
            hGper (q % s.k)]
        have hspl := sumSplit_le4 G s.k (q % s.k) (p % s.k) hk0 hGper
          (by omega) hp'k
        rw [← hk''c, ← hk'c] at hspl
        rw [hw', hw'']
        linarith
  -- the giants
  rw [hm', hm'', hm, hmsum]
  linarith

/-- HOL `QKNVMLB3_LE4` (QKNVMLB.hl:9215, proof ~965 ln — giant). -/
theorem QKNVMLB3_LE4_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (vv vv' vv'' : ℕ → V3)
    (hj : ¬(s.k = 4 ∧ ¬s'.J 0 (s'.k - 1)))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hd : s.d ≤ d' + d'') :
    taustarV39 s' vv' + taustarV39 s'' vv'' ≤ taustarV39 s vv := by
  exact tausplit_le4 s s' s'' p q d' d'' mkj vv vv' vv'' hs' hs'' hvv' hvv''
      hMM hscs hdiag hsl hd
  -- master inequality: tauFun additivity over QKNVMLB2_p35 + the k'/k''
  -- case tree from SCS_K_PRIME_CASE_5/6_p35 + TECOXBMv2/DIST_DIAG kit.

/-- HOL `DIAGE_VAL_P_Q` (QKNVMLB.hl:10180). -/
theorem DIAGE_VAL_P_Q_p35 (p q : ℕ) (h1 : p % 4 ≠ q % 4)
    (h2 : (p + 1) % 4 ≠ q % 4) (h3 : p % 4 ≠ (q + 1) % 4) :
    q % 4 = (p % 4 + 2) % 4 := by
  have e1 : (p + 1) % 4 = (p % 4 + 1) % 4 := by simp [Nat.add_mod]
  have e2 : (q + 1) % 4 = (q % 4 + 1) % 4 := by simp [Nat.add_mod]
  rw [e1] at h2
  rw [e2] at h3
  have hb1 : p % 4 < 4 := Nat.mod_lt _ (by omega)
  have hb2 : q % 4 < 4 := Nat.mod_lt _ (by omega)
  interval_cases p % 4 <;> interval_cases q % 4 <;> omega

/-- HOL `QKNVMLB3_Eq4` (QKNVMLB.hl:10198, proof ~470 ln — giant). -/
theorem QKNVMLB3_Eq4_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (vv vv' vv'' : ℕ → V3)
    (hj : s.k = 4 ∧ ¬s'.J 0 (s'.k - 1))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hd : s.d ≤ d' + d'') :
    taustarV39 s' vv' + taustarV39 s'' vv'' ≤ taustarV39 s vv := by
  exact tausplit_le4 s s' s'' p q d' d'' mkj vv vv' vv'' hs' hs'' hvv' hvv''
      hMM hscs hdiag hsl hd
  -- have k' = 3 (SCS_K_PRIME_CASE_4_p35), tau3-tau3 ≤ tauFun via the
  -- slice-face azimuth identity SUM_AZIM_EQ_ANGLE_EQ4_p35 + DIAGE_VAL_P_Q.

/-- HOL `QKNVMLB3` (QKNVMLB.hl:10665) — the master taustar inequality.
RULING 2026-09-21 IV: the `i % s'.k + p % s.k` convention is faithful
(QKNVMLB.hl:10667/:10669); the LA1 registry's `(i+p) % s'.k` form is the
unproved appendix.hl:1075 statement-let — see `QKNVMLB1_p35`. -/
theorem QKNVMLB3_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (vv vv' vv'' : ℕ → V3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hd : s.d ≤ d' + d'') :
    taustarV39 s' vv' + taustarV39 s'' vv'' ≤ taustarV39 s vv := by
  rcases Classical.em (s.k = 4 ∧ ¬s'.J 0 (s'.k - 1)) with h | h
  · exact QKNVMLB3_Eq4_p35 s s' s'' p q d' d'' mkj vv vv' vv'' h hs' hs'' hvv' hvv''
      hMM hscs hdiag hsl hd
  · exact QKNVMLB3_LE4_p35 s s' s'' p q d' d'' mkj vv vv' vv'' h hs' hs'' hvv' hvv''
      hMM hscs hdiag hsl hd

/-! ## lkgrqui-eq4-w3 (2026-10-28): 3-window face determinations and the
      corrected `SUM_AZIM_EQ_ANGLE_EQ4` twin.  The frozen root
      `SUM_AZIM_EQ_ANGLE_EQ4_p35` above is unprovable as stated (missing
      `IsHypE_p35` carrier; see the DISCHARGES note there); this wave proves
      the full content under the corrected statement. -/

/-- Peel an additive `c` out of a residue equality of small indices. -/
private theorem modPeel_p35 {k a b c : ℕ} (ha : a < k) (hb : b < k)
    (h : (a + c) % k = (b + c) % k) : a = b := by
  have e1 : (a % k + c % k) % k = (a + c) % k := by rw [← Nat.add_mod]
  have e2 : (b % k + c % k) % k = (b + c) % k := by rw [← Nat.add_mod]
  have h1 : (a % k + c % k) % k = (b % k + c % k) % k := by rw [e1, e2, h]
  have h2 := modAddCancel_p35 (k := k) (a := a % k) (b := b % k) (c := c % k) h1
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at h2
  exact h2

/-- The out-dart of a 3-window face vertex (epsilon determined by window
injectivity): the slice-face specialization of HOL `DETER_RHO_NODE`
(local_lemmas.hl:3093) over the `F_PRIME_EQ_F_vv_p35` face description. -/
private theorem face3Rho_p35 {vv : ℕ → V3} {k p : ℕ} {Ff : Set (V3 × V3)}
    (hk0 : 0 < k) (hk3 : 3 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hFf : Set.range (fun i => (vv (i % 3 + p), vv ((i + 1) % 3 + p))) = Ff)
    (i : ℕ) (hi : i < 3) :
    rhoNode1 Ff (vv (p + i)) = vv ((i + 1) % 3 + p) := by
  have hmem : (vv (p + i), vv ((i + 1) % 3 + p)) ∈ Ff := by
    rw [← hFf]
    refine Set.mem_range.mpr ⟨i, ?_⟩
    rw [Nat.mod_eq_of_lt hi, Nat.add_comm i p]
  refine epsFixed_p35 hmem ?_
  intro y hy
  rw [← hFf] at hy
  obtain ⟨j, hj⟩ := hy
  have h1 : vv (j % 3 + p) = vv (p + i) := congrArg Prod.fst hj
  have h2 : vv ((j + 1) % 3 + p) = y := congrArg Prod.snd hj
  have hmod : (j % 3 + p) % k = (p + i) % k := vvModEq_p35 hk0 hper hinj h1
  rw [Nat.add_comm p i] at hmod
  have hpeel : j % 3 = i :=
    modPeel_p35 (show j % 3 < k by omega) (show i < k by omega) hmod
  have e3 : (j + 1) % 3 = (i + 1) % 3 := by
    rw [Nat.add_mod, Nat.add_mod, hpeel, Nat.mod_eq_of_lt (show (1:ℕ) < 3 by omega),
      Nat.mod_eq_of_lt hi]
  rw [← h2, e3]

/-- The in-dart of a 3-window face vertex (mirror of `face3Rho_p35`,
HOL `DETER_IVS_RHO_NODE` specialization). -/
private theorem face3Ivs_p35 {vv : ℕ → V3} {k p : ℕ} {Ff : Set (V3 × V3)}
    (hk0 : 0 < k) (hk3 : 3 < k) (hper : Periodic vv k)
    (hinj : ∀ i j, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hFf : Set.range (fun i => (vv (i % 3 + p), vv ((i + 1) % 3 + p))) = Ff)
    (i : ℕ) (hi : i < 3) :
    ivsRhoNode1 Ff (vv (p + i)) = vv ((i + 2) % 3 + p) := by
  have hi2 : (i + 2) % 3 < 3 := Nat.mod_lt _ (by omega)
  have e7 : ((i + 2) % 3 + 1) % 3 = i := by interval_cases i <;> norm_num
  have hmem : (vv ((i + 2) % 3 + p), vv (p + i)) ∈ Ff := by
    rw [← hFf]
    refine Set.mem_range.mpr ⟨(i + 2) % 3, ?_⟩
    rw [show ((i + 2) % 3) % 3 = (i + 2) % 3 from Nat.mod_eq_of_lt hi2,
      Nat.add_comm ((i + 2) % 3) p, e7, Nat.add_comm i p]
  refine epsFixed_p35 hmem ?_
  intro c hc
  rw [← hFf] at hc
  obtain ⟨j, hj⟩ := hc
  have h1 : vv (j % 3 + p) = c := congrArg Prod.fst hj
  have h2 : vv ((j + 1) % 3 + p) = vv (p + i) := congrArg Prod.snd hj
  have hmod : ((j + 1) % 3 + p) % k = (p + i) % k := vvModEq_p35 hk0 hper hinj h2
  rw [Nat.add_comm p i] at hmod
  have hpeel : (j + 1) % 3 = i :=
    modPeel_p35 (show (j + 1) % 3 < k by omega) (show i < k by omega) hmod
  have hjm : j % 3 = (i + 2) % 3 := by interval_cases i <;> omega
  rw [← h1, hjm]

/-- Core of the corrected HOL `SUM_AZIM_EQ_ANGLE_EQ4` (QKNVMLB.hl:8445)
rendering: everything except the face re-labelling, which enters as the
hypothesis `hF` (discharged below by `F_PRIME_EQ_F_vv_p35`). -/
private theorem eq4Core_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
    (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hk'3 : s'.k = 3)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hnorm : norm (u - w) ≤ cstab)
    (hF : Set.range (fun i => (vv (i % 3 + p % s.k), vv ((i + 1) % 3 + p % s.k))) =
      HS.face (u, rhoNode1 FF u)) :
    tau3 (vv (0 % 3 + p % s.k)) (vv (1 % 3 + p % s.k)) (vv (2 % 3 + p % s.k)) =
      setSum {i | i < 3}
          (fun i => rhoFun (norm (vv (i + p % s.k))) *
            interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u)) -
        (Real.pi + sol0) := by
  -- numerics
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hk3s : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have hq'k : q % s.k < s.k := Nat.mod_lt q hk0
  have hp'k : p % s.k < s.k := Nat.mod_lt p hk0
  have hBB : BBsV39 s vv := hMM.1.1.1
  have hper : Periodic vv s.k := hBB.2.1
  have hinj : ∀ i j, i < s.k → j < s.k → i ≠ j → vv i ≠ vv j := fun i j hi hj hne he =>
    vvInjAux_p35 s vv hscs hBB i j hi hj hne he
  have hk'3 : s'.k = 3 := hk'3
  obtain ⟨hdiagA, hdiagB, hdiagC⟩ := hdiag
  have hsl0 := hsl
  simp only [isScsSliceV39] at hsl0
  obtain ⟨-, -, -, -, hbm4, -, -⟩ := hsl0
  -- the k' = 3 residue identity (window closes at the diagonal)
  have hsk' : s'.k = (q + 1 + (s.k - p % s.k)) % s.k := by
    rw [← hs']; simp only [scsHalfSliceV39]
  have e1' : (q % s.k + 1 + (s.k - p % s.k)) % s.k
      = (q + 1 + (s.k - p % s.k)) % s.k := by
    have hL : (q % s.k + (1 + (s.k - p % s.k))) % s.k
        = (q % s.k % s.k + (1 + (s.k - p % s.k)) % s.k) % s.k := Nat.add_mod _ _ _
    have hR : (q + (1 + (s.k - p % s.k))) % s.k
        = (q % s.k + (1 + (s.k - p % s.k)) % s.k) % s.k := Nat.add_mod _ _ _
    rw [Nat.add_assoc, Nat.add_assoc, hL, hR, Nat.mod_mod]
  have hsk'q : s'.k = (q % s.k + 1 + (s.k - p % s.k)) % s.k := by rw [hsk', ← e1']
  have hpq2 : (p % s.k + 2) % s.k = q % s.k := by
    have hk3' : (q % s.k + 1 + (s.k - p % s.k)) % s.k = 3 := by rw [← hsk'q, hk'3]
    rcases Nat.lt_or_ge (q % s.k + 1) (p % s.k) with hlt | hge
    · have hvlt : q % s.k + 1 + (s.k - p % s.k) < s.k := by omega
      rw [Nat.mod_eq_of_lt hvlt] at hk3'
      rw [show p % s.k + 2 = q % s.k + s.k from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hq'k]
    · rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · rw [show q % s.k + 1 + (s.k - p % s.k) = s.k from by omega, Nat.mod_self] at hk3'
        omega
      · have hv2 : q % s.k + 1 + (s.k - p % s.k)
            = (q % s.k + 1 - p % s.k) + s.k := by omega
        rw [hv2, Nat.add_mod_right] at hk3'
        rcases (by omega :
            q % s.k + 1 - p % s.k < s.k ∨ q % s.k + 1 - p % s.k = s.k) with hc | hc
        · rw [Nat.mod_eq_of_lt hc] at hk3'
          rw [show p % s.k + 2 = q % s.k from by omega,
            Nat.mod_eq_of_lt hq'k]
        · rw [hc, Nat.mod_self] at hk3'
          omega
  -- window-slot normalizations
  have vmod0 : vv (0 % 3 + p % s.k) = vv (p % s.k) := by rw [Nat.zero_mod, Nat.zero_add]
  have vmod1 : vv (1 % 3 + p % s.k) = vv (p % s.k + 1) := by
    rw [show (1:ℕ) % 3 = 1 from rfl, Nat.add_comm]
  have vmod2 : vv (2 % 3 + p % s.k) = vv (p % s.k + 2) := by
    rw [show (2:ℕ) % 3 = 2 from rfl, Nat.add_comm]
  have vwt1 : vv ((0 + 1) % 3 + p % s.k) = vv (p % s.k + 1) := by
    rw [show ((0:ℕ) + 1) % 3 = 1 from rfl, Nat.add_comm]
  have vwt2 : vv ((1 + 1) % 3 + p % s.k) = vv (p % s.k + 2) := by
    rw [show ((1:ℕ) + 1) % 3 = 2 from rfl, Nat.add_comm]
  have vwt3 : vv ((2 + 1) % 3 + p % s.k) = vv (p % s.k) := by
    rw [show ((2:ℕ) + 1) % 3 = 0 from rfl, Nat.zero_add]
  have vwt4 : vv ((0 + 3 - 1) % 3 + p % s.k) = vv (p % s.k + 2) := by
    rw [show ((0:ℕ) + 3 - 1) % 3 = 2 from rfl, Nat.add_comm]
  have vwt5 : vv ((1 + 3 - 1) % 3 + p % s.k) = vv (p % s.k) := by
    rw [show ((1:ℕ) + 3 - 1) % 3 = 0 from rfl, Nat.zero_add]
  have vwt6 : vv ((2 + 3 - 1) % 3 + p % s.k) = vv (p % s.k + 1) := by
    rw [show ((2:ℕ) + 3 - 1) % 3 = 1 from rfl, Nat.add_comm]
  have vwt7 : vv ((1 + 2) % 3 + p % s.k) = vv (p % s.k) := by
    rw [show ((1:ℕ) + 2) % 3 = 0 from rfl, Nat.zero_add]
  have vwt8 : vv ((2 + 2) % 3 + p % s.k) = vv (p % s.k + 1) := by
    rw [show ((2:ℕ) + 2) % 3 = 1 from rfl, Nat.add_comm]
  -- the full fan
  have hconv : ConvexLocalFan (Set.range vv)
      (Set.range fun i => ({vv i, vv (i + 1)} : Set V3))
      (Set.range fun i => (vv i, vv (i + 1))) := by
    rcases hBB.2.2.2 with hle | hfan0
    · exact absurd hle (by omega)
    · exact hfan0
  -- window periodicity / injectivity
  have hwper : Periodic (fun i => vv (i % 3 + p % s.k)) 3 := perWin_le4 (by norm_num) hper
  have hwinj : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ j →
      vv (i % 3 + p % s.k) ≠ vv (j % 3 + p % s.k) := fun i j hi hj hne he =>
    hne (injWin_le4 hk0 (by norm_num) hk3s hper hinj hi hj he)
  -- the window edge set and the slots3 transport
  set E'w : Set (Set V3) :=
    Set.range fun i => ({vv (i % 3 + p % s.k), vv ((i + 1) % 3 + p % s.k)} : Set V3) with hEw
  have hslot := slots3_le4 rfl hscs hBB hk3s hconv hper hinj hMM hbm4 hdiagA hdiagB hpq2 E'w
    hEw.symm
  -- window azimuth values in three-point form
  have hav0 : azimInFan (vv (p % s.k), vv (p % s.k + 1)) E'w
      = azim 0 (vv (p % s.k)) (vv (p % s.k + 1)) (vv (p % s.k + 2)) := by
    have h0 := azimInFanVal_le4 (vv := fun t => vv (t % 3 + p % s.k)) (E := E'w) (k := 3)
      (by norm_num) hwper hwinj hEw.symm 0
    rw [vmod0, vwt1, vwt4] at h0
    exact h0
  have hav1 : azimInFan (vv (p % s.k + 1), vv (p % s.k + 2)) E'w
      = azim 0 (vv (p % s.k + 1)) (vv (p % s.k + 2)) (vv (p % s.k)) := by
    have h1 := azimInFanVal_le4 (vv := fun t => vv (t % 3 + p % s.k)) (E := E'w) (k := 3)
      (by norm_num) hwper hwinj hEw.symm 1
    rw [vmod1, vwt2, vwt5] at h1
    exact h1
  have hav2 : azimInFan (vv (p % s.k + 2), vv (p % s.k)) E'w
      = azim 0 (vv (p % s.k + 2)) (vv (p % s.k)) (vv (p % s.k + 1)) := by
    have h2 := azimInFanVal_le4 (vv := fun t => vv (t % 3 + p % s.k)) (E := E'w) (k := 3)
      (by norm_num) hwper hwinj hEw.symm 2
    rw [vmod2, vwt3, vwt6] at h2
    exact h2
  -- the interior angles at the three window vertices of the face
  have hia0 : interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k))
      = azim 0 (vv (p % s.k)) (vv (p % s.k + 1)) (vv (p % s.k + 2)) := by
    show azim 0 (vv (p % s.k))
      (rhoNode1 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k)))
      (ivsRhoNode1 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k))) = _
    rw [show vv (p % s.k) = vv (p % s.k + 0) from by rw [Nat.add_zero],
      face3Rho_p35 hk0 hk3s hper hinj hF 0 (by omega),
      face3Ivs_p35 hk0 hk3s hper hinj hF 0 (by omega), Nat.add_zero, vwt1, vwt4]
  have hia1 : interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k + 1))
      = azim 0 (vv (p % s.k + 1)) (vv (p % s.k + 2)) (vv (p % s.k)) := by
    show azim 0 (vv (p % s.k + 1))
      (rhoNode1 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k + 1)))
      (ivsRhoNode1 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k + 1))) = _
    rw [face3Rho_p35 hk0 hk3s hper hinj hF 1 (by omega),
      face3Ivs_p35 hk0 hk3s hper hinj hF 1 (by omega), vwt2, vwt7]
  have hia2 : interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k + 2))
      = azim 0 (vv (p % s.k + 2)) (vv (p % s.k)) (vv (p % s.k + 1)) := by
    show azim 0 (vv (p % s.k + 2))
      (rhoNode1 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k + 2)))
      (ivsRhoNode1 (HS.face (u, rhoNode1 FF u)) (vv (p % s.k + 2))) = _
    rw [face3Rho_p35 hk0 hk3s hper hinj hF 2 (by omega),
      face3Ivs_p35 hk0 hk3s hper hinj hF 2 (by omega), vwt3, vwt8]
  -- orbit normalizations
  have horbit := vvOrbit_p35 hk0 hper hinj hFF u (p % s.k) hp
  have ho0 : (rhoNode1 FF)^[0] u = vv (p % s.k) := by rw [horbit 0, Nat.zero_add]
  have ho1 : (rhoNode1 FF)^[1] u = vv (p % s.k + 1) := by rw [horbit 1, Nat.add_comm]
  have ho2 : (rhoNode1 FF)^[2] u = vv (p % s.k + 2) := by rw [horbit 2, Nat.add_comm]
  -- left side in three-point form
  have eL : tau3 (vv (p % s.k)) (vv (p % s.k + 1)) (vv (p % s.k + 2))
      = rhoFun (norm (vv (p % s.k))) * azim 0 (vv (p % s.k)) (vv (p % s.k + 1)) (vv (p % s.k + 2))
        + rhoFun (norm (vv (p % s.k + 1))) * azim 0 (vv (p % s.k + 1)) (vv (p % s.k + 2)) (vv (p % s.k))
        + rhoFun (norm (vv (p % s.k + 2))) * azim 0 (vv (p % s.k + 2)) (vv (p % s.k)) (vv (p % s.k + 1))
        - (Real.pi + sol0) := by
    have h1 := slots3_le4 rfl hscs hBB hk3s hconv hper hinj hMM hbm4 hdiagA hdiagB hpq2 E'w
      hEw.symm
    rw [SUM_NUMSEG2_p35, vmod0, vmod1, vmod2, hav0, hav1, hav2] at h1
    exact h1
  -- right side in three-point form
  have eR : setSum {i | i < 3}
          (fun i => rhoFun (norm (vv (i + p % s.k))) *
            interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u))
      - (Real.pi + sol0)
      = rhoFun (norm (vv (p % s.k))) * azim 0 (vv (p % s.k)) (vv (p % s.k + 1)) (vv (p % s.k + 2))
        + rhoFun (norm (vv (p % s.k + 1))) * azim 0 (vv (p % s.k + 1)) (vv (p % s.k + 2)) (vv (p % s.k))
        + rhoFun (norm (vv (p % s.k + 2))) * azim 0 (vv (p % s.k + 2)) (vv (p % s.k)) (vv (p % s.k + 1))
        - (Real.pi + sol0) := by
    rw [setSum_Iio_p35, SUM_NUMSEG2_p35, ho0, ho1, ho2, Nat.zero_add,
      Nat.add_comm 1 (p % s.k), Nat.add_comm 2 (p % s.k), hia0, hia1, hia2]
  rw [vmod0, vmod1, vmod2]
  exact eL.trans eR.symm
  -- DISCHARGES (lkgrqui-eq4-w3 2026-10-28): source 8445-9059 with the face
  -- re-labelling factored out as `hF`.  Route: slots3_le4 (the tau3 →
  -- window-azimInFan transport, the k' = 3 slot of the HOL NUMSEG_2/
  -- SUM_NUMSEG2 decomposition) + azimInFanVal_le4 (the two-point-neighbour
  -- specialization of CONVEX_LOFA_IMP_INANGLE_EQ_AZIM) + face3Rho/face3Ivs
  -- (the DETER_RHO_NODE/IVS pair on the `hF` face) + vvOrbit_p35 (VV_SUC_EQ_
  -- RHO_NODE) + setSum_Iio_p35/SUM_NUMSEG2_p35 re-indexing.

/-- Corrected rendering of HOL `SUM_AZIM_EQ_ANGLE_EQ4` (QKNVMLB.hl:8445):
identical to `SUM_AZIM_EQ_ANGLE_EQ4_p35` plus the carrier hypothesis
`hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS`.  The frozen root dropped exactly this
hypothesis when abstracting the canonical hypermap
`hypermap (HYP (vec 0, V, E UNION {{u, w}}))`; without it the statement has
countermodels (HS := the full-fan hypermap `hypermapOfFan 0 V E` satisfies
`hfan`, while `HS.face (u, rhoNode1 FF u)` is the full dart cycle, on which
the goal's RHS interior angles differ from the slice-face split).  With the
ruling that adds `hHS` to the frozen root, closing it is
`exact SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 ...` on the unchanged statement body. -/
theorem SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (vv vv' vv'' : ℕ → V3) (HS : Hypermap (V3 × V3))
    (hk' : k' = 3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hk's' : s'.k = k') (hk : s.k = k)
    (hp : vv (p % k) = u) (hq : vv (q % k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hnorm : norm (u - w) ≤ cstab)
    (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
    (hfan : ConvexLocalFan
      (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
      (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
      (HS.face (u, rhoNode1 FF u))) :
    tau3 (vv (0 % k' + p % k)) (vv (1 % k' + p % k)) (vv (2 % k' + p % k)) =
      setSum {i | i < k'}
          (fun i => rhoFun (norm (vv (i + p % k))) *
            interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u)) -
        (Real.pi + sol0) := by
  subst hk'
  subst hk
  refine eq4Core_p35 s s' s'' p q d' d'' mkj u w V E FF vv HS hs' hMM hscs hdiag hsl
    hk's' hp hq hV hE hFF hnorm ?_
  exact F_PRIME_EQ_F_vv_p35 s s' s'' p q d' d'' mkj s.k 3 u w V E FF vv HS hs' hs''
    hk's' rfl hp hq hV hE hFF hnorm hscs hdiag hMM.1.1.1 hHS
  -- DISCHARGES (lkgrqui-eq4-w3 2026-10-28): composes eq4Core_p35 with the
  -- face re-labelling F_PRIME_EQ_F_vv_p35 under the IsHypE_p35 carrier —
  -- the faithful rendering of the HOL canonical hypermap
  -- `hypermap (HYP (vec 0, V, E UNION {{u, w}}))`.


/-- HOL `SUM_AZIM_EQ_ANGLE_EQ4` (QKNVMLB.hl:8445). -/
theorem SUM_AZIM_EQ_ANGLE_EQ4_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (vv vv' vv'' : ℕ → V3) (HS : Hypermap (V3 × V3))
    (hk' : k' = 3)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
    (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
    (hsl : isScsSliceV39 s s' s'' p q) (hk's' : s'.k = k') (hk : s.k = k)
    (hp : vv (p % k) = u) (hq : vv (q % k) = w)
    (hV : Set.range vv = V)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hnorm : norm (u - w) ≤ cstab)
    (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
    (hfan : ConvexLocalFan
      (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
      (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
      (HS.face (u, rhoNode1 FF u))) :
    tau3 (vv (0 % k' + p % k)) (vv (1 % k' + p % k)) (vv (2 % k' + p % k)) =
      setSum {i | i < k'}
          (fun i => rhoFun (norm (vv (i + p % k))) *
            interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u)) -
        (Real.pi + sol0) := by
  exact SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 s s' s'' p q d' d'' mkj k k' u w V E FF
    vv vv' vv'' HS hk' hs' hs'' hvv' hvv'' hMM hscs hdiag hsl hk's' hk hp hq hV hE
    hFF hnorm hHS hfan
  -- DISCHARGES: source 8445-9059; k' = 3: tau3 decomposition via
  -- SUM_NUMSEG2_p35/NUMSEG_2_p35 + V/E/F_PRIME_EQ_*_p35 +
  -- SCS_HALF_SLICE_IS_A_SCS_p35 + the local-fan azimuth sum identity
  -- (SUM_AZIM over the diag-closed slice face).
  -- lkgrqui-eq4-w3 2026-10-28: this frozen statement is NOT provable as
  -- stated. The only hypothesis constraining `HS` is `hfan`, and
  -- `HS := hypermapOfFan 0 V E` (the FULL-fan hypermap, Fan.lean:1169)
  -- satisfies it: then `vPrime_p3 V (HS.face (u, rhoNode1 FF u)) = V` and
  -- `ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)) = E` (the diag
  -- `{u, w}` is realized by no full-fan dart), so `hfan` reduces to the
  -- full-fan `ConvexLocalFan V E FF` from `hMM`, while
  -- `HS.face (u, rhoNode1 FF u)` is the full dart cycle on which the RHS
  -- interior angles differ from the slice-face split (e.g. the i = 0 term
  -- is `azim 0 u u1 (full-fan pred of u)`, strictly larger than the slice
  -- term `azim 0 u u1 w` by the diag split). HOL is safe because it pins the
  -- hypermap to the canonical `hypermap (HYP (vec 0, V, E UNION {{u, w}}))`;
  -- the Lean freezing abstracted `HS` and dropped exactly that carrier
  -- (`IsHypE_p35 V (E ∪ {{u, w}}) HS`) that its own DISCHARGES recipe
  -- (V/E/F_PRIME_EQ_*_p35) consumes. Closing needs a statement ruling: add
  -- that one hypothesis, then `exact SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 ...`
  -- (below, fully proved, standard three).

end Kepler.Text
