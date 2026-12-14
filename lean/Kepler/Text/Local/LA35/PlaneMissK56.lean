/-
Kepler.Text.Local.LA35.PlaneMissK56 — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.PlaneMissW4

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## planemiss12 wave k6d2-rest (pm12-k6d2-rest, 2026-10-28)

Retiring the `hG6k6d2` slot of `pm12HrootTree_p35` — the three remaining
leaves plus the two slot-shaped site consumers:

* `pm12k6rCaseA_p35` — the CASE-A witness leaf (witness `vv (a+1)` strictly
  off the dart plane; W3c §2's cascade, re-sized at execution).  The tiers
  read the three free heights `x3, v4, v5`; EVERY tier dies through the
  compiled W4c free-dart readers (`pm12w4cDartHighHead_p35` /
  `pm12w4cDartHighTail_p35`, plus the `pmDetCyc` transport for reads at the
  lifted witness) + the W3a ray-distance falsifier — and the all-planar tier
  through the ORDER-FREE additive azimuth chain `pm12w3bChainLe_p35`:
  `azim w u` equals the sum of the four capped edge steps `w -> x3 -> v4 ->
  v5 -> u`, each at least `alpha0`, so `4*alpha0 <= azim w u <= beta0 <
  3*alpha0` — the W3c-sketched PairRefine / delta-window machinery is NOT
  executed (zero new numerics; only the stack constants `beta0 < 3*alpha0`
  and `alpha0 > 0` are consumed);
* `pm12k6rCaseBHigh_p35` — the case-B `y1`-HIGH leaf (W3c §3's sketch, which
  again under-sized: no `v4`/`v5` split is needed): the two head-high darts
  `(u, y1)` at `w` and `(w, x3)` at `u` pin `pi <= azim u w` and
  `pi <= azim w u`, and the complement folds the latter into
  `azim u w <= pi` — the capped diagonal dies by `pm12w3aRayDistFalse_p35`;
* `pm12k6rCaseBFull_p35` — the FULL case-B branch: a single `by_cases` on
  `y1` in-plane (instantiating the W3c2 corner piece `pm12w3c2CornerY1_p35`)
  vs lifted (the y1-high leaf);
* item 3 (both witnesses in-plane) needs NO new kill and NO new piece: at the
  `d = 2` caller the in-plane triple is `(vv a, vv (a+1), vv (a+2))` and at
  the `d = 4` caller `(vv (a+4), vv (a+5), vv a)` — three CONSECUTIVE
  in-plane ring points in both cases, exactly the `pmOrthoTriCstabKill_p35`
  lines the tree already carries (certificate C4; zero new numerics);
* `pm12k6rCloseD2_p35` / `pm12k6rCloseD4_p35` — the slot-shaped retirement
  consumers, with the `hG6k6d2` conclusion shape VERBATIM (same `∀ j`, span
  premises, fan half-space, witness-existence face) over the fixed premises
  `hgap2 : q % 6 = (p % 6 + 2) % 6` (resp. `+ 4`).  Both witness disjuncts
  are consumed, so the orchestrator's surgery is a one-token swap at :8227
  (direct) and :8332 (under the index relabeling `j := q % 6`: the `Or.inl`
  witness `vv (p % 6 + 1)` is the relabeled `x3`, the `Or.inr` witness
  `vv (q % 6 + 1)` the relabeled `y1`).

Certificate (cert_k6d2.py, exact fractions + full-system feasibility scan):
the determinant sign algebra behind every pin checked against the direct
cross product; all eight case-A height patterns, the case-B y1-high face and
both item-3 sites scan infeasible; margins: tier-3b chain `4*alpha0 - beta0 ≈
88.6°` (Lean uses only `beta0 < 3*alpha0`), ray-dist antipodal margin
`4 - cstab = 99/100`. -/

set_option maxHeartbeats 20000000 in
/-- (pm12 k6d2-rest) **THE CASE-A WITNESS LEAF**: `u, w` in the dart plane,
the witness `y1 = y1' + t1 • ax` strictly lifted, and the three free ring
points `x3, v4, v5` with heights `t3, t4, t5 >= 0`.  Tier 1 (`t5 > 0`): the
darts `(v5, u)` (tail lifted) and `(u, y1)` (head lifted) sandwich
`azim u w = pi` — ray-distance contradiction on the capped diagonal.  Tier 2
(`t5 = 0`, `t4 > 0`): the dart `(v4, v5)` (tail lifted) complements to
`pi <= azim w v5`, the dart `(y1, w)` (tail lifted) gives `azim w v5 <= pi`,
and the additive chain `w -> v5 -> u` forces `azim w u = pi`.  Tier 3a
(`t4 = t5 = 0`, `t3 > 0`): the dart `(w, x3)` (head lifted) at `u` gives
`pi <= azim w u` against `azim w u <= pi`.  Tier 3b (`t3 = t4 = t5 = 0`):
the order-free additive chain over the four capped edges `w -> x3 -> v4 ->
v5 -> u` (each step `<= pi` by a lifted read, three of them transported
through `pmDetCyc`) forces `azim w u >= 4*alpha0` while the diagonal window
caps it by `beta0 < 3*alpha0`. -/
private theorem pm12k6rCaseA_p35 {ax u y1 y1' w x3 x3' v4 v4' v5 v5' : V3}
    {t1 t3 t4 t5 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hy0 : y1 ≠ (0:V3))
    (hx30 : x3 ≠ (0:V3)) (hv40 : v4 ≠ (0:V3)) (hv50 : v5 ≠ (0:V3))
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax)
    (hy1o : ((y1' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht1 : (0:ℝ) < t1)
    (hx3 : x3 = x3' + t3 • ax)
    (hx3o : ((x3' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht3 : (0:ℝ) ≤ t3)
    (hv4 : v4 = v4' + t4 • ax)
    (hv4o : ((v4' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht4 : (0:ℝ) ≤ t4)
    (hv5 : v5 = v5' + t5 • ax)
    (hv5o : ((v5' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht5 : (0:ℝ) ≤ t5)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hx32 : (2:ℝ) ≤ ‖x3‖) (hx3a : ‖x3‖ ≤ 2 * h0)
    (hv42 : (2:ℝ) ≤ ‖v4‖) (hv4a : ‖v4‖ ≤ 2 * h0)
    (hv52 : (2:ℝ) ≤ ‖v5‖) (hv5a : ‖v5‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (hdwx : (2:ℝ) ≤ dist w x3)
    (hdxv : (2:ℝ) ≤ dist x3 v4)
    (hdvv : (2:ℝ) ≤ dist v4 v5)
    (hdvu : (2:ℝ) ≤ dist v5 u)
    (hdwv4 : (2:ℝ) ≤ dist w v4)
    (hdwv5 : (2:ℝ) ≤ dist w v5)
    (r01w : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r01v5 : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v5 : V3) : Fin 3 → ℝ))
    (r12u : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (r12x3 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((x3 : V3) : Fin 3 → ℝ))
    (r12v4 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v4 : V3) : Fin 3 → ℝ))
    (r12v5 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v5 : V3) : Fin 3 → ℝ))
    (r34w : (0:ℝ) ≤ (crossProduct ((v4 : V3) : Fin 3 → ℝ)
        ((v5 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r34y : (0:ℝ) ≤ (crossProduct ((x3 : V3) : Fin 3 → ℝ)
        ((v4 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r45y : (0:ℝ) ≤ (crossProduct ((v4 : V3) : Fin 3 → ℝ)
        ((v5 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r50w : (0:ℝ) ≤ (crossProduct ((v5 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r23u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ)) :
    False := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  -- the diagonal's far window (capped) and its nonvanishing azimuth
  have hwuπ : azim 0 ax w u ≤ Real.pi :=
    pm12w4cDartHighTail_p35 hax0 hw0 hu0 hW hU hy1 hy1o ht1 hncw hncu
      hw2 hwa hu2 hua (by rw [dist_comm]; exact hdguw) r12u
  have hwune : azim 0 ax w u ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hw0 hu0 hncw hncu hW hU hw2 hwa hu2 hua
      (by rw [dist_comm]; exact hdguw)
  have hcosfar := pmAzimOrthoFarCos_p35 hax0 hw0 hu0 hncw hncu hW hU hw2 hwa
    hu2 hua (by rw [dist_comm]; exact hduw)
  have hwuβ : azim 0 ax w u ≤ Real.arccos (-(10601 / 80000)) := by
    have h1 := Real.arccos_le_arccos hcosfar
    rwa [Real.arccos_cos (azim_nonneg 0 ax w u) hwuπ] at h1
  by_cases hv5z : t5 = 0
  · -- ===== tiers 2 / 3: v5 in the plane =====
    have hV5 : ((v5 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
      rw [show ((v5 : V3) : Fin 3 → ℝ)
          = ((v5' : V3) : Fin 3 → ℝ) + t5 • ((ax : V3) : Fin 3 → ℝ) from
          by rw [hv5]; rfl, hv5z, zero_smul, add_zero]
      exact hv5o
    have hncv5 := pmAxisOrthoNC_p35 hax0 hv50 hV5
    by_cases hv4z : t4 = 0
    · -- ===== tier 3: v4 in the plane =====
      have hV4 : ((v4 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
        rw [show ((v4 : V3) : Fin 3 → ℝ)
            = ((v4' : V3) : Fin 3 → ℝ) + t4 • ((ax : V3) : Fin 3 → ℝ) from
            by rw [hv4]; rfl, hv4z, zero_smul, add_zero]
        exact hv4o
      have hncv4 := pmAxisOrthoNC_p35 hax0 hv40 hV4
      by_cases hx3z : t3 = 0
      · -- ===== tier 3b: x3 in the plane — the four-step chain =====
        have hX3 : ((x3 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
          rw [show ((x3 : V3) : Fin 3 → ℝ)
              = ((x3' : V3) : Fin 3 → ℝ) + t3 • ((ax : V3) : Fin 3 → ℝ) from
              by rw [hx3]; rfl, hx3z, zero_smul, add_zero]
          exact hx3o
        have hncx3 := pmAxisOrthoNC_p35 hax0 hx30 hX3
        -- the four step pins `<= pi` (three transported through `pmDetCyc`)
        have hwxπ : azim 0 ax w x3 ≤ Real.pi :=
          pm12w4cDartHighTail_p35 hax0 hw0 hx30 hW hX3 hy1 hy1o ht1 hncw hncx3
            hw2 hwa hx32 hx3a hdwx r12x3
        have hwv4π : azim 0 ax w v4 ≤ Real.pi :=
          pm12w4cDartHighTail_p35 hax0 hw0 hv40 hW hV4 hy1 hy1o ht1 hncw hncv4
            hw2 hwa hv42 hv4a hdwv4 r12v4
        have hwv5π : azim 0 ax w v5 ≤ Real.pi :=
          pm12w4cDartHighTail_p35 hax0 hw0 hv50 hW hV5 hy1 hy1o ht1 hncw hncv5
            hw2 hwa hv52 hv5a hdwv5 r12v5
        have hxvπ : azim 0 ax x3 v4 ≤ Real.pi := by
          have hc : (crossProduct ((x3 : V3) : Fin 3 → ℝ)
                ((v4 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ)
              = (crossProduct ((y1 : V3) : Fin 3 → ℝ)
                ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v4 : V3) : Fin 3 → ℝ) := by
            rw [pmDetCyc_p35, pmDetCyc_p35]
          rw [hc] at r34y
          exact pm12w4cDartHighTail_p35 hax0 hx30 hv40 hX3 hV4 hy1 hy1o ht1
            hncx3 hncv4 hx32 hx3a hv42 hv4a hdxv r34y
        have hvvπ : azim 0 ax v4 v5 ≤ Real.pi := by
          have hc : (crossProduct ((v4 : V3) : Fin 3 → ℝ)
                ((v5 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ)
              = (crossProduct ((y1 : V3) : Fin 3 → ℝ)
                ((v4 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v5 : V3) : Fin 3 → ℝ) := by
            rw [pmDetCyc_p35, pmDetCyc_p35]
          rw [hc] at r45y
          exact pm12w4cDartHighTail_p35 hax0 hv40 hv50 hV4 hV5 hy1 hy1o ht1
            hncv4 hncv5 hv42 hv4a hv52 hv5a hdvv r45y
        have hvuπ : azim 0 ax v5 u ≤ Real.pi := by
          have hge : Real.pi ≤ azim 0 ax u v5 :=
            pm12w4cDartHighHead_p35 hax0 hu0 hv50 hU hV5 hy1 hy1o ht1 hncu hncv5
              hu2 hua hv52 hv5a (by rw [dist_comm]; exact hdvu) r01v5
          have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := u) (w2 := v5)
            hncu hncv5
          have hne : azim 0 ax u v5 ≠ 0 :=
            pmOrthoTriAzimNe0_p35 hax0 hu0 hv50 hncu hncv5 hU hV5 hu2 hua hv52
              hv5a (by rw [dist_comm]; exact hdvu)
          rw [if_neg hne] at hcomp
          linarith
        -- the order-free additive chain over the four capped edges
        have hwzne : azim 0 ax w x3 ≠ 0 :=
          pmOrthoTriAzimNe0_p35 hax0 hw0 hx30 hncw hncx3 hW hX3 hw2 hwa hx32
            hx3a hdwx
        have hwv4ne : azim 0 ax w v4 ≠ 0 :=
          pmOrthoTriAzimNe0_p35 hax0 hw0 hv40 hncw hncv4 hW hV4 hw2 hwa hv42
            hv4a hdwv4
        have hwv5ne : azim 0 ax w v5 ≠ 0 :=
          pmOrthoTriAzimNe0_p35 hax0 hw0 hv50 hncw hncv5 hW hV5 hw2 hwa hv52
            hv5a hdwv5
        obtain ⟨_, hc1⟩ := pm12w3bChainLe_p35 hax0 hw0 hx30 hv40 hW hX3 hV4
          hwxπ hwv4π hxvπ hwzne hwv4ne
        obtain ⟨_, hc2⟩ := pm12w3bChainLe_p35 hax0 hw0 hv40 hv50 hW hV4 hV5
          hwv4π hwv5π hvvπ hwv4ne hwv5ne
        obtain ⟨_, hc3⟩ := pm12w3bChainLe_p35 hax0 hw0 hv50 hu0 hW hV5 hU
          hwv5π hwuπ hvuπ hwv5ne hwune
        -- the four alpha floors and the collapse
        have g1 := pmOrthoStepGeA_p35 hax0 hw0 hx30 hncw hncx3 hW hX3 hw2 hwa
          hx32 hx3a hdwx
        have g2 := pmOrthoStepGeA_p35 hax0 hx30 hv40 hncx3 hncv4 hX3 hV4 hx32
          hx3a hv42 hv4a hdxv
        have g3 := pmOrthoStepGeA_p35 hax0 hv40 hv50 hncv4 hncv5 hV4 hV5 hv42
          hv4a hv52 hv5a hdvv
        have g4 := pmOrthoStepGeA_p35 hax0 hv50 hu0 hncv5 hncu hV5 hU hv52 hv5a
          hu2 hua hdvu
        have haupos : (0:ℝ) < Real.arccos (2719 / 3969) :=
          Real.arccos_pos.mpr (by norm_num)
        have h34 : (3:ℝ) * Real.arccos (2719 / 3969)
            < 4 * Real.arccos (2719 / 3969) := by linarith
        have hβ := pm12w3cBetaLt3Alpha_p35
        have hsum : 4 * Real.arccos (2719 / 3969) ≤ azim 0 ax w u := by
          rw [hc3, hc2, hc1]
          linarith
        exact absurd hwuβ (by linarith)
      · -- ===== tier 3a: x3 lifted — the dart (w, x3) at u =====
        have ht3p : (0:ℝ) < t3 := lt_of_le_of_ne ht3 (Ne.symm hx3z)
        have hwuge : Real.pi ≤ azim 0 ax w u :=
          pm12w4cDartHighHead_p35 hax0 hw0 hu0 hW hU hx3 hx3o ht3p hncw hncu
            hw2 hwa hu2 hua (by rw [dist_comm]; exact hdguw) r23u
        have hwueq : azim 0 ax w u = Real.pi := le_antisymm hwuπ hwuge
        have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := w) (w2 := u)
          hncw hncu
        rw [if_neg hwune] at hcomp
        have huwπ : azim 0 ax u w = Real.pi := by linarith [hcomp, hwueq]
        exact pm12w3aRayDistFalse_p35 hax0 hu0 hw0 hU hW hu2 hua hw2 hwa hdguw
          hduw (Or.inr huwπ)
    · -- ===== tier 2: v4 lifted =====
      have ht4p : (0:ℝ) < t4 := lt_of_le_of_ne ht4 (Ne.symm hv4z)
      -- dart (v4, v5) (tail lifted) at w: azim v5 w <= pi, so pi <= azim w v5
      have hv5wπ : azim 0 ax v5 w ≤ Real.pi :=
        pm12w4cDartHighTail_p35 hax0 hv50 hw0 hV5 hW hv4 hv4o ht4p hncv5 hncw
          hv52 hv5a hw2 hwa (by rw [dist_comm]; exact hdwv5) r34w
      have hv5wne : azim 0 ax v5 w ≠ 0 :=
        pmOrthoTriAzimNe0_p35 hax0 hv50 hw0 hncv5 hncw hV5 hW hv52 hv5a hw2 hwa
          (by rw [dist_comm]; exact hdwv5)
      have hcomp5 := azim_compl (z := (0:V3)) (w := ax) (w1 := v5) (w2 := w)
        hncv5 hncw
      rw [if_neg hv5wne] at hcomp5
      have hwv5ge : Real.pi ≤ azim 0 ax w v5 := by linarith
      -- dart (y1, w) (tail lifted) at v5: azim w v5 <= pi
      have hwv5le : azim 0 ax w v5 ≤ Real.pi :=
        pm12w4cDartHighTail_p35 hax0 hw0 hv50 hW hV5 hy1 hy1o ht1 hncw hncv5
          hw2 hwa hv52 hv5a hdwv5 r12v5
      have hwv5eq : azim 0 ax w v5 = Real.pi := le_antisymm hwv5le hwv5ge
      -- azim v5 u <= pi (head-high dart (u, y1) at v5, complement)
      have hvuπ : azim 0 ax v5 u ≤ Real.pi := by
        have hge : Real.pi ≤ azim 0 ax u v5 :=
          pm12w4cDartHighHead_p35 hax0 hu0 hv50 hU hV5 hy1 hy1o ht1 hncu hncv5
            hu2 hua hv52 hv5a (by rw [dist_comm]; exact hdvu) r01v5
        have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := u) (w2 := v5)
          hncu hncv5
        have hne : azim 0 ax u v5 ≠ 0 :=
          pmOrthoTriAzimNe0_p35 hax0 hu0 hv50 hncu hncv5 hU hV5 hu2 hua hv52
            hv5a (by rw [dist_comm]; exact hdvu)
        rw [if_neg hne] at hcomp
        linarith
      -- chain w -> v5 -> u: azim w u = pi + azim v5 u >= pi
      have hwv5ne : azim 0 ax w v5 ≠ 0 :=
        pmOrthoTriAzimNe0_p35 hax0 hw0 hv50 hncw hncv5 hW hV5 hw2 hwa hv52 hv5a
          hdwv5
      obtain ⟨_, hc3⟩ := pm12w3bChainLe_p35 hax0 hw0 hv50 hu0 hW hV5 hU
        (by rw [hwv5eq]) hwuπ hvuπ hwv5ne hwune
      have hwuge : Real.pi ≤ azim 0 ax w u := by rw [hc3]; linarith
      have hwueq : azim 0 ax w u = Real.pi := le_antisymm hwuπ hwuge
      have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := w) (w2 := u)
        hncw hncu
      rw [if_neg hwune] at hcomp
      have huwπ : azim 0 ax u w = Real.pi := by linarith [hcomp, hwueq]
      exact pm12w3aRayDistFalse_p35 hax0 hu0 hw0 hU hW hu2 hua hw2 hwa hdguw
        hduw (Or.inr huwπ)
  · -- ===== tier 1: v5 lifted — the sandwich at the diagonal =====
    have ht5p : (0:ℝ) < t5 := lt_of_le_of_ne ht5 (Ne.symm hv5z)
    have hwuge : Real.pi ≤ azim 0 ax u w :=
      pm12w4cDartHighHead_p35 hax0 hu0 hw0 hU hW hy1 hy1o ht1 hncu hncw
        hu2 hua hw2 hwa hdguw r01w
    have huwle : azim 0 ax u w ≤ Real.pi :=
      pm12w4cDartHighTail_p35 hax0 hu0 hw0 hU hW hv5 hv5o ht5p hncu hncw
        hu2 hua hw2 hwa hdguw r50w
    have huwπ : azim 0 ax u w = Real.pi := le_antisymm huwle hwuge
    exact pm12w3aRayDistFalse_p35 hax0 hu0 hw0 hU hW hu2 hua hw2 hwa hdguw
      hduw (Or.inr huwπ)

set_option maxHeartbeats 20000000 in
/-- (pm12 k6d2-rest) **THE CASE-B `y1`-HIGH LEAF** (W3c §3's sketch, no
`v4`/`v5` split needed): with `y1 = y1' + t1 • ax` and `x3 = x3' + t3 • ax`
both strictly lifted, the head-high darts `(u, y1)` at `w` and `(w, x3)` at
`u` pin `pi <= azim u w` and `pi <= azim w u`; the complement folds the
latter into `azim u w <= pi` and the capped diagonal dies by the W3a
ray-distance falsifier. -/
private theorem pm12k6rCaseBHigh_p35 {ax u y1 y1' w x3 x3' : V3} {t1 t3 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hy0 : y1 ≠ (0:V3))
    (hx30 : x3 ≠ (0:V3))
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax)
    (hy1o : ((y1' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht1 : (0:ℝ) < t1)
    (hx3 : x3 = x3' + t3 • ax)
    (hx3o : ((x3' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht3 : (0:ℝ) < t3)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (r01w : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r23u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ)) :
    False := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  have huwge : Real.pi ≤ azim 0 ax u w :=
    pm12w4cDartHighHead_p35 hax0 hu0 hw0 hU hW hy1 hy1o ht1 hncu hncw
      hu2 hua hw2 hwa hdguw r01w
  have hwuge : Real.pi ≤ azim 0 ax w u :=
    pm12w4cDartHighHead_p35 hax0 hw0 hu0 hW hU hx3 hx3o ht3 hncw hncu
      hw2 hwa hu2 hua (by rw [dist_comm]; exact hdguw) r23u
  have hwune : azim 0 ax w u ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hw0 hu0 hncw hncu hW hU hw2 hwa hu2 hua
      (by rw [dist_comm]; exact hdguw)
  have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := w) (w2 := u)
    hncw hncu
  rw [if_neg hwune] at hcomp
  have huwle : azim 0 ax u w ≤ Real.pi := by linarith
  have huwπ : azim 0 ax u w = Real.pi := le_antisymm huwle huwge
  exact pm12w3aRayDistFalse_p35 hax0 hu0 hw0 hU hW hu2 hua hw2 hwa hdguw hduw
    (Or.inr huwπ)

set_option maxHeartbeats 20000000 in
/-- (pm12 k6d2-rest) **THE FULL CASE-B BRANCH** (witness `x3` strictly
lifted): `y1` in the plane instantiates the W3c2 corner piece
`pm12w3c2CornerY1_p35`; `y1` lifted instantiates the y1-high leaf.  The
`v4`/`v5` heights are never read in either branch. -/
private theorem pm12k6rCaseBFull_p35 {ax u y1 y1' w x3 x3' : V3} {t1 t3 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hy0 : y1 ≠ (0:V3))
    (hx30 : x3 ≠ (0:V3))
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax)
    (hy1o : ((y1' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht1 : (0:ℝ) ≤ t1)
    (hx3 : x3 = x3' + t3 • ax)
    (hx3o : ((x3' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht3 : (0:ℝ) < t3)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hy2 : (2:ℝ) ≤ ‖y1‖) (hya : ‖y1‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (hduy : dist u y1 ≤ cstab) (hdguy : (2:ℝ) ≤ dist u y1)
    (hdyw : dist y1 w ≤ cstab) (hdyw2 : (2:ℝ) ≤ dist y1 w)
    (r01w : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r23u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (r23y : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ)) :
    False := by
  by_cases hy1P : ((y1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0
  · exact pm12w3c2CornerY1_p35 hax0 hu0 hw0 hy0 hU hW hy1P hu2 hua hw2 hwa
      hy2 hya hduw hdguw hduy hdguy hdyw hdyw2 hx3 hx3o ht3 r23u r23y
  · have hy1dot : ((y1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)
        = t1 * (((ax : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ)) := by
      rw [show ((y1 : V3) : Fin 3 → ℝ)
          = ((y1' : V3) : Fin 3 → ℝ) + t1 • ((ax : V3) : Fin 3 → ℝ) from
          by rw [hy1]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
    have ht1p : (0:ℝ) < t1 := by
      have hne : t1 ≠ 0 := by
        intro hz
        rw [hy1dot, hz, zero_mul] at hy1P
        exact hy1P rfl
      exact lt_of_le_of_ne ht1 (Ne.symm hne)
    exact pm12k6rCaseBHigh_p35 hax0 hu0 hw0 hy0 hx30 hU hW hy1 hy1o ht1p hx3
      hx3o ht3 hu2 hua hw2 hwa hduw hdguw r01w r23u


set_option maxHeartbeats 20000000 in
/-- (pm12 k6d2-rest) **THE `d = 2` SLOT RETIREMENT**: the `hG6k6d2` slot
shape verbatim over the fixed premise `q % 6 = (p % 6 + 2) % 6` (the tree's
`hgap2` at the `d = 2` branch).  The `Or.inl` witness `vv (p % 6 + 1)`
instantiates the case-A leaf at the ring sextuple in `vv`-form; the `Or.inr`
witness `vv (q % 6 + 1) = vv (a+3)` instantiates the full case-B branch.
Item 3 (both witnesses in-plane) never reaches the slot — the tree's
`pmOrthoTriCstabKill_p35` line covers it. -/
theorem pm12k6rCloseD2_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk6 : s.k = 6) (hgap2 : q % 6 = (p % 6 + 2) % 6)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hupR : ∀ y ∈ Set.range vv, (0:ℝ) ≤
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ))
    (hwit : ∃ xm : V3, (xm = vv (p % 6 + 1) ∨ xm = vv (q % 6 + 1)) ∧
      ¬((xm : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) = 0)) :
    False := by
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk4 : 4 ≤ s.k := by rw [hk6]; omega
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hvne : ∀ i : ℕ, vv i ≠ (0:V3) := fun i => pm12Ne0_p35 hBB i
  have hann : ∀ i : ℕ, (2:ℝ) ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := fun i =>
    pm12Annulus_p35 hBB i
  have hper6 : Periodic vv 6 := by rw [← hk6]; exact hper
  have hdance6 : ∀ m : ℕ, vv (m % 6) = vv m := fun m => pm12ResDance_p35 hper6 m
  have hap : p % s.k < s.k := Nat.mod_lt _ hk0
  have hbq : q % s.k < s.k := Nat.mod_lt _ hk0
  have hdiagge : (2:ℝ) ≤ dist (vv (p % s.k)) (vv (q % s.k)) :=
    pm12ChordGe2_p35 hscs hBB hap hbq hdiag.1
  have hdiagUW : (2:ℝ) ≤ dist u w := by
    rw [← hp, ← hq]
    exact hdiagge
  obtain ⟨cu, du, hcu⟩ := hu
  obtain ⟨cw, dw, hcw⟩ := hw
  have hUax : (u : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcu
  have hWax : (w : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcw
  set ax : V3 := (WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) with haxdef
  have hcoe : ((ax : V3) : Fin 3 → ℝ) = (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) := rfl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
  have hncab : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hax0 : ax ≠ (0:V3) := by
    rw [haxdef]
    exact pmNormalAxisNe_p35 (hvne j) hncab
  have hupU : ∀ l : ℕ, (0:ℝ) ≤ (vv l : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) := by
    intro l
    rw [dotProduct_comm]
    exact hupR (vv l) (Set.mem_range_self l)
  -- ring bookkeeping (k = 6)
  have ha6lt : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
  set a6 := p % 6 with ha6d
  have hu6 : u = vv a6 := by rw [← hp, hk6, ← ha6d]
  have hq6 : q % 6 = (a6 + 2) % 6 := hgap2
  have hw6 : w = vv (a6 + 2) := by rw [← hq, hk6, hq6, hdance6 (a6 + 2)]
  have hjump : ∀ m n : ℕ, m % 6 ≠ n % 6 → (2:ℝ) ≤ dist (vv m) (vv n) := by
    intro m n hne
    have hm : m % 6 < 6 := Nat.mod_lt _ (by rw [← hk6]; exact hk0)
    have hn : n % 6 < 6 := Nat.mod_lt _ (by rw [← hk6]; exact hk0)
    have h := pm12ChordGe2_p35 hscs hBB (i := m % 6) (j := n % 6)
      (by rw [hk6]; exact hm) (by rw [hk6]; exact hn) hne
    rwa [hdance6 m, hdance6 n] at h
  have hread := fun (i : ℕ) (z : V3) (hz : z ∈ Set.range vv) =>
    pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i z hz
  -- the dart-successor normalizations
  have hdart1 : vv (a6 + 0 + 1) = vv (a6 + 1) := congrArg vv (by omega)
  have hdart2 : vv (a6 + 1 + 1) = vv (a6 + 2) := congrArg vv (by omega)
  have hdart3 : vv (a6 + 2 + 1) = vv (a6 + 3) := congrArg vv (by omega)
  have hdart4 : vv (a6 + 3 + 1) = vv (a6 + 4) := congrArg vv (by omega)
  have hdart5 : vv (a6 + 4 + 1) = vv (a6 + 5) := congrArg vv (by omega)
  have hdart6 : vv (a6 + 5 + 1) = vv (a6 + 6) := congrArg vv (by omega)
  have hx6 : vv (a6 + 6) = vv a6 := by
    have hz : a6 + 6 = a6 + 6 * 1 := by rw [Nat.mul_one]
    conv_lhs => rw [hz]
    exact pmOrthoPeriodicShift_p35 hper6 a6 1
  obtain ⟨xm, hxm, hxoff⟩ := hwit
  rcases hxm with hxm | hxm
  · -- ===== witness = vv (a6 + 1): the CASE-A leaf (points in vv-form) =====
    have hxoff' : ((vv (a6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 1)
    have hy1dot : ((vv (a6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t1 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (a6 + 1) : V3) : Fin 3 → ℝ)
          = ((y1' : V3) : Fin 3 → ℝ) + t1 • (ax : Fin 3 → ℝ) from
          by rw [hy1r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
    have ht1p : (0:ℝ) < t1 := by
      have hne : t1 ≠ 0 := by
        intro hz
        rw [hy1dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht1 (Ne.symm hne)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 3)
    obtain ⟨v4', t4, hv4r, hv4o, ht4⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 4)
    obtain ⟨v5', t5, hv5r, hv5o, ht5⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 5)
    -- the windows in vv-form
    have hduwv : dist (vv a6) (vv (a6 + 2)) ≤ cstab := by
      rw [← hu6, ← hw6]
      exact hdist
    have hdguwv : (2:ℝ) ≤ dist (vv a6) (vv (a6 + 2)) := by
      rw [← hu6, ← hw6]
      exact hdiagUW
    have hdwx : (2:ℝ) ≤ dist (vv (a6 + 2)) (vv (a6 + 3)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 2)
    have hdxv : (2:ℝ) ≤ dist (vv (a6 + 3)) (vv (a6 + 4)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 3)
    have hdvv : (2:ℝ) ≤ dist (vv (a6 + 4)) (vv (a6 + 5)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 4)
    have hdvu : (2:ℝ) ≤ dist (vv (a6 + 5)) (vv a6) := by
      have h := pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 5)
      rwa [hdart6, hx6] at h
    have hdwv4 : (2:ℝ) ≤ dist (vv (a6 + 2)) (vv (a6 + 4)) :=
      hjump (a6 + 2) (a6 + 4) (by omega)
    have hdwv5 : (2:ℝ) ≤ dist (vv (a6 + 2)) (vv (a6 + 5)) :=
      hjump (a6 + 2) (a6 + 5) (by omega)
    -- the eleven fan reads (direct at the dart indices)
    have r01w := hread a6 (vv (a6 + 2)) (Set.mem_range_self (a6 + 2))
    have r01v5 := hread a6 (vv (a6 + 5)) (Set.mem_range_self (a6 + 5))
    have r12u : (0:ℝ) ≤ (crossProduct ((vv (a6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv a6 : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 1) (vv a6) (Set.mem_range_self a6)
      rwa [hdart2] at h
    have r12x3 : (0:ℝ) ≤ (crossProduct ((vv (a6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 3) : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 1) (vv (a6 + 3)) (Set.mem_range_self (a6 + 3))
      rwa [hdart2] at h
    have r12v4 : (0:ℝ) ≤ (crossProduct ((vv (a6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 4) : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 1) (vv (a6 + 4)) (Set.mem_range_self (a6 + 4))
      rwa [hdart2] at h
    have r12v5 : (0:ℝ) ≤ (crossProduct ((vv (a6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 5) : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 1) (vv (a6 + 5)) (Set.mem_range_self (a6 + 5))
      rwa [hdart2] at h
    have r34w : (0:ℝ) ≤ (crossProduct ((vv (a6 + 4) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 5) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 2) : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 4) (vv (a6 + 2)) (Set.mem_range_self (a6 + 2))
      rwa [hdart5] at h
    have r34y : (0:ℝ) ≤ (crossProduct ((vv (a6 + 3) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 4) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 3) (vv (a6 + 1)) (Set.mem_range_self (a6 + 1))
      rwa [hdart4] at h
    have r45y : (0:ℝ) ≤ (crossProduct ((vv (a6 + 4) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 5) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 4) (vv (a6 + 1)) (Set.mem_range_self (a6 + 1))
      rwa [hdart5] at h
    have r50w : (0:ℝ) ≤ (crossProduct ((vv (a6 + 5) : V3) : Fin 3 → ℝ)
        ((vv a6 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 2) : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 5) (vv (a6 + 2)) (Set.mem_range_self (a6 + 2))
      rwa [hdart6, hx6] at h
    have r23u : (0:ℝ) ≤ (crossProduct ((vv (a6 + 2) : V3) : Fin 3 → ℝ)
        ((vv (a6 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv a6 : V3) : Fin 3 → ℝ) := by
      have h := hread (a6 + 2) (vv a6) (Set.mem_range_self a6)
      rwa [hdart3] at h
    exact pm12k6rCaseA_p35 (u := vv a6) (y1 := vv (a6 + 1)) (w := vv (a6 + 2))
      (x3 := vv (a6 + 3)) (v4 := vv (a6 + 4)) (v5 := vv (a6 + 5))
      hax0 (hvne a6) (hvne (a6 + 2)) (hvne (a6 + 1)) (hvne (a6 + 3))
      (hvne (a6 + 4)) (hvne (a6 + 5))
      (by rw [← hu6]; exact hUax) (by rw [← hw6]; exact hWax)
      hy1r hy1o ht1p hx3r hx3o ht3 hv4r hv4o ht4 hv5r hv5o ht5
      (hann a6).1 (hann a6).2 (hann (a6 + 2)).1 (hann (a6 + 2)).2
      (hann (a6 + 3)).1 (hann (a6 + 3)).2 (hann (a6 + 4)).1 (hann (a6 + 4)).2
      (hann (a6 + 5)).1 (hann (a6 + 5)).2
      hduwv hdguwv hdwx hdxv hdvv hdvu hdwv4 hdwv5
      r01w r01v5 r12u r12x3 r12v4 r12v5 r34w r34y r45y r50w r23u
  · -- ===== witness = vv (a6 + 3): the full CASE-B branch =====
    have hxm6 : xm = vv (a6 + 3) := by
      rw [hxm, ← hdance6 (q % 6 + 1)]
      have e1 : (q % 6 + 1) % 6 = (a6 + 3) % 6 := by rw [hq6]; omega
      rw [e1, hdance6 (a6 + 3)]
    have hxoff' : ((vv (a6 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm6] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 1)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (a6 + 3)
    have hx3dot : ((vv (a6 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t3 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (a6 + 3) : V3) : Fin 3 → ℝ)
          = ((x3' : V3) : Fin 3 → ℝ) + t3 • (ax : Fin 3 → ℝ) from
          by rw [hx3r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hx3o, zero_add]
    have ht3p : (0:ℝ) < t3 := by
      have hne : t3 ≠ 0 := by
        intro hz
        rw [hx3dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht3 (Ne.symm hne)
    have r01w : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((vv (a6 + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ) := by
      rw [hu6, hw6]
      exact hread a6 (vv (a6 + 2)) (Set.mem_range_self (a6 + 2))
    have r23u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((vv (a6 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ) := by
      rw [hw6, ← hdart3, hu6]
      exact hread (a6 + 2) (vv a6) (Set.mem_range_self a6)
    have r23y : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((vv (a6 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a6 + 1) : V3) : Fin 3 → ℝ) := by
      rw [hw6, ← hdart3]
      exact hread (a6 + 2) (vv (a6 + 1)) (Set.mem_range_self (a6 + 1))
    by_cases hy1P : ((vv (a6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0
    · -- y1 in-plane: the W3c2 corner piece
      have hdA' : dist u (vv (a6 + 1)) ≤ cstab := by
        have h := pm12EdgeLeCstab_p35 hscs hBB hk4 a6
        rwa [← hu6] at h
      have hdB' : dist (vv (a6 + 1)) w ≤ cstab := by
        have h := pm12EdgeLeCstab_p35 hscs hBB hk4 (a6 + 1)
        rwa [hdart2, ← hw6] at h
      have hduy' : (2:ℝ) ≤ dist u (vv (a6 + 1)) := by
        have h := pm12EdgeGe2_p35 hscs hBB hk0 a6
        rwa [← hu6] at h
      have hdyw' : (2:ℝ) ≤ dist (vv (a6 + 1)) w := by
        have h := pm12EdgeGe2_p35 hscs hBB hk0 (a6 + 1)
        rwa [hdart2, ← hw6] at h
      exact pm12w3c2CornerY1_p35 (u := u) (w := w) (y1 := vv (a6 + 1))
        (x3 := vv (a6 + 3))
        hax0 (by rw [hu6]; exact hvne a6) (by rw [hw6]; exact hvne (a6 + 2))
        (hvne (a6 + 1)) hUax hWax hy1P
        (by rw [hu6]; exact (hann a6).1) (by rw [hu6]; exact (hann a6).2)
        (by rw [hw6]; exact (hann (a6 + 2)).1)
        (by rw [hw6]; exact (hann (a6 + 2)).2)
        (hann (a6 + 1)).1 (hann (a6 + 1)).2
        hdist hdiagUW hdA' hduy' hdB' hdyw'
        hx3r hx3o ht3p r23u r23y
    · -- y1 lifted: the y1-high leaf
      have hy1dot : ((vv (a6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
          = t1 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
        rw [show ((vv (a6 + 1) : V3) : Fin 3 → ℝ)
            = ((y1' : V3) : Fin 3 → ℝ) + t1 • (ax : Fin 3 → ℝ) from
            by rw [hy1r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
      have ht1p : (0:ℝ) < t1 := by
        have hne : t1 ≠ 0 := by
          intro hz
          rw [hy1dot, hz, zero_mul] at hy1P
          exact hy1P rfl
        exact lt_of_le_of_ne ht1 (Ne.symm hne)
      exact pm12k6rCaseBHigh_p35 (u := u) (y1 := vv (a6 + 1)) (w := w)
        (x3 := vv (a6 + 3))
        hax0 (by rw [hu6]; exact hvne a6) (by rw [hw6]; exact hvne (a6 + 2))
        (hvne (a6 + 1)) (hvne (a6 + 3)) hUax hWax hy1r hy1o ht1p hx3r hx3o ht3p
        (by rw [hu6]; exact (hann a6).1) (by rw [hu6]; exact (hann a6).2)
        (by rw [hw6]; exact (hann (a6 + 2)).1)
        (by rw [hw6]; exact (hann (a6 + 2)).2)
        hdist hdiagUW r01w r23u

set_option maxHeartbeats 20000000 in
/-- (pm12 k6d2-rest) **THE `d = 4` SLOT RETIREMENT**: the `hG6k6d2` slot
shape verbatim over the fixed premise `q % 6 = (p % 6 + 4) % 6` (the tree's
`hgap4` at the `d = 4` branch), consumed under the index relabeling
`j := q % 6`: the relabeled diagonal `(vv (q % 6), vv (q % 6 + 2))` IS the
capped pair `(w, u)` (since `(q % 6 + 2) % 6 = p % 6`), the relabeled edges
are the ring edges at `a+4` / `a+5`, and the axis stays the dart-`j` axis
(the fan half-space reads and the span orthogonality are index-free).  The
`Or.inr` witness `vv (q % 6 + 1)` is the relabeled `y1` (case-A leaf); the
`Or.inl` witness `vv (p % 6 + 1) = vv (q % 6 + 3)` is the relabeled `x3`
(full case-B branch). -/
theorem pm12k6rCloseD4_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk6 : s.k = 6) (hgap4 : q % 6 = (p % 6 + 4) % 6)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hupR : ∀ y ∈ Set.range vv, (0:ℝ) ≤
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ))
    (hwit : ∃ xm : V3, (xm = vv (p % 6 + 1) ∨ xm = vv (q % 6 + 1)) ∧
      ¬((xm : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) = 0)) :
    False := by
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk4 : 4 ≤ s.k := by rw [hk6]; omega
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hvne : ∀ i : ℕ, vv i ≠ (0:V3) := fun i => pm12Ne0_p35 hBB i
  have hann : ∀ i : ℕ, (2:ℝ) ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := fun i =>
    pm12Annulus_p35 hBB i
  have hper6 : Periodic vv 6 := by rw [← hk6]; exact hper
  have hdance6 : ∀ m : ℕ, vv (m % 6) = vv m := fun m => pm12ResDance_p35 hper6 m
  have hap : p % s.k < s.k := Nat.mod_lt _ hk0
  have hbq : q % s.k < s.k := Nat.mod_lt _ hk0
  have hdiagge : (2:ℝ) ≤ dist (vv (p % s.k)) (vv (q % s.k)) :=
    pm12ChordGe2_p35 hscs hBB hap hbq hdiag.1
  have hdiagUW : (2:ℝ) ≤ dist u w := by
    rw [← hp, ← hq]
    exact hdiagge
  obtain ⟨cu, du, hcu⟩ := hu
  obtain ⟨cw, dw, hcw⟩ := hw
  have hUax : (u : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcu
  have hWax : (w : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcw
  set ax : V3 := (WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) with haxdef
  have hcoe : ((ax : V3) : Fin 3 → ℝ) = (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) := rfl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
  have hncab : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hax0 : ax ≠ (0:V3) := by
    rw [haxdef]
    exact pmNormalAxisNe_p35 (hvne j) hncab
  have hupU : ∀ l : ℕ, (0:ℝ) ≤ (vv l : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) := by
    intro l
    rw [dotProduct_comm]
    exact hupR (vv l) (Set.mem_range_self l)
  -- ring bookkeeping (k = 6), relabeled frame b6 := q % 6
  have ha6lt : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hq6 : vv (q % 6) = w := by rw [← hk6]; exact hq
  have hq2 : (q % 6 + 2) % 6 = p % 6 := by rw [hgap4]; omega
  have hwq2 : vv (q % 6 + 2) = u := by
    rw [← hdance6 (q % 6 + 2), hq2, ← hp, hk6]
  have hx3q : vv (p % 6 + 1) = vv (q % 6 + 3) := by
    rw [← hdance6 (p % 6 + 1), ← hdance6 (q % 6 + 3)]
    have e2 : (q % 6 + 3) % 6 = (p % 6 + 1) % 6 := by rw [hgap4]; omega
    rw [e2]
  have hjump : ∀ m n : ℕ, m % 6 ≠ n % 6 → (2:ℝ) ≤ dist (vv m) (vv n) := by
    intro m n hne
    have hm : m % 6 < 6 := Nat.mod_lt _ (by rw [← hk6]; exact hk0)
    have hn : n % 6 < 6 := Nat.mod_lt _ (by rw [← hk6]; exact hk0)
    have h := pm12ChordGe2_p35 hscs hBB (i := m % 6) (j := n % 6)
      (by rw [hk6]; exact hm) (by rw [hk6]; exact hn) hne
    rwa [hdance6 m, hdance6 n] at h
  have hread := fun (i : ℕ) (z : V3) (hz : z ∈ Set.range vv) =>
    pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i z hz
  -- the dart-successor normalizations
  have hdart1 : vv (q % 6 + 1 + 1) = vv (q % 6 + 2) := congrArg vv (by omega)
  have hdart2 : vv (q % 6 + 2 + 1) = vv (q % 6 + 3) := congrArg vv (by omega)
  have hdart3 : vv (q % 6 + 3 + 1) = vv (q % 6 + 4) := congrArg vv (by omega)
  have hdart4 : vv (q % 6 + 4 + 1) = vv (q % 6 + 5) := congrArg vv (by omega)
  have hdart5 : vv (q % 6 + 5 + 1) = vv (q % 6 + 6) := congrArg vv (by omega)
  have hx6 : vv (q % 6 + 6) = vv (q % 6) := by
    have hz : q % 6 + 6 = q % 6 + 6 * 1 := by rw [Nat.mul_one]
    conv_lhs => rw [hz]
    exact pmOrthoPeriodicShift_p35 hper6 (q % 6) 1
  obtain ⟨xm, hxm, hxoff⟩ := hwit
  rcases hxm with hxm | hxm
  · -- ===== Or.inl: xm = vv (p % 6 + 1) = vv (q % 6 + 3): relabeled x3 — CASE B =====
    have hxoff' : ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm] at hxoff
      rw [hx3q] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (q % 6 + 1)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (q % 6 + 3)
    have hx3dot : ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t3 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ)
          = ((x3' : V3) : Fin 3 → ℝ) + t3 • (ax : Fin 3 → ℝ) from
          by rw [hx3r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hx3o, zero_add]
    have ht3p : (0:ℝ) < t3 := by
      have hne : t3 ≠ 0 := by
        intro hz
        rw [hx3dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht3 (Ne.symm hne)
    have r01w : (0:ℝ) ≤ (crossProduct ((vv (q % 6) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ) :=
      hread (q % 6) (vv (q % 6 + 2)) (Set.mem_range_self (q % 6 + 2))
    have r23u : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 2) (vv (q % 6)) (Set.mem_range_self (q % 6))
      rwa [hdart2] at h
    have r23y : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 2) (vv (q % 6 + 1)) (Set.mem_range_self (q % 6 + 1))
      rwa [hdart2] at h
    by_cases hy1P : ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0
    · -- relabeled y1 in-plane: the W3c2 corner piece
      have hdA' : dist (vv (q % 6)) (vv (q % 6 + 1)) ≤ cstab :=
        pm12EdgeLeCstab_p35 hscs hBB hk4 (q % 6)
      have hdB' : dist (vv (q % 6 + 1)) (vv (q % 6 + 2)) ≤ cstab := by
        have h := pm12EdgeLeCstab_p35 hscs hBB hk4 (q % 6 + 1)
        rwa [hdart1] at h
      have hduwv : dist (vv (q % 6)) (vv (q % 6 + 2)) ≤ cstab := by
        rw [hq6, hwq2, dist_comm]
        exact hdist
      have hdguwv : (2:ℝ) ≤ dist (vv (q % 6)) (vv (q % 6 + 2)) := by
        rw [hq6, hwq2, dist_comm]
        exact hdiagUW
      exact pm12w3c2CornerY1_p35 (u := vv (q % 6)) (w := vv (q % 6 + 2))
        (y1 := vv (q % 6 + 1)) (x3 := vv (q % 6 + 3))
        hax0 (hvne (q % 6)) (hvne (q % 6 + 2)) (hvne (q % 6 + 1))
        (by rw [hq6]; exact hWax) (by rw [hwq2]; exact hUax) hy1P
        (hann (q % 6)).1 (hann (q % 6)).2 (hann (q % 6 + 2)).1
        (hann (q % 6 + 2)).2 (hann (q % 6 + 1)).1 (hann (q % 6 + 1)).2
        hduwv hdguwv hdA' (pm12EdgeGe2_p35 hscs hBB hk0 (q % 6))
        hdB' (pm12EdgeGe2_p35 hscs hBB hk0 (q % 6 + 1))
        hx3r hx3o ht3p r23u r23y
    · -- relabeled y1 lifted: the y1-high leaf
      have hy1dot : ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
          = t1 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
        rw [show ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ)
            = ((y1' : V3) : Fin 3 → ℝ) + t1 • (ax : Fin 3 → ℝ) from
            by rw [hy1r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
      have ht1p : (0:ℝ) < t1 := by
        have hne : t1 ≠ 0 := by
          intro hz
          rw [hy1dot, hz, zero_mul] at hy1P
          exact hy1P rfl
        exact lt_of_le_of_ne ht1 (Ne.symm hne)
      have hduwv : dist (vv (q % 6)) (vv (q % 6 + 2)) ≤ cstab := by
        rw [hq6, hwq2, dist_comm]
        exact hdist
      have hdguwv : (2:ℝ) ≤ dist (vv (q % 6)) (vv (q % 6 + 2)) := by
        rw [hq6, hwq2, dist_comm]
        exact hdiagUW
      exact pm12k6rCaseBHigh_p35 (u := vv (q % 6)) (y1 := vv (q % 6 + 1))
        (w := vv (q % 6 + 2)) (x3 := vv (q % 6 + 3))
        hax0 (hvne (q % 6)) (hvne (q % 6 + 2)) (hvne (q % 6 + 1))
        (hvne (q % 6 + 3))
        (by rw [hq6]; exact hWax) (by rw [hwq2]; exact hUax)
        hy1r hy1o ht1p hx3r hx3o ht3p
        (hann (q % 6)).1 (hann (q % 6)).2 (hann (q % 6 + 2)).1
        (hann (q % 6 + 2)).2
        hduwv hdguwv r01w r23u
  · -- ===== Or.inr: xm = vv (q % 6 + 1): relabeled y1 — the CASE-A leaf =====
    have hxoff' : ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (q % 6 + 1)
    have hy1dot : ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t1 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ)
          = ((y1' : V3) : Fin 3 → ℝ) + t1 • (ax : Fin 3 → ℝ) from
          by rw [hy1r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
    have ht1p : (0:ℝ) < t1 := by
      have hne : t1 ≠ 0 := by
        intro hz
        rw [hy1dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht1 (Ne.symm hne)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (q % 6 + 3)
    obtain ⟨v4', t4, hv4r, hv4o, ht4⟩ := pm12ProjWit_p35 hax0 hupU (q % 6 + 4)
    obtain ⟨v5', t5, hv5r, hv5o, ht5⟩ := pm12ProjWit_p35 hax0 hupU (q % 6 + 5)
    -- the windows in the relabeled vv-form
    have hduwv : dist (vv (q % 6)) (vv (q % 6 + 2)) ≤ cstab := by
      rw [hq6, hwq2, dist_comm]
      exact hdist
    have hdguwv : (2:ℝ) ≤ dist (vv (q % 6)) (vv (q % 6 + 2)) := by
      rw [hq6, hwq2, dist_comm]
      exact hdiagUW
    have hdwx : (2:ℝ) ≤ dist (vv (q % 6 + 2)) (vv (q % 6 + 3)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (q % 6 + 2)
    have hdxv : (2:ℝ) ≤ dist (vv (q % 6 + 3)) (vv (q % 6 + 4)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (q % 6 + 3)
    have hdvv : (2:ℝ) ≤ dist (vv (q % 6 + 4)) (vv (q % 6 + 5)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (q % 6 + 4)
    have hdvu : (2:ℝ) ≤ dist (vv (q % 6 + 5)) (vv (q % 6)) := by
      have h := pm12EdgeGe2_p35 hscs hBB hk0 (q % 6 + 5)
      rwa [hdart5, hx6] at h
    have hdwv4 : (2:ℝ) ≤ dist (vv (q % 6 + 2)) (vv (q % 6 + 4)) :=
      hjump (q % 6 + 2) (q % 6 + 4) (by omega)
    have hdwv5 : (2:ℝ) ≤ dist (vv (q % 6 + 2)) (vv (q % 6 + 5)) :=
      hjump (q % 6 + 2) (q % 6 + 5) (by omega)
    -- the eleven fan reads
    have r01w := hread (q % 6) (vv (q % 6 + 2)) (Set.mem_range_self (q % 6 + 2))
    have r01v5 := hread (q % 6) (vv (q % 6 + 5)) (Set.mem_range_self (q % 6 + 5))
    have r12u : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 1) (vv (q % 6)) (Set.mem_range_self (q % 6))
      rwa [hdart1] at h
    have r12x3 : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 1) (vv (q % 6 + 3)) (Set.mem_range_self (q % 6 + 3))
      rwa [hdart1] at h
    have r12v4 : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 4) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 1) (vv (q % 6 + 4)) (Set.mem_range_self (q % 6 + 4))
      rwa [hdart1] at h
    have r12v5 : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 5) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 1) (vv (q % 6 + 5)) (Set.mem_range_self (q % 6 + 5))
      rwa [hdart1] at h
    have r34w : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 4) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 5) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 4) (vv (q % 6 + 2)) (Set.mem_range_self (q % 6 + 2))
      rwa [hdart4] at h
    have r34y : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 4) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 3) (vv (q % 6 + 1)) (Set.mem_range_self (q % 6 + 1))
      rwa [hdart3] at h
    have r45y : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 4) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 5) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 4) (vv (q % 6 + 1)) (Set.mem_range_self (q % 6 + 1))
      rwa [hdart4] at h
    have r50w : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 5) : V3) : Fin 3 → ℝ)
        ((vv (q % 6) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 5) (vv (q % 6 + 2)) (Set.mem_range_self (q % 6 + 2))
      rwa [hdart5, hx6] at h
    have r23u : (0:ℝ) ≤ (crossProduct ((vv (q % 6 + 2) : V3) : Fin 3 → ℝ)
        ((vv (q % 6 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 6) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 6 + 2) (vv (q % 6)) (Set.mem_range_self (q % 6))
      rwa [hdart2] at h
    exact pm12k6rCaseA_p35 (u := vv (q % 6)) (y1 := vv (q % 6 + 1))
      (w := vv (q % 6 + 2)) (x3 := vv (q % 6 + 3)) (v4 := vv (q % 6 + 4))
      (v5 := vv (q % 6 + 5))
      hax0 (hvne (q % 6)) (hvne (q % 6 + 2)) (hvne (q % 6 + 1))
      (hvne (q % 6 + 3)) (hvne (q % 6 + 4)) (hvne (q % 6 + 5))
      (by rw [hq6]; exact hWax) (by rw [hwq2]; exact hUax)
      hy1r hy1o ht1p hx3r hx3o ht3 hv4r hv4o ht4 hv5r hv5o ht5
      (hann (q % 6)).1 (hann (q % 6)).2 (hann (q % 6 + 2)).1
      (hann (q % 6 + 2)).2 (hann (q % 6 + 3)).1 (hann (q % 6 + 3)).2
      (hann (q % 6 + 4)).1 (hann (q % 6 + 4)).2 (hann (q % 6 + 5)).1
      (hann (q % 6 + 5)).2
      hduwv hdguwv hdwx hdxv hdvv hdvu hdwv4 hdwv5
      r01w r01v5 r12u r12x3 r12v4 r12v5 r34w r34y r45y r50w r23u
/-! ## planemiss12 wave k5tree-w1 (pm12-k5tree-w1, 2026-10-28)

Retiring the LAST open slot of `pm12HrootTree_p35` — `hG6k5` (the `k = 5`,
`d ∈ {2, 3}` off-plane-witness residual).  The two slot-shaped site consumers
below follow the `pm12k6rCloseD2/D4_p35` template verbatim (same fixed face
`hscs hdiag hdist hp hq hBB hE hFF` plus the branch gap premise, then the
`hG6k5` conclusion shape VERBATIM: `∀ j'`, the two span premises, the fan
half-space, the witness existence with BOTH disjuncts):

* `pm12k5tCaseA_p35` — the `k = 5` CASE-A witness leaf (witness `vv (a+1)`
  strictly off the dart plane; port of `pm12k6rCaseA_p35` to the ring
  QUINTUPLE `u, y1, w, x3, v4` — the sixth point of the `k = 6` ring IS `u`
  here, so the fourth chain step and the `(v5, u)` tiers drop out).  Tiers:
  `t4 > 0` — the dart `(v4, u)` (tail lifted) read at `w` complements to
  `pi <= azim w u` against `azim w u <= pi`; `t4 = 0, t3 > 0` — the dart
  `(w, x3)` (head lifted) at `u` pins `pi <= azim w u`; `t3 = t4 = 0` — the
  ORDER-FREE additive chain over the three capped edges `w -> x3 -> v4 -> u`
  forces `3 * alpha0 <= azim w u <= beta0 < 3 * alpha0` (stack constant
  `pm12w3cBetaLt3Alpha_p35`).  Zero new numerics;
* `pm12k5tCloseD2_p35` — the `d = 2` retirement over `hgap2 : q % 5 =
  (p % 5 + 2) % 5`.  The `Or.inl` witness `vv (p % 5 + 1)` instantiates the
  case-A leaf at the ring quintuple in `vv`-form; the `Or.inr` witness
  `vv (q % 5 + 1) = vv (a5 + 3)` instantiates the k6d2-rest FULL case-B
  branch `pm12k6rCaseBFull_p35` (which reads no further ring height);
* `pm12k5tCloseD3_p35` — the `d = 3` retirement over `hgap3 : q % 5 =
  (p % 5 + 3) % 5`, consumed under the index relabeling `j' := q % 5`: the
  relabeled diagonal `(vv (q % 5), vv (q % 5 + 2))` IS the capped pair
  `(w, u)` (since `(q % 5 + 2) % 5 = p % 5`), and the relabeled ring
  quintuple is `(w, vv (q % 5 + 1), u, vv (q % 5 + 3), vv (q % 5 + 4))` with
  `vv (q % 5 + 3) = vv (p % 5 + 1)` and `vv (q % 5 + 4) = vv (a5 + 2)`.
  The `Or.inr` witness `vv (q % 5 + 1)` is the relabeled `y1` (case-A leaf);
  the `Or.inl` witness `vv (p % 5 + 1) = vv (q % 5 + 3)` is the relabeled
  `x3` (full case-B branch: corner piece / y1-high leaf).

Certificate note: the only numeric collapse is the tier-3 chain
`beta0 < 3 * alpha0 <= azim w u` against `azim w u <= beta0` (margin
`3 * alpha0 - beta0 ≈ 42.6°`, inherited from the stack constant); the other
tiers are exact `pi` sandwiches killed by the W3a ray-distance falsifier.
Item 3 (both ring witnesses in-plane) never reaches the slot — the tree's
`pmOrthoTriCstabKill_p35` lines cover it.  Insertion point: after the
k6d2-rest block, before the W4a docstring (all consumers compiled above;
the G7 tree below consumes the two retirement pieces). -/

set_option maxHeartbeats 20000000 in
/-- (pm12 k5tree-w1) **THE `k = 5` CASE-A WITNESS LEAF**: `u, w` in the dart
plane, the witness `y1 = y1' + t1 • ax` strictly lifted, and the two free
ring points `x3, v4` with heights `t3, t4 >= 0` (the `k = 5` ring is
`u, y1, w, x3, v4`, back to `u`).  Tier 1 (`t4 > 0`): the dart `(v4, u)`
(tail lifted) read at `w` gives `azim u w <= pi`, so the complement forces
`pi <= azim w u` — equal to its `<= pi` cap, and the antipodal diagonal dies
by the W3a ray-distance falsifier.  Tier 2 (`t4 = 0`, `t3 > 0`): the dart
`(w, x3)` (head lifted) at `u` gives `pi <= azim w u` against the same cap.
Tier 3 (`t3 = t4 = 0`): all of `x3, v4` in the plane — the order-free
additive chain over the three capped edges `w -> x3 -> v4 -> u` (each step
`<= pi` by a lifted-witness read, three of them transported through
`pmDetCyc`) forces `azim w u >= 3 * alpha0` while the diagonal window caps
it by `beta0 < 3 * alpha0`. -/
private theorem pm12k5tCaseA_p35 {ax u y1 y1' w x3 x3' v4 v4' : V3}
    {t1 t3 t4 : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3)) (hy0 : y1 ≠ (0:V3))
    (hx30 : x3 ≠ (0:V3)) (hv40 : v4 ≠ (0:V3))
    (hU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (hy1 : y1 = y1' + t1 • ax)
    (hy1o : ((y1' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht1 : (0:ℝ) < t1)
    (hx3 : x3 = x3' + t3 • ax)
    (hx3o : ((x3' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht3 : (0:ℝ) ≤ t3)
    (hv4 : v4 = v4' + t4 • ax)
    (hv4o : ((v4' : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0)
    (ht4 : (0:ℝ) ≤ t4)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hx32 : (2:ℝ) ≤ ‖x3‖) (hx3a : ‖x3‖ ≤ 2 * h0)
    (hv42 : (2:ℝ) ≤ ‖v4‖) (hv4a : ‖v4‖ ≤ 2 * h0)
    (hduw : dist u w ≤ cstab) (hdguw : (2:ℝ) ≤ dist u w)
    (hdwx : (2:ℝ) ≤ dist w x3)
    (hdxv : (2:ℝ) ≤ dist x3 v4)
    (hdvu : (2:ℝ) ≤ dist v4 u)
    (hdwv4 : (2:ℝ) ≤ dist w v4)
    (r01v4 : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((y1 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v4 : V3) : Fin 3 → ℝ))
    (r12u : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ))
    (r12x3 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((x3 : V3) : Fin 3 → ℝ))
    (r12v4 : (0:ℝ) ≤ (crossProduct ((y1 : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v4 : V3) : Fin 3 → ℝ))
    (r34w : (0:ℝ) ≤ (crossProduct ((v4 : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ))
    (r34y : (0:ℝ) ≤ (crossProduct ((x3 : V3) : Fin 3 → ℝ)
        ((v4 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ))
    (r23u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ)) :
    False := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  -- the diagonal's capped azimuth window
  have hwuπ : azim 0 ax w u ≤ Real.pi :=
    pm12w4cDartHighTail_p35 hax0 hw0 hu0 hW hU hy1 hy1o ht1 hncw hncu
      hw2 hwa hu2 hua (by rw [dist_comm]; exact hdguw) r12u
  have hwune : azim 0 ax w u ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hw0 hu0 hncw hncu hW hU hw2 hwa hu2 hua
      (by rw [dist_comm]; exact hdguw)
  have hcosfar := pmAzimOrthoFarCos_p35 hax0 hw0 hu0 hncw hncu hW hU hw2 hwa
    hu2 hua (by rw [dist_comm]; exact hduw)
  have hwuβ : azim 0 ax w u ≤ Real.arccos (-(10601 / 80000)) := by
    have h1 := Real.arccos_le_arccos hcosfar
    rwa [Real.arccos_cos (azim_nonneg 0 ax w u) hwuπ] at h1
  by_cases hv4z : t4 = 0
  · -- ===== tiers 2 / 3: v4 in the plane =====
    have hV4 : ((v4 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
      rw [show ((v4 : V3) : Fin 3 → ℝ)
          = ((v4' : V3) : Fin 3 → ℝ) + t4 • ((ax : V3) : Fin 3 → ℝ) from
          by rw [hv4]; rfl, hv4z, zero_smul, add_zero]
      exact hv4o
    have hncv4 := pmAxisOrthoNC_p35 hax0 hv40 hV4
    by_cases hx3z : t3 = 0
    · -- ===== tier 3: x3 in the plane — the three-step chain =====
      have hX3 : ((x3 : V3) : Fin 3 → ℝ) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0 := by
        rw [show ((x3 : V3) : Fin 3 → ℝ)
            = ((x3' : V3) : Fin 3 → ℝ) + t3 • ((ax : V3) : Fin 3 → ℝ) from
            by rw [hx3]; rfl, hx3z, zero_smul, add_zero]
        exact hx3o
      have hncx3 := pmAxisOrthoNC_p35 hax0 hx30 hX3
      -- the three step pins `<= pi` (two transported through `pmDetCyc`)
      have hwxπ : azim 0 ax w x3 ≤ Real.pi :=
        pm12w4cDartHighTail_p35 hax0 hw0 hx30 hW hX3 hy1 hy1o ht1 hncw hncx3
          hw2 hwa hx32 hx3a hdwx r12x3
      have hwv4π : azim 0 ax w v4 ≤ Real.pi :=
        pm12w4cDartHighTail_p35 hax0 hw0 hv40 hW hV4 hy1 hy1o ht1 hncw hncv4
          hw2 hwa hv42 hv4a hdwv4 r12v4
      have hxvπ : azim 0 ax x3 v4 ≤ Real.pi := by
        have hc : (crossProduct ((x3 : V3) : Fin 3 → ℝ)
              ((v4 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((y1 : V3) : Fin 3 → ℝ)
            = (crossProduct ((y1 : V3) : Fin 3 → ℝ)
              ((x3 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((v4 : V3) : Fin 3 → ℝ) := by
          rw [pmDetCyc_p35, pmDetCyc_p35]
        rw [hc] at r34y
        exact pm12w4cDartHighTail_p35 hax0 hx30 hv40 hX3 hV4 hy1 hy1o ht1
          hncx3 hncv4 hx32 hx3a hv42 hv4a hdxv r34y
      have hvuπ : azim 0 ax v4 u ≤ Real.pi := by
        have hge : Real.pi ≤ azim 0 ax u v4 :=
          pm12w4cDartHighHead_p35 hax0 hu0 hv40 hU hV4 hy1 hy1o ht1 hncu hncv4
            hu2 hua hv42 hv4a (by rw [dist_comm]; exact hdvu) r01v4
        have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := u) (w2 := v4)
          hncu hncv4
        have hne : azim 0 ax u v4 ≠ 0 :=
          pmOrthoTriAzimNe0_p35 hax0 hu0 hv40 hncu hncv4 hU hV4 hu2 hua hv42
            hv4a (by rw [dist_comm]; exact hdvu)
        rw [if_neg hne] at hcomp
        linarith
      -- the order-free additive chain over the three capped edges
      have hwzne : azim 0 ax w x3 ≠ 0 :=
        pmOrthoTriAzimNe0_p35 hax0 hw0 hx30 hncw hncx3 hW hX3 hw2 hwa hx32
          hx3a hdwx
      have hwv4ne : azim 0 ax w v4 ≠ 0 :=
        pmOrthoTriAzimNe0_p35 hax0 hw0 hv40 hncw hncv4 hW hV4 hw2 hwa hv42
          hv4a hdwv4
      obtain ⟨_, hc1⟩ := pm12w3bChainLe_p35 hax0 hw0 hx30 hv40 hW hX3 hV4
        hwxπ hwv4π hxvπ hwzne hwv4ne
      obtain ⟨_, hc2⟩ := pm12w3bChainLe_p35 hax0 hw0 hv40 hu0 hW hV4 hU
        hwv4π hwuπ hvuπ hwv4ne hwune
      -- the three alpha floors and the collapse
      have g1 := pmOrthoStepGeA_p35 hax0 hw0 hx30 hncw hncx3 hW hX3 hw2 hwa
        hx32 hx3a hdwx
      have g2 := pmOrthoStepGeA_p35 hax0 hx30 hv40 hncx3 hncv4 hX3 hV4 hx32
        hx3a hv42 hv4a hdxv
      have g3 := pmOrthoStepGeA_p35 hax0 hv40 hu0 hncv4 hncu hV4 hU hv42 hv4a
        hu2 hua hdvu
      have hβ := pm12w3cBetaLt3Alpha_p35
      have hsum : 3 * Real.arccos (2719 / 3969) ≤ azim 0 ax w u := by
        rw [hc2, hc1]
        linarith
      exact absurd hwuβ (by linarith)
    · -- ===== tier 2: x3 lifted — the dart (w, x3) at u =====
      have ht3p : (0:ℝ) < t3 := lt_of_le_of_ne ht3 (Ne.symm hx3z)
      have hwuge : Real.pi ≤ azim 0 ax w u :=
        pm12w4cDartHighHead_p35 hax0 hw0 hu0 hW hU hx3 hx3o ht3p hncw hncu
          hw2 hwa hu2 hua (by rw [dist_comm]; exact hdguw) r23u
      have hwueq : azim 0 ax w u = Real.pi := le_antisymm hwuπ hwuge
      have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := w) (w2 := u)
        hncw hncu
      rw [if_neg hwune] at hcomp
      have huwπ : azim 0 ax u w = Real.pi := by linarith [hcomp, hwueq]
      exact pm12w3aRayDistFalse_p35 hax0 hu0 hw0 hU hW hu2 hua hw2 hwa hdguw
        hduw (Or.inr huwπ)
  · -- ===== tier 1: v4 lifted — the dart (v4, u) at w =====
    have ht4p : (0:ℝ) < t4 := lt_of_le_of_ne ht4 (Ne.symm hv4z)
    have huwle : azim 0 ax u w ≤ Real.pi :=
      pm12w4cDartHighTail_p35 hax0 hu0 hw0 hU hW hv4 hv4o ht4p hncu hncw
        hu2 hua hw2 hwa hdguw r34w
    have hcuwne : azim 0 ax u w ≠ 0 :=
      pmOrthoTriAzimNe0_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua hw2 hwa hdguw
    have hcomp := azim_compl (z := (0:V3)) (w := ax) (w1 := u) (w2 := w)
      hncu hncw
    rw [if_neg hcuwne] at hcomp
    have hwuge : Real.pi ≤ azim 0 ax w u := by linarith
    have hwueq : azim 0 ax w u = Real.pi := le_antisymm hwuπ hwuge
    have huwπ : azim 0 ax u w = Real.pi := by linarith [hcomp, hwueq]
    exact pm12w3aRayDistFalse_p35 hax0 hu0 hw0 hU hW hu2 hua hw2 hwa hdguw
      hduw (Or.inr huwπ)

set_option maxHeartbeats 20000000 in
/-- (pm12 k5tree-w1) **THE `d = 2` SLOT RETIREMENT**: the `hG6k5` slot shape
verbatim over the fixed premise `q % 5 = (p % 5 + 2) % 5` (the tree's
`hgap2` at the `k = 5, d = 2` branch).  The `Or.inl` witness `vv (p % 5 + 1)`
instantiates the case-A leaf at the ring quintuple `vv a5, vv (a5 + 1), …,
vv (a5 + 4)` in `vv`-form; the `Or.inr` witness `vv (q % 5 + 1) = vv (a5 + 3)`
instantiates the full case-B branch `pm12k6rCaseBFull_p35` (witness as the
relabeled `x3`, `vv (a5 + 1)` free).  Item 3 (both witnesses in-plane) never
reaches the slot — the tree's `pmOrthoTriCstabKill_p35` line covers it. -/
theorem pm12k5tCloseD2_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk5 : s.k = 5) (hgap2 : q % 5 = (p % 5 + 2) % 5)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hupR : ∀ y ∈ Set.range vv, (0:ℝ) ≤
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ))
    (hwit : ∃ xm : V3, (xm = vv (p % 5 + 1) ∨ xm = vv (q % 5 + 1)) ∧
      ¬((xm : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) = 0)) :
    False := by
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk4 : 4 ≤ s.k := by rw [hk5]; omega
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hvne : ∀ i : ℕ, vv i ≠ (0:V3) := fun i => pm12Ne0_p35 hBB i
  have hann : ∀ i : ℕ, (2:ℝ) ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := fun i =>
    pm12Annulus_p35 hBB i
  have hper5 : Periodic vv 5 := by rw [← hk5]; exact hper
  have hdance5 : ∀ m : ℕ, vv (m % 5) = vv m := fun m => pm12ResDance_p35 hper5 m
  have hap : p % s.k < s.k := Nat.mod_lt _ hk0
  have hbq : q % s.k < s.k := Nat.mod_lt _ hk0
  have hdiagge : (2:ℝ) ≤ dist (vv (p % s.k)) (vv (q % s.k)) :=
    pm12ChordGe2_p35 hscs hBB hap hbq hdiag.1
  have hdiagUW : (2:ℝ) ≤ dist u w := by
    rw [← hp, ← hq]
    exact hdiagge
  obtain ⟨cu, du, hcu⟩ := hu
  obtain ⟨cw, dw, hcw⟩ := hw
  have hUax : (u : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcu
  have hWax : (w : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcw
  set ax : V3 := (WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) with haxdef
  have hcoe : ((ax : V3) : Fin 3 → ℝ) = (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) := rfl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
  have hncab : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hax0 : ax ≠ (0:V3) := by
    rw [haxdef]
    exact pmNormalAxisNe_p35 (hvne j) hncab
  have hupU : ∀ l : ℕ, (0:ℝ) ≤ (vv l : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) := by
    intro l
    rw [dotProduct_comm]
    exact hupR (vv l) (Set.mem_range_self l)
  -- ring bookkeeping (k = 5)
  have ha5lt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  set a5 := p % 5 with ha5d
  have hu5 : u = vv a5 := by rw [← hp, hk5, ← ha5d]
  have hq5 : q % 5 = (a5 + 2) % 5 := hgap2
  have hw5 : w = vv (a5 + 2) := by rw [← hq, hk5, hq5, hdance5 (a5 + 2)]
  have hjump : ∀ m n : ℕ, m % 5 ≠ n % 5 → (2:ℝ) ≤ dist (vv m) (vv n) := by
    intro m n hne
    have hm : m % 5 < 5 := Nat.mod_lt _ (by rw [← hk5]; exact hk0)
    have hn : n % 5 < 5 := Nat.mod_lt _ (by rw [← hk5]; exact hk0)
    have h := pm12ChordGe2_p35 hscs hBB (i := m % 5) (j := n % 5)
      (by rw [hk5]; exact hm) (by rw [hk5]; exact hn) hne
    rwa [hdance5 m, hdance5 n] at h
  have hread := fun (i : ℕ) (z : V3) (hz : z ∈ Set.range vv) =>
    pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i z hz
  -- the dart-successor normalizations
  have hdart2 : vv (a5 + 1 + 1) = vv (a5 + 2) := congrArg vv (by omega)
  have hdart3 : vv (a5 + 2 + 1) = vv (a5 + 3) := congrArg vv (by omega)
  have hdart4 : vv (a5 + 3 + 1) = vv (a5 + 4) := congrArg vv (by omega)
  have hdart5 : vv (a5 + 4 + 1) = vv (a5 + 5) := congrArg vv (by omega)
  have hx5 : vv (a5 + 5) = vv a5 := by
    have hz : a5 + 5 = a5 + 5 * 1 := by rw [Nat.mul_one]
    conv_lhs => rw [hz]
    exact pmOrthoPeriodicShift_p35 hper5 a5 1
  obtain ⟨xm, hxm, hxoff⟩ := hwit
  rcases hxm with hxm | hxm
  · -- ===== witness = vv (a5 + 1): the CASE-A leaf (points in vv-form) =====
    have hxoff' : ((vv (a5 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (a5 + 1)
    have hy1dot : ((vv (a5 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t1 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (a5 + 1) : V3) : Fin 3 → ℝ)
          = ((y1' : V3) : Fin 3 → ℝ) + t1 • (ax : Fin 3 → ℝ) from
          by rw [hy1r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
    have ht1p : (0:ℝ) < t1 := by
      have hne : t1 ≠ 0 := by
        intro hz
        rw [hy1dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht1 (Ne.symm hne)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (a5 + 3)
    obtain ⟨v4', t4, hv4r, hv4o, ht4⟩ := pm12ProjWit_p35 hax0 hupU (a5 + 4)
    -- the windows in vv-form
    have hduwv : dist (vv a5) (vv (a5 + 2)) ≤ cstab := by
      rw [← hu5, ← hw5]
      exact hdist
    have hdguwv : (2:ℝ) ≤ dist (vv a5) (vv (a5 + 2)) := by
      rw [← hu5, ← hw5]
      exact hdiagUW
    have hdwx : (2:ℝ) ≤ dist (vv (a5 + 2)) (vv (a5 + 3)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (a5 + 2)
    have hdxv : (2:ℝ) ≤ dist (vv (a5 + 3)) (vv (a5 + 4)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (a5 + 3)
    have hdvu : (2:ℝ) ≤ dist (vv (a5 + 4)) (vv a5) := by
      have h := pm12EdgeGe2_p35 hscs hBB hk0 (a5 + 4)
      rwa [hdart5, hx5] at h
    have hdwv4 : (2:ℝ) ≤ dist (vv (a5 + 2)) (vv (a5 + 4)) :=
      hjump (a5 + 2) (a5 + 4) (by omega)
    -- the seven fan reads (direct at the dart indices)
    have r01v4 := hread a5 (vv (a5 + 4)) (Set.mem_range_self (a5 + 4))
    have r12u : (0:ℝ) ≤ (crossProduct ((vv (a5 + 1) : V3) : Fin 3 → ℝ)
        ((vv (a5 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv a5 : V3) : Fin 3 → ℝ) := by
      have h := hread (a5 + 1) (vv a5) (Set.mem_range_self a5)
      rwa [hdart2] at h
    have r12x3 : (0:ℝ) ≤ (crossProduct ((vv (a5 + 1) : V3) : Fin 3 → ℝ)
        ((vv (a5 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a5 + 3) : V3) : Fin 3 → ℝ) := by
      have h := hread (a5 + 1) (vv (a5 + 3)) (Set.mem_range_self (a5 + 3))
      rwa [hdart2] at h
    have r12v4 : (0:ℝ) ≤ (crossProduct ((vv (a5 + 1) : V3) : Fin 3 → ℝ)
        ((vv (a5 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a5 + 4) : V3) : Fin 3 → ℝ) := by
      have h := hread (a5 + 1) (vv (a5 + 4)) (Set.mem_range_self (a5 + 4))
      rwa [hdart2] at h
    have r34w : (0:ℝ) ≤ (crossProduct ((vv (a5 + 4) : V3) : Fin 3 → ℝ)
        ((vv a5 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a5 + 2) : V3) : Fin 3 → ℝ) := by
      have h := hread (a5 + 4) (vv (a5 + 2)) (Set.mem_range_self (a5 + 2))
      rwa [hdart5, hx5] at h
    have r34y : (0:ℝ) ≤ (crossProduct ((vv (a5 + 3) : V3) : Fin 3 → ℝ)
        ((vv (a5 + 4) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a5 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (a5 + 3) (vv (a5 + 1)) (Set.mem_range_self (a5 + 1))
      rwa [hdart4] at h
    have r23u : (0:ℝ) ≤ (crossProduct ((vv (a5 + 2) : V3) : Fin 3 → ℝ)
        ((vv (a5 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv a5 : V3) : Fin 3 → ℝ) := by
      have h := hread (a5 + 2) (vv a5) (Set.mem_range_self a5)
      rwa [hdart3] at h
    exact pm12k5tCaseA_p35 (u := vv a5) (y1 := vv (a5 + 1)) (w := vv (a5 + 2))
      (x3 := vv (a5 + 3)) (v4 := vv (a5 + 4))
      hax0 (hvne a5) (hvne (a5 + 2)) (hvne (a5 + 1)) (hvne (a5 + 3))
      (hvne (a5 + 4))
      (by rw [← hu5]; exact hUax) (by rw [← hw5]; exact hWax)
      hy1r hy1o ht1p hx3r hx3o ht3 hv4r hv4o ht4
      (hann a5).1 (hann a5).2 (hann (a5 + 2)).1 (hann (a5 + 2)).2
      (hann (a5 + 3)).1 (hann (a5 + 3)).2 (hann (a5 + 4)).1 (hann (a5 + 4)).2
      hduwv hdguwv hdwx hdxv hdvu hdwv4
      r01v4 r12u r12x3 r12v4 r34w r34y r23u
  · -- ===== witness = vv (q % 5 + 1) = vv (a5 + 3): the full CASE-B branch =====
    have hxm5 : xm = vv (a5 + 3) := by
      rw [hxm, ← hdance5 (q % 5 + 1)]
      have e1 : (q % 5 + 1) % 5 = (a5 + 3) % 5 := by rw [hq5]; omega
      rw [e1, hdance5 (a5 + 3)]
    have hxoff' : ((vv (a5 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm5] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (a5 + 1)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (a5 + 3)
    have hx3dot : ((vv (a5 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t3 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (a5 + 3) : V3) : Fin 3 → ℝ)
          = ((x3' : V3) : Fin 3 → ℝ) + t3 • (ax : Fin 3 → ℝ) from
          by rw [hx3r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hx3o, zero_add]
    have ht3p : (0:ℝ) < t3 := by
      have hne : t3 ≠ 0 := by
        intro hz
        rw [hx3dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht3 (Ne.symm hne)
    -- the three reads (dart `a5` at `w`; dart `a5 + 2` at `u` and at `y1`)
    have r01w : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((vv (a5 + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ) := by
      rw [hu5, hw5]
      exact hread a5 (vv (a5 + 2)) (Set.mem_range_self (a5 + 2))
    have r23u : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((vv (a5 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ) := by
      rw [hw5, ← hdart3, hu5]
      exact hread (a5 + 2) (vv a5) (Set.mem_range_self a5)
    have r23y : (0:ℝ) ≤ (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((vv (a5 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (a5 + 1) : V3) : Fin 3 → ℝ) := by
      rw [hw5, ← hdart3]
      exact hread (a5 + 2) (vv (a5 + 1)) (Set.mem_range_self (a5 + 1))
    -- the two edge windows of the in-plane triangle
    have hdA' : dist u (vv (a5 + 1)) ≤ cstab := by
      have h := pm12EdgeLeCstab_p35 hscs hBB hk4 a5
      rwa [← hu5] at h
    have hdB' : dist (vv (a5 + 1)) w ≤ cstab := by
      have h := pm12EdgeLeCstab_p35 hscs hBB hk4 (a5 + 1)
      rwa [hdart2, ← hw5] at h
    have hduy' : (2:ℝ) ≤ dist u (vv (a5 + 1)) := by
      have h := pm12EdgeGe2_p35 hscs hBB hk0 a5
      rwa [← hu5] at h
    have hdyw' : (2:ℝ) ≤ dist (vv (a5 + 1)) w := by
      have h := pm12EdgeGe2_p35 hscs hBB hk0 (a5 + 1)
      rwa [hdart2, ← hw5] at h
    exact pm12k6rCaseBFull_p35 (u := u) (y1 := vv (a5 + 1)) (w := w)
      (x3 := vv (a5 + 3))
      hax0 (by rw [hu5]; exact hvne a5) (by rw [hw5]; exact hvne (a5 + 2))
      (hvne (a5 + 1)) (hvne (a5 + 3))
      hUax hWax hy1r hy1o ht1 hx3r hx3o ht3p
      (by rw [hu5]; exact (hann a5).1) (by rw [hu5]; exact (hann a5).2)
      (by rw [hw5]; exact (hann (a5 + 2)).1)
      (by rw [hw5]; exact (hann (a5 + 2)).2)
      (hann (a5 + 1)).1 (hann (a5 + 1)).2
      hdist hdiagUW hdA' hduy' hdB' hdyw'
      r01w r23u r23y

set_option maxHeartbeats 20000000 in
/-- (pm12 k5tree-w1) **THE `d = 3` SLOT RETIREMENT**: the `hG6k5` slot shape
verbatim over the fixed premise `q % 5 = (p % 5 + 3) % 5` (the tree's
`hgap3` at the `k = 5, d = 3` branch), consumed under the index relabeling
`j' := q % 5`: the relabeled diagonal `(vv (q % 5), vv (q % 5 + 2))` IS the
capped pair `(w, u)` (since `(q % 5 + 2) % 5 = p % 5`), and the relabeled
ring quintuple is `(w, vv (q % 5 + 1), u, vv (q % 5 + 3), vv (q % 5 + 4))`
with `vv (q % 5 + 3) = vv (p % 5 + 1)` (the `Or.inl` witness transport) and
`vv (q % 5 + 4) = vv (p % 5 + 2)`.  The `Or.inr` witness `vv (q % 5 + 1)` is
the relabeled `y1` (case-A leaf); the `Or.inl` witness is the relabeled `x3`
(full case-B branch: W3c2 corner piece / y1-high leaf). -/
theorem pm12k5tCloseD3_p35 {s : ScsV39} {p q : ℕ} {u w : V3}
    {E : Set (Set V3)} {FF : Set (V3 × V3)} {vv : ℕ → V3}
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hdist : dist u w ≤ cstab)
    (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
    (hBB : BBsV39 s vv)
    (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
    (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
    (hk5 : s.k = 5) (hgap3 : q % 5 = (p % 5 + 3) % 5)
    (j : ℕ)
    (hu : ∃ c d : ℝ, u - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hw : ∃ c d : ℝ, w - 0 = c • (vv j - 0) + d • (vv (j + 1) - 0))
    (hupR : ∀ y ∈ Set.range vv, (0:ℝ) ≤
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ (y : Fin 3 → ℝ))
    (hwit : ∃ xm : V3, (xm = vv (p % 5 + 1) ∨ xm = vv (q % 5 + 1)) ∧
      ¬((xm : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((vv j : V3) : Fin 3 → ℝ)
          ((vv (j + 1) : V3) : Fin 3 → ℝ)) = 0)) :
    False := by
  have hk3 : 3 ≤ s.k := hscs.2.1
  have hk4 : 4 ≤ s.k := by rw [hk5]; omega
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hper : Periodic vv s.k := hBB.2.1
  have hinj := vvInjAux_p35 s vv hscs hBB
  have hfan : ConvexLocalFan (Set.range vv) E FF := by
    rcases hBB.2.2.2 with hle | hcl
    · omega
    · rw [← hE, ← hFF]
      exact hcl
  have hvne : ∀ i : ℕ, vv i ≠ (0:V3) := fun i => pm12Ne0_p35 hBB i
  have hann : ∀ i : ℕ, (2:ℝ) ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 2 * h0 := fun i =>
    pm12Annulus_p35 hBB i
  have hper5 : Periodic vv 5 := by rw [← hk5]; exact hper
  have hdance5 : ∀ m : ℕ, vv (m % 5) = vv m := fun m => pm12ResDance_p35 hper5 m
  have hap : p % s.k < s.k := Nat.mod_lt _ hk0
  have hbq : q % s.k < s.k := Nat.mod_lt _ hk0
  have hdiagge : (2:ℝ) ≤ dist (vv (p % s.k)) (vv (q % s.k)) :=
    pm12ChordGe2_p35 hscs hBB hap hbq hdiag.1
  have hdiagUW : (2:ℝ) ≤ dist u w := by
    rw [← hp, ← hq]
    exact hdiagge
  obtain ⟨cu, du, hcu⟩ := hu
  obtain ⟨cw, dw, hcw⟩ := hw
  have hUax : (u : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcu
  have hWax : (w : Fin 3 → ℝ) ⬝ᵥ
      ((WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
        ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) = 0 :=
    pm12SpanDotCross_p35 hcw
  set ax : V3 := (WithLp.toLp 2 (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) : V3) with haxdef
  have hcoe : ((ax : V3) : Fin 3 → ℝ) = (crossProduct ((vv j : V3) : Fin 3 → ℝ)
      ((vv (j + 1) : V3) : Fin 3 → ℝ)) := rfl
  have hfan' : Kepler.Text.Fan.FAN 0 (Set.range vv) E := hfan.1.1
  have hncab : ¬ Collinear3 0 (vv j) (vv (j + 1)) :=
    Kepler.Text.Fan.fan_not_collinear hfan'
      (by rw [← hE]; exact Set.mem_range.mpr ⟨j, rfl⟩)
  have hax0 : ax ≠ (0:V3) := by
    rw [haxdef]
    exact pmNormalAxisNe_p35 (hvne j) hncab
  have hupU : ∀ l : ℕ, (0:ℝ) ≤ (vv l : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) := by
    intro l
    rw [dotProduct_comm]
    exact hupR (vv l) (Set.mem_range_self l)
  -- ring bookkeeping (k = 5), relabeled frame b5 := q % 5
  have hq5c : vv (q % 5) = w := by rw [← hk5]; exact hq
  have hq2 : (q % 5 + 2) % 5 = p % 5 := by rw [hgap3]; omega
  have hwq2 : vv (q % 5 + 2) = u := by
    rw [← hdance5 (q % 5 + 2), hq2, ← hp, hk5]
  have hx1q : vv (p % 5 + 1) = vv (q % 5 + 3) := by
    rw [← hdance5 (p % 5 + 1), ← hdance5 (q % 5 + 3)]
    have e2 : (q % 5 + 3) % 5 = (p % 5 + 1) % 5 := by rw [hgap3]; omega
    rw [e2]
  have hjump : ∀ m n : ℕ, m % 5 ≠ n % 5 → (2:ℝ) ≤ dist (vv m) (vv n) := by
    intro m n hne
    have hm : m % 5 < 5 := Nat.mod_lt _ (by rw [← hk5]; exact hk0)
    have hn : n % 5 < 5 := Nat.mod_lt _ (by rw [← hk5]; exact hk0)
    have h := pm12ChordGe2_p35 hscs hBB (i := m % 5) (j := n % 5)
      (by rw [hk5]; exact hm) (by rw [hk5]; exact hn) hne
    rwa [hdance5 m, hdance5 n] at h
  have hread := fun (i : ℕ) (z : V3) (hz : z ∈ Set.range vv) =>
    pmCrossGeDart_p35 hk3 hper hinj hE hFF hfan i z hz
  -- the dart-successor normalizations
  have hdart1 : vv (q % 5 + 1 + 1) = vv (q % 5 + 2) := congrArg vv (by omega)
  have hdart2 : vv (q % 5 + 2 + 1) = vv (q % 5 + 3) := congrArg vv (by omega)
  have hdart3 : vv (q % 5 + 3 + 1) = vv (q % 5 + 4) := congrArg vv (by omega)
  have hdart4 : vv (q % 5 + 4 + 1) = vv (q % 5 + 5) := congrArg vv (by omega)
  have hx5 : vv (q % 5 + 5) = vv (q % 5) := by
    have hz : q % 5 + 5 = q % 5 + 5 * 1 := by rw [Nat.mul_one]
    conv_lhs => rw [hz]
    exact pmOrthoPeriodicShift_p35 hper5 (q % 5) 1
  -- the relabeled diagonal window (witness-independent; both branches use it)
  have hduwv : dist (vv (q % 5)) (vv (q % 5 + 2)) ≤ cstab := by
    rw [hq5c, hwq2, dist_comm]
    exact hdist
  have hdguwv : (2:ℝ) ≤ dist (vv (q % 5)) (vv (q % 5 + 2)) := by
    rw [hq5c, hwq2, dist_comm]
    exact hdiagUW
  obtain ⟨xm, hxm, hxoff⟩ := hwit
  rcases hxm with hxm | hxm
  · -- ===== witness = vv (p % 5 + 1) = vv (q % 5 + 3): relabeled x3 — CASE B =====
    have hxoff' : ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm] at hxoff
      rw [hx1q] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (q % 5 + 1)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (q % 5 + 3)
    have hx3dot : ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t3 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ)
          = ((x3' : V3) : Fin 3 → ℝ) + t3 • (ax : Fin 3 → ℝ) from
          by rw [hx3r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hx3o, zero_add]
    have ht3p : (0:ℝ) < t3 := by
      have hne : t3 ≠ 0 := by
        intro hz
        rw [hx3dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht3 (Ne.symm hne)
    -- the three reads (dart `q % 5` at the relabeled `w`; dart `q % 5 + 2`
    -- at the relabeled `u` and at the relabeled `y1`)
    have r01w : (0:ℝ) ≤ (crossProduct ((vv (q % 5) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ) :=
      hread (q % 5) (vv (q % 5 + 2)) (Set.mem_range_self (q % 5 + 2))
    have r23u : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 2) (vv (q % 5)) (Set.mem_range_self (q % 5))
      rwa [hdart2] at h
    have r23y : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 2) (vv (q % 5 + 1)) (Set.mem_range_self (q % 5 + 1))
      rwa [hdart2] at h
    by_cases hy1P : ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0
    · -- relabeled y1 in-plane: the W3c2 corner piece
      have hdA' : dist (vv (q % 5)) (vv (q % 5 + 1)) ≤ cstab :=
        pm12EdgeLeCstab_p35 hscs hBB hk4 (q % 5)
      have hdB' : dist (vv (q % 5 + 1)) (vv (q % 5 + 2)) ≤ cstab :=
        pm12EdgeLeCstab_p35 hscs hBB hk4 (q % 5 + 1)
      have hduy' : (2:ℝ) ≤ dist (vv (q % 5)) (vv (q % 5 + 1)) :=
        pm12EdgeGe2_p35 hscs hBB hk0 (q % 5)
      have hdyw' : (2:ℝ) ≤ dist (vv (q % 5 + 1)) (vv (q % 5 + 2)) :=
        pm12EdgeGe2_p35 hscs hBB hk0 (q % 5 + 1)
      exact pm12w3c2CornerY1_p35 (ax := ax) (u := vv (q % 5))
        (w := vv (q % 5 + 2)) (y1 := vv (q % 5 + 1)) (x3 := vv (q % 5 + 3))
        hax0 (hvne (q % 5)) (hvne (q % 5 + 2)) (hvne (q % 5 + 1))
        (by rw [hq5c]; exact hWax) (by rw [hwq2]; exact hUax) hy1P
        (hann (q % 5)).1 (hann (q % 5)).2 (hann (q % 5 + 2)).1
        (hann (q % 5 + 2)).2 (hann (q % 5 + 1)).1 (hann (q % 5 + 1)).2
        hduwv hdguwv hdA' hduy' hdB' hdyw'
        hx3r hx3o ht3p r23u r23y
    · -- relabeled y1 lifted: the y1-high leaf
      have hy1dot : ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
          = t1 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
        rw [show ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ)
            = ((y1' : V3) : Fin 3 → ℝ) + t1 • (ax : Fin 3 → ℝ) from
            by rw [hy1r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
      have ht1p : (0:ℝ) < t1 := by
        have hne : t1 ≠ 0 := by
          intro hz
          rw [hy1dot, hz, zero_mul] at hy1P
          exact hy1P rfl
        exact lt_of_le_of_ne ht1 (Ne.symm hne)
      exact pm12k6rCaseBHigh_p35 (ax := ax) (u := vv (q % 5))
        (y1 := vv (q % 5 + 1)) (w := vv (q % 5 + 2)) (x3 := vv (q % 5 + 3))
        hax0 (hvne (q % 5)) (hvne (q % 5 + 2)) (hvne (q % 5 + 1))
        (hvne (q % 5 + 3))
        (by rw [hq5c]; exact hWax) (by rw [hwq2]; exact hUax)
        hy1r hy1o ht1p hx3r hx3o ht3p
        (hann (q % 5)).1 (hann (q % 5)).2 (hann (q % 5 + 2)).1
        (hann (q % 5 + 2)).2
        hduwv hdguwv r01w r23u
  · -- ===== witness = vv (q % 5 + 1): relabeled y1 — the CASE-A leaf =====
    have hxoff' : ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) ≠ 0 := by
      rw [hcoe]
      rw [hxm] at hxoff
      exact hxoff
    obtain ⟨y1', t1, hy1r, hy1o, ht1⟩ := pm12ProjWit_p35 hax0 hupU (q % 5 + 1)
    have hy1dot : ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)
        = t1 * ((ax : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ)) := by
      rw [show ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ)
          = ((y1' : V3) : Fin 3 → ℝ) + t1 • (ax : Fin 3 → ℝ) from
          by rw [hy1r]; rfl, pmDotAddL_p35, pmDotSmulL_p35, hy1o, zero_add]
    have ht1p : (0:ℝ) < t1 := by
      have hne : t1 ≠ 0 := by
        intro hz
        rw [hy1dot, hz, zero_mul] at hxoff'
        exact hxoff' rfl
      exact lt_of_le_of_ne ht1 (Ne.symm hne)
    obtain ⟨x3', t3, hx3r, hx3o, ht3⟩ := pm12ProjWit_p35 hax0 hupU (q % 5 + 3)
    obtain ⟨v4', t4, hv4r, hv4o, ht4⟩ := pm12ProjWit_p35 hax0 hupU (q % 5 + 4)
    -- the free windows in relabeled vv-form (the relabeled diagonal window is
    -- already in scope: `hduwv` / `hdguwv` were declared before the rcases)
    have hdwx : (2:ℝ) ≤ dist (vv (q % 5 + 2)) (vv (q % 5 + 3)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (q % 5 + 2)
    have hdxv : (2:ℝ) ≤ dist (vv (q % 5 + 3)) (vv (q % 5 + 4)) :=
      pm12EdgeGe2_p35 hscs hBB hk0 (q % 5 + 3)
    have hdvu : (2:ℝ) ≤ dist (vv (q % 5 + 4)) (vv (q % 5)) := by
      have h := pm12EdgeGe2_p35 hscs hBB hk0 (q % 5 + 4)
      rwa [hdart4, hx5] at h
    have hdwv4 : (2:ℝ) ≤ dist (vv (q % 5 + 2)) (vv (q % 5 + 4)) :=
      hjump (q % 5 + 2) (q % 5 + 4) (by omega)
    -- the seven fan reads (direct at the dart indices)
    have r01v4 := hread (q % 5) (vv (q % 5 + 4)) (Set.mem_range_self (q % 5 + 4))
    have r12u : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 1) (vv (q % 5)) (Set.mem_range_self (q % 5))
      rwa [hdart1] at h
    have r12x3 : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 1) (vv (q % 5 + 3)) (Set.mem_range_self (q % 5 + 3))
      rwa [hdart1] at h
    have r12v4 : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5 + 4) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 1) (vv (q % 5 + 4)) (Set.mem_range_self (q % 5 + 4))
      rwa [hdart1] at h
    have r34w : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 4) : V3) : Fin 3 → ℝ)
        ((vv (q % 5) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 4) (vv (q % 5 + 2)) (Set.mem_range_self (q % 5 + 2))
      rwa [hdart4, hx5] at h
    have r34y : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 4) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5 + 1) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 3) (vv (q % 5 + 1)) (Set.mem_range_self (q % 5 + 1))
      rwa [hdart3] at h
    have r23u : (0:ℝ) ≤ (crossProduct ((vv (q % 5 + 2) : V3) : Fin 3 → ℝ)
        ((vv (q % 5 + 3) : V3) : Fin 3 → ℝ)) ⬝ᵥ ((vv (q % 5) : V3) : Fin 3 → ℝ) := by
      have h := hread (q % 5 + 2) (vv (q % 5)) (Set.mem_range_self (q % 5))
      rwa [hdart2] at h
    exact pm12k5tCaseA_p35 (u := vv (q % 5)) (y1 := vv (q % 5 + 1))
      (w := vv (q % 5 + 2)) (x3 := vv (q % 5 + 3)) (v4 := vv (q % 5 + 4))
      hax0 (hvne (q % 5)) (hvne (q % 5 + 2)) (hvne (q % 5 + 1))
      (hvne (q % 5 + 3)) (hvne (q % 5 + 4))
      (by rw [hq5c]; exact hWax) (by rw [hwq2]; exact hUax)
      hy1r hy1o ht1p hx3r hx3o ht3 hv4r hv4o ht4
      (hann (q % 5)).1 (hann (q % 5)).2 (hann (q % 5 + 2)).1
      (hann (q % 5 + 2)).2 (hann (q % 5 + 3)).1 (hann (q % 5 + 3)).2
      (hann (q % 5 + 4)).1 (hann (q % 5 + 4)).2
      hduwv hdguwv hdwx hdxv hdvu hdwv4
      r01v4 r12u r12x3 r12v4 r34w r34y r23u
/-! ## planemiss12 deep-axis wave W4a (pm12-w4a, 2026-10-28)

Deep-axis residual R-A (single-arc-deep): the `hG5sub4720` slot's `(0, 2)`
band in the case where ONE arc's two lifted projections both reach the
annulus floor `2` (the other arc unrestricted, possibly deep).  Route =
**dual-frame big-arc squeeze** (found at execution; supersedes the recon
N0/N2/N3 pieces — see DELIVERY pm12-w4a): the W2b arc machinery
(`pm12w2bMidArcFarK6_p35` + `pm12w2bArcBigKillK6_p35`) reads the big arc in
BOTH frames, because the `hFeed` slot carries the forward five items
(`g1 g2 gp1-3` for the `y` arc, `h1 h2 hq1-3` for the `z` arc) AND the
backward five (`t1a t2a tp1-3` / `u1a u2a up1-3`).  Hence `azim u w ≤ 3φ`
and `azim w u ≤ 3φ` hold simultaneously; `azim_compl` ties the two directed
azimuths and `pmOrthoTriFarSplit_p35` leaves only `azim u w ∈ [β, 2π−β]`,
while `3 * arccos (1031/5000) + arccos (−10601/80000) < 2 * pi` (margin
28.08°) empties that interval.  NO new constants, NO near-floor step
windows (the recon's `δ' = arccos (3969/5000)` near floor is FALSE at
asymmetric norms — even with a half-space height premise the honest floor
is `arccos (2719/3150) ≈ 30.3°` — and this route consumes none), and NO
`pi`-branch independence issue: every `pi` premise comes from the feed and
is consumed only through the standard far windows.  Pieces N1 (forward
pin), N4 (dual-frame sandwich), N5 (slot closure).  Insertion point: after
the W3b/W3c kit, before the `pmPlaneCrowding_p35` docstring. -/

/-- (pm12-feedfree) **Lagrange identity** for the double plane-cross dot
product (pure component algebra). -/
private theorem pm12ffLagrange_p35 (a b c d : Fin 3 → ℝ) :
    (crossProduct a b) ⬝ᵥ (crossProduct c d)
      = (a ⬝ᵥ c) * (b ⬝ᵥ d) - (a ⬝ᵥ d) * (b ⬝ᵥ c) := by
  rw [cross_apply, cross_apply]
  simp [dotProduct, Fin.sum_univ_three, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- (pm12-feedfree) **Diagonal cross-sign**: the diagonal azimuth in the
near half-turn (`azim u w ≤ π`) forces the strict positive plane cross
`(u×w)⬝ax > 0`.  Route: `pmCrossGeAll_p35` gives the nonnegative sign; if it
vanishes, `pm12w3bOrthoParallel_p35` (on the orthogonal pair with axis
`ax×u`) collapses `w` onto the `u`-ray, and `azimPlanePlace_p35` pins the
azimuth to `{0, π}` against the chord windows `arccos(2719/3969) ≤ azim u w
≤ arccos(-10601/80000) < π`. -/
private theorem pm12ffDiagSignPos_p35 {ax u w : V3}
    (hax0 : ax ≠ (0:V3)) (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hdist2 : (2:ℝ) ≤ dist u w) (hdistc : dist u w ≤ cstab)
    (hπ : azim 0 ax u w ≤ Real.pi) :
    (0:ℝ) < (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  -- the near-branch chord windows pin the diagonal azimuth away from 0 and π
  have hge := pmAzimOrthoGapGe_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua hw2
    hwa hdist2 hπ
  have halpha : (0:ℝ) < Real.arccos (2719 / 3969) :=
    Real.arccos_pos.mpr (by norm_num : (2719:ℝ) / 3969 < 1)
  have hfc := pmAzimOrthoFarCos_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua hw2
    hwa hdistc
  have hDge0 : (0:ℝ) ≤ azim 0 ax u w := azim_nonneg 0 ax u w
  have haccos : Real.arccos (Real.cos (azim 0 ax u w)) = azim 0 ax u w :=
    Real.arccos_cos hDge0 hπ
  have hDle : azim 0 ax u w ≤ Real.arccos (-(10601 / 80000)) := by
    have h1 := Real.arccos_le_arccos hfc
    rwa [haccos] at h1
  have hbetalt : Real.arccos (-(10601 / 80000)) < Real.pi :=
    Real.arccos_lt_pi.mpr (by norm_num : -(1:ℝ) < -(10601 / 80000))
  -- nonnegative sign from the dart half-space at (ax, u) read at w
  have hge0 : (0:ℝ) ≤ (crossProduct ((ax : V3) : Fin 3 → ℝ)
      ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ) :=
    pmCrossGeAll_p35 (y := ax) (z := u) (x := w) hax0 hncu hDge0 hπ
  rw [pmDetCyc_p35] at hge0
  by_cases hs : (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) = 0
  · exfalso
    -- the axis `m := ax×u` is nonzero, and `u, w, ax` are all `m`-orthogonal
    have hpN := pmNormalAxisNe_p35 (a := ax) (b := u) hax0 hncu
    have hm0 : crossProduct ((ax : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ) ≠ 0 := by
      intro hz
      exact hpN (pm12w3bCoeInj_p35 (by rw [WithLp.ofLp_toLp, hz]; rfl))
    have hu0c : ((u : V3) : Fin 3 → ℝ) ≠ 0 := pm12w3bNe0Coe_p35 hu0
    have hmU : ((u : V3) : Fin 3 → ℝ) ⬝ᵥ
        crossProduct ((ax : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ) = 0 := by
      rw [(cross_anticomm ((u : V3) : Fin 3 → ℝ)
        ((ax : V3) : Fin 3 → ℝ)).symm, dotProduct_neg, dot_self_cross]
      norm_num
    have hmW : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ
        crossProduct ((ax : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm, pmDetCyc_p35]
      exact hs
    have hR : crossProduct ((ax : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ) ⬝ᵥ crossProduct ((u : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ) = 0 := by
      rw [pm12ffLagrange_p35,
        dotProduct_comm ((ax : V3) : Fin 3 → ℝ) ((u : V3) : Fin 3 → ℝ), hU,
        dotProduct_comm ((ax : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ), hW]
      norm_num
    obtain ⟨c, hcw⟩ := pm12w3bOrthoParallel_p35
      (ax := crossProduct ((ax : V3) : Fin 3 → ℝ) ((u : V3) : Fin 3 → ℝ))
      (a := ((u : V3) : Fin 3 → ℝ)) (x := ((w : V3) : Fin 3 → ℝ))
      hm0 hmU hmW hR hu0c
    -- `w` is a multiple of `u`: the azimuth collapses to {0, π}
    have hV3 : w = c • u := by
      apply pm12w3bCoeInj_p35
      rw [show ((c • u : V3) : Fin 3 → ℝ)
          = c • ((u : V3) : Fin 3 → ℝ) from rfl, hcw]
    have hxw : w - 0 = (0:ℝ) • (ax - 0) + c • (u - 0) := by
      rw [hV3]
      simp [sub_zero]
    have hdisj : azim 0 ax u w = 0 ∨ azim 0 ax u w = Real.pi :=
      azimPlanePlace_p35 (a := ax) (b := u) hax0 hu0 hncu ⟨0, c, hxw⟩
    rcases hdisj with h0az | hpiaz
    · rw [h0az] at hge
      exact absurd hge (by linarith)
    · rw [hpiaz] at hDle
      exact absurd hDle (by linarith)
  · exact lt_of_le_of_ne hge0 (Ne.symm hs)

/-- (pm12-feedfree) **The lifted-tail dart kill**: with the diagonal
cross-sign positive, a ring edge whose tail is the in-plane diagonal
endpoint `u` and whose head is a lifted ring vertex `q = p + t•ax` at
positive height reads `-t·((u×w)⬝ax) < 0` at the opposite diagonal endpoint
`w` — against the universal dart half-space.  This kills the `t1 > 0` and
`t2 > 0` lifted-tail cases of the `d = 3` y-arc (the σ-mirror instantiation
with `u, w, p` swapped kills the `s1 > 0` / `s2 > 0` z-arc cases when
`(w×u)⬝ax > 0`). -/
theorem pm12ffLiftTailKill_p35 {ax u w p q : V3} {t : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hpo : (p : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (ht : (0:ℝ) < t)
    (hqq : q = p + t • ax)
    (hsign : (0:ℝ) < (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ))
    (hread : (0:ℝ) ≤ (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((q : V3) : Fin 3 → ℝ)) ⬝ᵥ ((w : V3) : Fin 3 → ℝ)) : False := by
  have hqc : ((q : V3) : Fin 3 → ℝ)
      = ((p : V3) : Fin 3 → ℝ) + t • ((ax : V3) : Fin 3 → ℝ) := by
    rw [hqq]; rfl
  rw [hqc] at hread
  rw [pm12w3bReadHighR_p35 (ax := ((ax : V3) : Fin 3 → ℝ))
    (p := ((u : V3) : Fin 3 → ℝ)) (q := ((p : V3) : Fin 3 → ℝ))
    (x := ((w : V3) : Fin 3 → ℝ)) (t := t)
    (pm12w3bNe0Coe_p35 hax0) hU hpo hW] at hread
  linarith [mul_pos ht hsign]

/-- (pm12-feedfree) **The lifted-tail dart kill, arriving variant**: same
diagonal cross-sign, applied to the edge whose TAIL is the lifted ring
vertex `q = p + t•ax` and whose head is the in-plane diagonal endpoint `w`,
read at the opposite endpoint `u`: the dart-read expansion gives
`t·((w×u)⬝ax) = -t·((u×w)⬝ax) < 0` against the universal dart half-space.
This kills the `t2 > 0` lifted-tail case of the `d = 3` y-arc (edge
`(vv (a6+2), w)` read at `u`); the σ-mirror instantiation kills the `s1 > 0`
z-arc case (edge `(vv (a6+4), ...)` side, with `(w×u)⬝ax > 0`). -/
theorem pm12ffLiftTailKillW_p35 {ax u w p q : V3} {t : ℝ}
    (hax0 : ax ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hpo : (p : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (ht : (0:ℝ) < t)
    (hqq : q = p + t • ax)
    (hsign : (0:ℝ) < (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ))
    (hread : (0:ℝ) ≤ (crossProduct ((q : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((u : V3) : Fin 3 → ℝ)) : False := by
  have hqc : ((q : V3) : Fin 3 → ℝ)
      = ((p : V3) : Fin 3 → ℝ) + t • ((ax : V3) : Fin 3 → ℝ) := by
    rw [hqq]; rfl
  rw [hqc] at hread
  rw [pm12w3bReadHighL_p35 (ax := ((ax : V3) : Fin 3 → ℝ))
    (p := ((p : V3) : Fin 3 → ℝ)) (q := ((w : V3) : Fin 3 → ℝ))
    (x := ((u : V3) : Fin 3 → ℝ)) (t := t)
    (pm12w3bNe0Coe_p35 hax0) hpo hW hU] at hread
  rw [(cross_anticomm ((u : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)).symm,
    mul_comm, pmDotNegL_p35, neg_mul] at hread
  linarith [mul_pos ht hsign]

/-- (pm12-feedfree) **The diagonal orientation dichotomy**: the chord
windows put the diagonal azimuth in the near window on exactly one of the
two readings, and the near reading carries the strict positive plane cross.
This is the wiring-ready case splitter for the feed-free `d = 3` arm: the
first disjunct kills the two lifted-tail y-arc cases via
`pm12ffLiftTailKill_p35`, the second kills the two lifted-tail z-arc cases
via the σ-mirror instantiation `(u, w, p, q, t) ↦ (w, u, z1', z2', s)` on
the edges `(w, vv (a6+4))` / `(vv (a6+5), u)`. -/
theorem pm12ffDiagSplit_p35 {ax u w : V3}
    (hax0 : ax ≠ (0:V3)) (hu0 : u ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hU : (u : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hW : (w : Fin 3 → ℝ) ⬝ᵥ (ax : Fin 3 → ℝ) = 0)
    (hu2 : (2:ℝ) ≤ ‖u‖) (hua : ‖u‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwa : ‖w‖ ≤ 2 * h0)
    (hdist2 : (2:ℝ) ≤ dist u w) (hdistc : dist u w ≤ cstab) :
    ((0:ℝ) < (crossProduct ((u : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) ∧
      azim 0 ax u w < Real.pi) ∨
    ((0:ℝ) < (crossProduct ((w : V3) : Fin 3 → ℝ)
        ((u : V3) : Fin 3 → ℝ)) ⬝ᵥ ((ax : V3) : Fin 3 → ℝ) ∧
      azim 0 ax w u < Real.pi) := by
  have hncu := pmAxisOrthoNC_p35 hax0 hu0 hU
  have hncw := pmAxisOrthoNC_p35 hax0 hw0 hW
  have hDne0 : azim 0 ax u w ≠ 0 :=
    pmOrthoTriAzimNe0_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua hw2 hwa hdist2
  have hsplit := pmOrthoTriFarSplit_p35 hax0 hu0 hw0 hncu hncw hU hW hu2 hua
    hw2 hwa hdistc
  have hbetalt : Real.arccos (-(10601 / 80000)) < Real.pi :=
    Real.arccos_lt_pi.mpr (by norm_num : -(1:ℝ) < -(10601 / 80000))
  have hcomp : azim 0 ax w u = if azim 0 ax u w = 0 then 0
      else 2 * Real.pi - azim 0 ax u w := azim_compl hncu hncw
  rcases hsplit with hn | hf
  · have hDlt : azim 0 ax u w < Real.pi := lt_of_le_of_lt hn hbetalt
    exact Or.inl ⟨pm12ffDiagSignPos_p35 hax0 hu0 hw0 hU hW hu2 hua hw2 hwa
      hdist2 hdistc hDlt.le, hDlt⟩
  · rw [if_neg hDne0] at hcomp
    have hwle : azim 0 ax w u ≤ Real.arccos (-(10601 / 80000)) := by
      rw [hcomp]; exact hf
    have hwlt : azim 0 ax w u < Real.pi := lt_of_le_of_lt hwle hbetalt
    exact Or.inr ⟨pm12ffDiagSignPos_p35 hax0 hw0 hu0 hW hU hw2 hwa hu2 hua
      (by rw [dist_comm]; exact hdist2) (by rw [dist_comm]; exact hdistc)
      hwlt.le, hwlt⟩

end Kepler.Text
