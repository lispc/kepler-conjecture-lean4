/-
  Kepler.Text.LP.GeoCore.LpModelSatDiag — Machine-checked unsatisfiability
  and structural diagnostics for `LpFamIdx.ModelSatX` and
  `LPCoverBridge.ModelSat` (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08).

  Key machine-checked findings (all zero `sorry`, standard 3 axioms):

  1. **`modelSatX_unsat_of_elements_nonempty`**: For EVERY graph `g` with
     `0 < g.elements.length` (hence all 19,715 tame archive graphs) and EVERY
     point `P : LpPointX`, `¬ ModelSatX g P`.  Reason: `famIndicesX` assigns
     both `yy4` (`yn ≤ 2.18`) and `yy5` (`yn ≥ 2.36`) unconditionally to all
     indices in `nodeIdx g`, forcing `2.36 ≤ P (yn (el g 0)) ≤ 2.18`.
  2. **`modelSatX_unsat_of_dartsK3_nonempty`**: Independently, on any graph
     with a 3-face (`0 < (g.dartsK 3).length`) whose darts are closed under
     `nextDart`, `yy10` (`ye ≤ 2.52`), `yy12` (`y4 ≥ s8M ≈ 2.828`), and
     `y4_def` (`y4 d = ye (nextDart d)`) force `s8M ≤ 2.52`, contradiction.
  3. **`modelSatX_unsat_of_fanIso`**: Under `Contravening V` and
     `FanHypermapIsoList V hfan L`, `g.elements` is nonempty (via node
     bijection to `V`, where `V.ncard ∈ {13, 14, 15}`), so `¬ ModelSatX ⟨L⟩ P`
     holds for EVERY `P : LpPointX`.  Consequently **`LpGeoCoreX` as
     currently defined in `LpBridgeFix.lean` is vacuously equivalent to the
     Kepler LP conclusion `¬ Contravening V` itself** — no geometric witness
     can satisfy `ModelSatX` without a DEF-FIX that separates unconditional
     model rows from split-branch guarded rows.
  4. **`azim_sum_pair_eq_two_piM` / `azim_sum_pair_ne_two_pi`**: Exact
     rational equality pairs (`azim_sum` + `azim_sum_neg`) force
     `Σ azim = 2 * piM`, colliding with `2 * Real.pi` (`piM < Real.pi`).
  5. **`ineq106_false_at_regular_triangle`**: Even the older 79-family
     `LPCoverBridge.ModelSat` is geometrically false on triangles:
     `ineq106` is quantified over all `dartIdx g` instead of `card(face) > 3`,
     and fails at the regular triangle `(2,2,2,2,2,2)` because
     `dihY 2 2 2 2 2 2 < π / 2 < 1.629`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import LpBridgeFix
import Kepler.Text.LP.GeoCore.LpGeoCoreMain

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.Diag

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (GoodList)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Graphs

/-! ## §1 Unconditional unsatisfiability of `ModelSatX` (`yy4` vs `yy5`) -/

/-- `semOfXR` for `yy4` unpacks to `P (yn (el g i)) ≤ 109 / 50`. -/
theorem semOfXR_yy4_le {g : GraphData} {P : LpPointX} {i : Nat}
    (h : semOfXR g P .yy4 i) :
    P (.inl (.yn (el g i))) ≤ (109 / 50 : ℝ) := by
  unfold semOfXR modelOfXR modelOfX castModelXR mSatRX at h
  simp only [List.map_cons, List.map_nil, lsumR, add_zero] at h
  norm_num at h
  linarith

/-- `semOfXR` for `yy5` unpacks to `59 / 25 ≤ P (yn (el g i))`. -/
theorem semOfXR_yy5_ge {g : GraphData} {P : LpPointX} {i : Nat}
    (h : semOfXR g P .yy5 i) :
    (59 / 25 : ℝ) ≤ P (.inl (.yn (el g i))) := by
  unfold semOfXR modelOfXR modelOfX castModelXR mSatRX at h
  simp only [List.map_cons, List.map_nil, lsumR, add_zero] at h
  norm_num at h
  linarith

/-- **Diagnostic Theorem 1 (nuclear)**: For ANY graph `g` with at least one
node (`0 < g.elements.length`) and ANY real point `P : LpPointX`,
`ModelSatX g P` is **provably unsatisfiable** (`yy4` demands `yn ≤ 2.18`
and `yy5` demands `yn ≥ 2.36` at the same index `0 ∈ nodeIdx g`). -/
theorem modelSatX_unsat_of_elements_nonempty (g : GraphData)
    (hg : 0 < g.elements.length) (P : LpPointX) :
    ¬ ModelSatX g P := by
  intro hM
  have h0 : 0 ∈ nodeIdx g := List.mem_range.mpr hg
  have h4 : semOfXR g P .yy4 0 := hM .yy4 0 h0
  have h5 : semOfXR g P .yy5 0 := hM .yy5 0 h0
  have hle := semOfXR_yy4_le h4
  have hge := semOfXR_yy5_ge h5
  linarith

/-! ## §2 Second independent contradiction (`yy10` + `yy12` + `y4_def`) -/

/-- `semOfXR` for `yy10` unpacks to `P (ye (dr g i)) ≤ 63 / 25`. -/
theorem semOfXR_yy10_le {g : GraphData} {P : LpPointX} {i : Nat}
    (h : semOfXR g P .yy10 i) :
    P (.inl (.ye (dr g i))) ≤ (63 / 25 : ℝ) := by
  unfold semOfXR modelOfXR modelOfX castModelXR mSatRX at h
  simp only [List.map_cons, List.map_nil, lsumR, add_zero] at h
  norm_num at h
  linarith

/-- `semOfXR` for `yy12` unpacks to `(s8M : ℝ) ≤ P (y4 (dk g 3 i))`. -/
theorem semOfXR_yy12_ge {g : GraphData} {P : LpPointX} {i : Nat}
    (h : semOfXR g P .yy12 i) :
    ((s8M : ℚ) : ℝ) ≤ P (.inl (.y4 (dk g 3 i))) := by
  unfold semOfXR modelOfXR modelOfX castModelXR mSatRX at h
  simp only [List.map_cons, List.map_nil, lsumR, add_zero] at h
  push_cast at h
  linarith

/-- `semOfXR` for `inl.y4_def` unpacks to
`P (y4 (dr g i)) ≤ P (ye (g.nextDart (dr g i)))`. -/
theorem semOfXR_y4_def_le {g : GraphData} {P : LpPointX} {i : Nat}
    (h : semOfXR g P (.inl .y4_def) i) :
    P (.inl (.y4 (dr g i))) ≤ P (.inl (.ye (g.nextDart (dr g i)))) := by
  unfold semOfXR modelOfXR modelOfX castModelXR liftModel modelOf mSatRX at h
  simp only [List.map_cons, List.map_nil, lsumR, add_zero] at h
  norm_num at h
  linarith

/-- **Diagnostic Theorem 2**: On any graph containing a 3-dart `d = dk g 3 i`
such that `d ∈ g.darts` and `g.nextDart d ∈ g.darts`, `ModelSatX g P` is
independently contradictory via `yy12` (`s8M ≤ y4 d`), `y4_def`
(`y4 d ≤ ye (nextDart d)`), and `yy10` (`ye (nextDart d) ≤ 2.52`). -/
theorem modelSatX_unsat_of_dartsK3_closed (g : GraphData) (i : Nat)
    (hi : i < (g.dartsK 3).length)
    (hd : dk g 3 i ∈ g.darts)
    (hnd : g.nextDart (dk g 3 i) ∈ g.darts)
    (P : LpPointX) :
    ¬ ModelSatX g P := by
  intro hM
  have h12 : ((s8M : ℚ) : ℝ) ≤ P (.inl (.y4 (dk g 3 i))) :=
    semOfXR_yy12_ge (hM .yy12 i (List.mem_range.mpr hi))
  obtain ⟨j, hj, hdj⟩ := List.mem_iff_getElem.mp hd
  have hdj' : dr g j = dk g 3 i := by
    unfold dr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact hdj
  have hy4 : P (.inl (.y4 (dk g 3 i))) ≤ P (.inl (.ye (g.nextDart (dk g 3 i)))) := by
    have := semOfXR_y4_def_le (hM (.inl .y4_def) j (List.mem_range.mpr hj))
    rwa [hdj'] at this
  obtain ⟨k, hk, hdk⟩ := List.mem_iff_getElem.mp hnd
  have hdk' : dr g k = g.nextDart (dk g 3 i) := by
    unfold dr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact hdk
  have h10 : P (.inl (.ye (g.nextDart (dk g 3 i)))) ≤ (63 / 25 : ℝ) := by
    have := semOfXR_yy10_le (hM .yy10 k (List.mem_range.mpr hk))
    rwa [hdk'] at this
  have hs8 : (63 / 25 : ℝ) < ((s8M : ℚ) : ℝ) := by
    unfold s8M
    norm_num
  linarith

/-! ## §3 Consequence for `LpGeoCoreX`: vacuous collapse to `¬ Contravening V` -/

/-- Under `Contravening V` and `FanHypermapIsoList V hfan L` (with archive
`GoodList` + `GoodListNodesTl`), `⟨L⟩.elements` is nonempty (because
`V.ncard ∈ {13, 14, 15}` and `h` bijects `elementsOfList L` onto `V`), so
**no** `P : LpPointX` can satisfy `ModelSatX ⟨L⟩ P`. -/
theorem modelSatX_unsat_of_contravening_fanIso {V : Set V3}
    (hc : Kepler.Assembly.Contravening V)
    {hfan : FAN 0 V (Kepler.Assembly.ESTD V)} {L : fgraph ℕ} {hL : GoodList L}
    (hnodes : Kepler.Text.TameLp.GoodListNodesTl L hL)
    (hiso : Kepler.Assembly.FanHypermapIsoList V hfan L)
    (P : LpPointX) :
    ¬ ModelSatX ⟨L⟩ P := by
  obtain ⟨_, _, h, _, _, _, _, _, hbijH, _, _, _, _, _⟩ :=
    Kepler.Text.LP.GeoCore.Iso.contraveningLpCondOfFanIso hc hnodes hiso
  have hVne : V.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcard := hc.2.2.2.2.1
    rw [hne, Set.ncard_empty] at hcard
    omega
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨x, hx, _⟩ := hbijH.surjOn hv
  have hx_el : x ∈ (⟨L⟩ : GraphData).elements := by
    rw [Kepler.Text.LP.GeoCore.Point.mem_elements]
    have hflat : ((⟨L⟩ : GraphData).faces.flatten) = L.flatten := rfl
    rw [hflat]
    exact (List.mem_eraseDups (a := x) (l := L.flatten)).mp hx
  have hpos : 0 < (⟨L⟩ : GraphData).elements.length :=
    List.length_pos_of_mem hx_el
  exact modelSatX_unsat_of_elements_nonempty ⟨L⟩ hpos P

/-- **Vacuous collapse of `LpGeoCoreX`**: Because `ModelSatX ⟨L⟩ P` is
unsatisfiable for every archive graph `L`, `LpGeoCoreX` alone (without ANY
LP certificate `LpArchiveCertifiedX`!) implies the full Kepler LP debt
conclusion `¬ Contravening V`.  Hence `LpGeoCoreX` CANNOT be discharged by
any geometric witness until `ModelSatX` is fixed via DEF-FIX. -/
theorem lpGeoCoreX_implies_refuted_without_certs (hgeo : LpGeoCoreX)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬ Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hc
  obtain ⟨P, _, hMs, _⟩ := hgeo hlpineq hmain V hfan L hL hiso hc
  obtain ⟨hL', hnodes⟩ := Kepler.Text.LP.GeoCore.Nodes.goodListNodesArchiveAll L hL
  exact @modelSatX_unsat_of_contravening_fanIso V hc hfan L hL' hnodes hiso P hMs

/-! ## §4 Diagnostic Theorem 3: `piM < Real.pi` exact-row collision (D1) -/

/-- Clean proof that `(piM : ℝ) < Real.pi`. -/
theorem piM_lt_real_pi : ((piM : ℚ) : ℝ) < Real.pi := by
  have h20 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hcast : ((piM : ℚ) : ℝ) = 3.1415926535897932 := by
    unfold piM; norm_num
  linarith

/-- Any point satisfying both `azim_sum` and `azim_sum_neg` at index `i`
must have exact sum `2 * piM`. -/
theorem azim_sum_pair_eq_two_piM {g : GraphData} {P : LpPointX} {i : Nat}
    (hpos : semOfXR g P (.inl .azim_sum) i)
    (hneg : semOfXR g P (.inl .azim_sum_neg) i) :
    lsumR ((g.nodeDarts (el g i)).map (fun d => P (.inl (.azim d))))
      = 2 * ((piM : ℚ) : ℝ) := by
  unfold semOfXR modelOfXR modelOfX castModelXR liftModel modelOf mSatRX at hpos hneg
  simp only [List.map_map, Function.comp_def] at hpos hneg
  have h1 : lsumR ((g.nodeDarts (el g i)).map (fun d => P (.inl (.azim d))))
      ≤ 2 * ((piM : ℚ) : ℝ) := by
    have heq : ((g.nodeDarts (el g i)).map
          (fun d => (((1 : ℚ) : ℝ) * P (.inl (.azim d)))))
        = (g.nodeDarts (el g i)).map (fun d => P (.inl (.azim d))) :=
      List.map_congr_left (fun _ _ => by ring)
    rw [heq] at hpos
    push_cast at hpos
    linarith
  have h2 : -(lsumR ((g.nodeDarts (el g i)).map (fun d => P (.inl (.azim d)))))
      ≤ -(2 * ((piM : ℚ) : ℝ)) := by
    have hneg_sum : ∀ l : List (Nat × Nat),
        lsumR (l.map (fun d => (((-1 : ℚ) : ℝ) * P (.inl (.azim d)))))
          = -(lsumR (l.map (fun d => P (.inl (.azim d))))) := by
      intro l
      induction l with
      | nil => simp [lsumR]
      | cons a t ih =>
        simp only [List.map_cons, lsumR, ih]
        norm_num; ring
    rw [hneg_sum] at hneg
    push_cast at hneg
    linarith
  linarith

/-- Corollary: `azim_sum ∧ azim_sum_neg` collides with geometric `2 * Real.pi`. -/
theorem azim_sum_pair_ne_two_pi {g : GraphData} {P : LpPointX} {i : Nat}
    (hpos : semOfXR g P (.inl .azim_sum) i)
    (hneg : semOfXR g P (.inl .azim_sum_neg) i) :
    lsumR ((g.nodeDarts (el g i)).map (fun d => P (.inl (.azim d)))) ≠ 2 * Real.pi := by
  rw [azim_sum_pair_eq_two_piM hpos hneg]
  linarith [piM_lt_real_pi]

/-! ## §5 Diagnostic Theorem 4: `ineq106` fails on the regular triangle -/

/-- At the regular triangle `(2, 2, 2, 2, 2, 2)`, `dihY 2 2 2 2 2 2 < π / 2`,
hence `dihY 2 2 2 2 2 2 - 1.629 < 0`.  This proves `ineq106` (HOL `3020140039`,
which requires `3 < card(face d)`) is FALSE when quantified over all darts
in `dartIdx g` — affecting BOTH `ModelSatX` and the 79-family `LPCoverBridge.ModelSat`. -/
theorem ineq106_false_at_regular_triangle :
    dihY 2 2 2 2 2 2 - 1.629
      + 0.402 * (2 + 2 + 2 + 2 - 8) - 0.315 * (2 - 2) < 0 := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]
    norm_num [hdx, hdx4]
  have hsqpos : (0 : ℝ) < Real.sqrt 2048 := Real.sqrt_pos.mpr (by norm_num)
  have h16 : (16 : ℝ) < Real.sqrt 2048 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hatn_neg : atn2 (Real.sqrt 2048) (-16) < 0 := by
    unfold atn2
    have hcond : |-16| < Real.sqrt 2048 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0)]
      linarith
    rw [if_pos hcond]
    have hdiv : (-16 : ℝ) / Real.sqrt 2048 < 0 := div_neg_of_neg_of_pos (by norm_num) hsqpos
    have hmono := Real.arctan_strictMono hdiv
    rwa [Real.arctan_zero] at hmono
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith

/-! ## §6 Axiom probes -/

#print axioms semOfXR_yy4_le
#print axioms semOfXR_yy5_ge
#print axioms modelSatX_unsat_of_elements_nonempty
#print axioms modelSatX_unsat_of_dartsK3_closed
#print axioms modelSatX_unsat_of_contravening_fanIso
#print axioms lpGeoCoreX_implies_refuted_without_certs
#print axioms piM_lt_real_pi
#print axioms azim_sum_pair_eq_two_piM
#print axioms azim_sum_pair_ne_two_pi
#print axioms ineq106_false_at_regular_triangle

end Kepler.Text.LP.GeoCore.Diag
