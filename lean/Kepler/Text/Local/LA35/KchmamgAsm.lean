/-
Kepler.Text.Local.LA35.KchmamgAsm — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.KchmamgAzim

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ### azim 槽五件（LA5:2370-2712；KOMWBWC azim 两合取的本体面） -/

/-- PIECE A（SUCCESEOR）：HOL `RHO_NODE_IS_SUCCESEOR_AZIM`（local_lemmas.hl:1034；
LA5:2370）。 -/
private theorem kchAzimSuccesor_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hno2 : ∀ z : V3, z ∈ V → rhoNode1 FF (rhoNode1 FF z) ≠ z)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1 FF)^[n] v → n < l →
      ∀ y : V3, y ∈ U → y ≠ x → y ≠ rhoNode1 FF x →
        azim 0 e x (rhoNode1 FF x) < azim 0 e x y := by
  have hkeep := hfanL
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfanL
  have hfan := hF
  have hmemV : ∀ m : ℕ, (rhoNode1 FF)^[m] v ∈ V := kchIterInV_p35 hkeep hEE2 hv
  have hVne0 : ∀ z : V3, z ∈ V → z ≠ (0:V3) := kchFanVNeApex_p35 hfan
  have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1 FF)^[m] v ∈ U := by
    intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
  intro x n hxn hnl y hyU hyx hyrho
  have hpos := kchPosDirect_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he n hnl
  subst hxn
  set x : V3 := (rhoNode1 FF)^[n] v with hXdef
  set sx : V3 := (rhoNode1 FF)^[n + 1] v with hSXdef
  have hsx : sx = rhoNode1 FF x := Function.iterate_succ_apply' (rhoNode1 FF) n v
  -- 混积正 ⇒ 三件非共线 + azim 0 e x sx ∈ (0, π)
  have hposF : 0 < (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((sx : V3) : Fin 3 → ℝ)) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := hpos
  obtain ⟨hncXS, hncXE, hncSE, hazim0, hazimπ⟩ :=
    kchNoncolTriple5_p35 (a := x) (b := sx) (c := e) hposF
  have hxV : x ∈ V := hmemV n
  have hx0 : (0:V3) ≠ x := fun hcon => hVne0 x hxV hcon.symm
  have hsx0 : (0:V3) ≠ sx := fun hcon => hVne0 sx (hmemV (n + 1)) hcon.symm
  have hxsx : x ≠ sx := by
    intro hcon
    exact hncXS (by rw [hcon]; simpa using collinear_pair ℝ (0:V3) sx)
  -- 扇坍缩分支
  by_cases hyCone : y ∈ affGe ({(0:V3)} : Set V3) ({x, sx} : Set V3)
  · exfalso
    have hyV : y ∈ V := by
      rw [← hU] at hyU
      obtain ⟨k, hkle, hyk⟩ := hyU
      rw [← hyk]
      exact hmemV k
    have hdart : (x, sx) ∈ FF := by
      rw [hsx]
      exact (lfVertKit_p35 hkeep hEE2 hxV).1
    have hE : ({x, sx} : Set V3) ∈ E := kchDartInE_p35 hkeep hdart
    rcases kchFanInAffGeImpEq_p35 hfan hyV hE hyCone with h1 | h1
    · exact hyx h1
    · exact hyrho (h1.trans hsx)
  · -- 主情形：y 落在平面 P = aff {0, x, sx} 内但不在扇楔内
    have hxU : x ∈ U := hUmem n (by omega)
    have hsxU : sx ∈ U := hUmem (n + 1) (by omega)
    have hPsub : ({(0:V3), x, sx} : Set V3) ⊆ P := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact h0
      · exact hsub hxU
      · exact hsub hsxU
    have hPdet : affineSpan ℝ ({(0:V3), x, sx} : Set V3) = P :=
      kchPlaneDet_p35 hP hPsub hncXS
    have hyP : y ∈ (affineSpan ℝ ({(0:V3), x, sx} : Set V3) : Set V3) := by
      rw [hPdet]
      exact hsub hyU
    obtain ⟨a, b, hyab⟩ := kchPosAffSpanOrigin_p35 hyP
    have hdis : Disjoint ({(0:V3), e} : Set V3) ({x, sx} : Set V3) := by
      refine Set.disjoint_left.mpr ?_
      intro z hz1 hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
      rcases hz1 with h1e | h1e <;> rcases hz2 with h2 | h2
      · exact hx0 (h1e.symm.trans h2)
      · exact hsx0 (h1e.symm.trans h2)
      · exact hncXE (by
          have hex : (e:V3) = x := h1e.symm.trans h2
          rw [hex]
          simpa using collinear_pair ℝ (0:V3) x)
      · exact hncSE (by
          have hex : (e:V3) = sx := h1e.symm.trans h2
          rw [hex]
          simpa using collinear_pair ℝ (0:V3) sx)
    -- 点积消元：y ∈ affGe {0,e} {x,sx} 迫使 e-系数为零
    have hnotGt : ¬ (y ∈ affGe ({(0:V3), e} : Set V3) ({x, sx} : Set V3)) := by
      intro hmemGt
      rw [kchAffGe22_p35 (0:V3) e x sx hdis, Set.mem_setOf_eq] at hmemGt
      obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum, hyeq⟩ := hmemGt
      have hd : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ)) = 0 := by
        rw [← cross_anticomm sx x, dotProduct_neg, dot_cross_self sx x]
        norm_num
      have hsd : (((sx : V3) : Fin 3 → ℝ)) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ)) = 0 := dot_cross_self x _
      have hed : ((e : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ))
          = (crossProduct ((x : V3) : Fin 3 → ℝ) ((sx : V3) : Fin 3 → ℝ))
            ⬝ᵥ ((e : V3) : Fin 3 → ℝ) :=
        dotProduct_comm _ _
      have hco : ((a • x + b • sx : V3) : Fin 3 → ℝ)
          = a • ((x : V3) : Fin 3 → ℝ) + b • ((sx : V3) : Fin 3 → ℝ) := rfl
      have h1 : ((a • x + b • sx : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ)) = 0 := by
        rw [hco, add_dotProduct, smul_dotProduct, smul_dotProduct, hd, hsd]
        simp
      rw [← hyab] at h1
      have h2 : ((y : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ))
          = t2 * ((crossProduct ((x : V3) : Fin 3 → ℝ) ((sx : V3) : Fin 3 → ℝ))
            ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) := by
        have hyeq' : ((t2 • e + t3 • x + t4 • sx : V3) : Fin 3 → ℝ)
            = t2 • ((e : V3) : Fin 3 → ℝ) + t3 • ((x : V3) : Fin 3 → ℝ)
              + t4 • ((sx : V3) : Fin 3 → ℝ) := rfl
        rw [hyeq, smul_zero, zero_add, hyeq', add_dotProduct, add_dotProduct, smul_dotProduct,
          smul_dotProduct, smul_dotProduct, hed, hd, hsd]
        ring
      rw [h2] at h1
      have ht2z : t2 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact h
        · rw [h] at hposF
          exact absurd hposF (by norm_num)
      rw [ht2z] at hyeq
      simp only [smul_zero, zero_add] at hyeq
      exact hyCone (kchMemAffGePair_p35 (x := (0:V3)) (u := x) (v := sx) hx0 hsx0 hxsx
        ht3 ht4 (by rw [hyeq]; simp))
    -- y ∉ wedgeGe 0 e x sx ⇒ azim 严格大
    have hwedgeGeEq : wedgeGe 0 e x sx = affGe ({(0:V3), e} : Set V3) ({x, sx} : Set V3) :=
      kchWedgeGeEqAffGe_p35 hazimπ
        (fun hc => hncXE ((kchCollSwap23_p35 (a := (0:V3)) (b := e) (c := x)).mp hc))
        (fun hc => hncSE ((kchCollSwap23_p35 (a := (0:V3)) (b := e) (c := sx)).mp hc))
    have hnotWedge : y ∉ wedgeGe 0 e x sx := by
      rw [hwedgeGeEq]
      exact hnotGt
    rw [wedgeGe, Set.mem_setOf_eq] at hnotWedge
    rw [← hsx]
    have hage : 0 ≤ azim 0 e x y := azim_nonneg 0 e x y
    rcases not_and_or.mp hnotWedge with h1 | h2
    · exact absurd hage h1
    · exact lt_of_not_ge h2

/-- PIECE B（FIRST）：HOL `FIRST_AZIM_CYCLE_EQ_RHO_NODE`（local_lemmas.hl:1204；
LA5:2509；IDENTIFY 面走 `epsFixed_p35` 严格最小唯一化）。 -/
private theorem kchAzimFirst_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hno2 : ∀ z : V3, z ∈ V → rhoNode1 FF (rhoNode1 FF z) ≠ z)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1 FF)^[n] v → n < l →
      azimCycle_p3 U 0 e x = rhoNode1 FF x := by
  have hkeep := hfanL
  intro x n hxn hnl
  have hmemV : ∀ m : ℕ, (rhoNode1 FF)^[m] v ∈ V := kchIterInV_p35 hkeep hEE2 hv
  have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1 FF)^[m] v ∈ U := by
    intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
  rw [hxn]
  set x : V3 := (rhoNode1 FF)^[n] v with hXdef
  have hxV : x ∈ V := hmemV n
  have hne : rhoNode1 FF x ≠ x := (kchCharLite_p35 hkeep hEE2 hxV).1
  have hrhoU : rhoNode1 FF x ∈ U := by
    rw [← hU]
    exact ⟨n + 1, Set.mem_Iic.mpr (by omega), Function.iterate_succ_apply' (rhoNode1 FF) n v⟩
  have hsubU : ¬ (U ⊆ {x}) := by
    intro hcon
    exact hne (Set.mem_singleton_iff.mp (hcon hrhoU))
  refine kchAzimCycleEps_p35 U 0 e x hsubU |>.trans ?_
  haveI hne3 : Nonempty V3 := ⟨0⟩
  refine epsFixed_p35 (pr := fun u : V3 => u ≠ x ∧ u ∈ U ∧ ∀ q ∈ U, q ≠ x →
      azim 0 e x u < azim 0 e x q ∨
        azim 0 e x u = azim 0 e x q ∧
          ‖projection (u - 0) (e - 0)‖ ≤ ‖projection (q - 0) (e - 0)‖)
    (a := rhoNode1 FF x) ?_ ?_
  · refine ⟨hne, hrhoU, ?_⟩
    intro q hq hqx
    by_cases hrq : q = rhoNode1 FF x
    · rw [hrq]
      exact Or.inr ⟨rfl, le_refl _⟩
    · exact Or.inl (kchAzimSuccesor_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he x n rfl hnl
        q hq hqx hrq)
  · intro y hy
    by_cases hyq : y = rhoNode1 FF x
    · exact hyq
    · exfalso
      have hsuc := kchAzimSuccesor_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he x n rfl hnl y
        hy.2.1 hy.1 hyq
      rcases hy.2.2 (rhoNode1 FF x) hrhoU hne with h1 | h2
      · exact lt_asymm hsuc h1
      · rw [h2.1] at hsuc
        exact lt_irrefl _ hsuc

/-- PIECE C（SEQUENCE）：HOL `SEQUENCE_OF_RHO_NODE_IS_SUC`（local_lemmas.hl:1270；
LA5:2552）。 -/
theorem kchAzimSequence_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hno2 : ∀ z : V3, z ∈ V → rhoNode1 FF (rhoNode1 FF z) ≠ z)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1 FF)^[n] v → n < l →
      ∀ y : V3, y ∈ U → y ≠ x → y ≠ rhoNode1 FF x →
        azim 0 e y x < azim 0 e y (rhoNode1 FF x) := by
  have hkeep := hfanL
  intro x n hxn hnl y hyU hyx hyrho
  have hne0 : e ≠ 0 := by
    intro hz
    refine (kchCharLite_p35 hkeep hEE2 hv).2 ?_
    exact kchCollinear3Cross_p35.mpr (by rw [he, hz])
  have hdp : 0 < (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) :=
    kchPosDirect_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he 0 (by omega)
  have hnc : ∀ z : V3, z ∈ U → ¬ Collinear3 0 e z :=
    fun z hz => kchNoncolU_p35 hkeep hEE2 hv hU hP h0 hsub he hdp hz
  have hxU : x ∈ U := by
    rw [← hU, hxn]
    exact ⟨n, Set.mem_Iic.mpr (by omega), rfl⟩
  have hsxU : rhoNode1 FF x ∈ U := by
    rw [← hU]
    refine ⟨n + 1, Set.mem_Iic.mpr (by omega), ?_⟩
    rw [hxn]
    exact Function.iterate_succ_apply' (rhoNode1 FF) n v
  have hncx : ¬ Collinear3 0 e x := hnc x hxU
  have hncsx : ¬ Collinear3 0 e (rhoNode1 FF x) := hnc _ hsxU
  have hncy : ¬ Collinear3 0 e y := hnc y hyU
  have hsuc := kchAzimSuccesor_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he x n hxn hnl y
    hyU hyx hyrho
  have hsum := sum4_azim_fan (x := (0:V3)) (v := e) (u := x)
    (w1 := rhoNode1 FF x) (w2 := y) hne0 hncx hncsx hncy hsuc.le
  -- azim 0 e x (ρx) > 0
  have hposx : 0 < azim 0 e x (rhoNode1 FF x) := by
    have hne : azim 0 e x (rhoNode1 FF x) ≠ 0 := by
      intro hcon
      have hposF : 0 < (crossProduct ((e : V3) : Fin 3 → ℝ) ((x : V3) : Fin 3 → ℝ)) ⬝ᵥ
          ((rhoNode1 FF x : V3) : Fin 3 → ℝ) := by
        have h0 := kchPosDirect_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he n hnl
        rw [Function.iterate_succ_apply', ← hxn] at h0
        rw [kchDotCrossCyclic_p35 e x (rhoNode1 FF x), dotProduct_comm]
        exact h0
      obtain ⟨t, ht, hsin⟩ := kchCrossDotSmulSin_p35 (u := e) (v := x)
        (w := rhoNode1 FF x) hne0 hncx
      rw [hcon, Real.sin_zero] at hsin
      have hX0 : (crossProduct ((e : V3) : Fin 3 → ℝ) ((x : V3) : Fin 3 → ℝ)) ⬝ᵥ
          ((rhoNode1 FF x : V3) : Fin 3 → ℝ) = 0 := by
        rw [hsin, mul_zero]
      rw [hX0] at hposF
      exact absurd hposF (by norm_num)
    exact lt_of_le_of_ne (azim_nonneg 0 e x (rhoNode1 FF x)) (fun hcon => hne hcon.symm)
  by_cases hmid : azim 0 e (rhoNode1 FF x) y = 0
  · exfalso
    rw [hmid, add_zero] at hsum
    rw [hsum] at hsuc
    exact lt_irrefl _ hsuc
  · have hxy0 : azim 0 e x y ≠ 0 :=
      fun hcon => lt_irrefl _ (lt_of_le_of_lt (azim_nonneg 0 e x (rhoNode1 FF x))
        (by rwa [hcon] at hsuc))
    have hayx : azim 0 e y x = 2 * Real.pi - azim 0 e x y := by
      rw [azim_compl hncx hncy, if_neg hxy0]
    have haysx : azim 0 e y (rhoNode1 FF x) =
        2 * Real.pi - azim 0 e (rhoNode1 FF x) y := by
      rw [azim_compl hncsx hncy, if_neg hmid]
    rw [hayx, haysx, hsum]
    linarith

/-- PIECE D（V_AZIM）：HOL `V_AZIM_SMALLEST_ELMS`（local_lemmas.hl:1469；
LA5:2624）。 -/
private theorem kchAzimSmallest_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hno2 : ∀ z : V3, z ∈ V → rhoNode1 FF (rhoNode1 FF z) ≠ z)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1 FF)^[l] v = ls)
    (hlsne : ∀ i : ℕ, i < l → ls ≠ (rhoNode1 FF)^[i] v) :
    ∀ y : V3, y ∈ U → y ≠ v → y ≠ ls → azim 0 e ls v < azim 0 e ls y := by
  have hkeep := hfanL
  intro y hyU hyv hyls
  have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1 FF)^[m] v ∈ U := by
    intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
  have hlsU : ls ∈ U := by rw [← hls]; exact hUmem l (Nat.le_refl l)
  have hchain : ∀ i : ℕ, 0 < i → i < l →
      azim 0 e ls v < azim 0 e ls ((rhoNode1 FF)^[i] v) := by
    intro i
    induction i with
    | zero => intro h0; exact absurd h0 (by norm_num)
    | succ i ih =>
      intro hi0 hill
      by_cases hii : i = 0
      · rw [hii]
        have h1l : 1 < l := by omega
        exact kchAzimSequence_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he v 0 rfl (by omega)
          ls hlsU (hlsne 0 (by omega))
          (fun hcon => hlsne 1 h1l (by rw [Function.iterate_succ_apply']; exact hcon))
      · have hilt : i < l := by omega
        have hprev := ih (by omega) hilt
        have hstep := kchAzimSequence_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he
          ((rhoNode1 FF)^[i] v) i rfl hilt ls hlsU (hlsne i hilt)
          (fun hcon => hlsne (i + 1) (by omega) (by rw [Function.iterate_succ_apply']; exact hcon))
        rw [Function.iterate_succ_apply']
        exact lt_trans hprev hstep
  rw [← hU] at hyU
  obtain ⟨k, hkle, hyk⟩ := hyU
  have hkle2 := Set.mem_Iic.mp hkle
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk] at hyk
    exact (hyv hyk.symm).elim
  · by_cases hkl : k = l
    · rw [hkl] at hyk
      exact (hyls (hyk.symm.trans hls)).elim
    · rw [← hyk]
      exact hchain k hk (by omega)

/-- PIECE E（LAST）：HOL `AZIM_LAST_POINT_IN_RHO_SET`（local_lemmas.hl:1566；
LA5:2668；IDENTIFY 面走 `epsFixed_p35` 严格最小唯一化）。 -/
private theorem kchAzimLast_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hno2 : ∀ z : V3, z ∈ V → rhoNode1 FF (rhoNode1 FF z) ≠ z)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1 FF)^[l] v = ls)
    (hlsne : ∀ i : ℕ, i < l → ls ≠ (rhoNode1 FF)^[i] v) :
    azimCycle_p3 U 0 e ls = v := by
  have hkeep := hfanL
  by_cases hl0 : l = 0
  · have hUv : U = {v} := by
      rw [← hU, hl0]
      ext z
      constructor
      · rintro ⟨m, hm, hz⟩
        have hm0 : m = 0 := by
          have hm2 := Set.mem_Iic.mp hm
          omega
        rw [hm0] at hz
        simpa using hz.symm
      · intro hz
        refine ⟨0, Set.mem_Iic.mpr (by omega), ?_⟩
        simpa using (Set.mem_singleton_iff.mp hz).symm
    have hvls : ls = v := by simp only [← hls, hl0, Function.iterate_zero_apply]
    rw [hvls]
    have hsub2 : U ⊆ {v} := by rw [hUv]
    rw [azimCycle_p3, if_pos hsub2]
  · have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1 FF)^[m] v ∈ U := by
      intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
    have hvU : v ∈ U := hUmem 0 (by omega)
    have hvls : v ≠ ls := fun hcon => hlsne 0 (by omega) hcon.symm
    have hsubU : ¬ (U ⊆ {ls}) := by
      intro hcon
      exact hvls (Set.mem_singleton_iff.mp (hcon hvU))
    refine kchAzimCycleEps_p35 U 0 e ls hsubU |>.trans ?_
    haveI hne3 : Nonempty V3 := ⟨0⟩
    refine epsFixed_p35 (pr := fun u : V3 => u ≠ ls ∧ u ∈ U ∧ ∀ q ∈ U, q ≠ ls →
        azim 0 e ls u < azim 0 e ls q ∨
          azim 0 e ls u = azim 0 e ls q ∧
            ‖projection (u - 0) (e - 0)‖ ≤ ‖projection (q - 0) (e - 0)‖)
      (a := v) ?_ ?_
    · refine ⟨hvls, hvU, ?_⟩
      intro q hq hqls
      by_cases hvq : q = v
      · rw [hvq]
        exact Or.inr ⟨rfl, le_refl _⟩
      · exact Or.inl (kchAzimSmallest_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he hls hlsne
          q hq hvq hqls)
    · intro y hy
      by_cases hyv : y = v
      · exact hyv
      · exfalso
        have hsuc := kchAzimSmallest_p35 hkeep hEE2 hno2 hv hU hP h0 hsub he hls hlsne y
          hy.2.1 hyv hy.1
        rcases hy.2.2 v hvU hvls with h1 | h2
        · exact lt_asymm hsuc h1
        · rw [h2.1] at hsuc
          exact lt_irrefl _ hsuc

/-! ### kchmam5 波（ejrcfjd-kchmam5-w1）：hno2（semi-ide）消解两件 + cyclic-set 本体 +
KOMWBWC 三合取收口

本波落栈 5 件 + W4 六件 hno2 V-限制化（语句形 `∀ z ∈ V, …`；唯一使用点
kchPosDirect 内 `hno2 px` 补 `hpxV`），全部零 sorry：

1. `kchPermPowIterate_p35`：`Equiv.Perm` 幂 = 函数迭代（hypermap 轨道层 iterate 桥）。
2. `kchOrbitMapV_p35`（HOL `LOCAL_FAN_ORBIT_MAP_V`，local_lemmas.hl:469；LA5:1272）：
   LocalFan + 双邻居 ⇒ `∀ v ∈ V, orbitF_p3 (rhoNode1 FF) v = V`。路线（HOL
   WRGCVDR 面的 p35 重建，免 BIJ_BETWEEN_FF_AND_V）：faceMap 幂 dart 的首坐标按
   ρ 推进（`kchRhoDet_p35`）+ FF = faceMap-轨道（LocalFan def 展开）+
   `(v, ρv) ∈ FF`（lfVertKit）⇒ V = witness 首坐标的 ρ-轨道；faceMap 在有限
   dart 集内置换出正周期（`PermutesOn.pow_ncard_orbitMap_apply_self`）+
   周期平移不变 ⇒ 轨道与基点无关。
3. `kchNoTwoV_p35`（HOL `LOCAL_FAN_NOT_TWO_V_IN_E` + `LOCAL_FAN_IMP_NOT_SEMI_IDE`
   的 p35 面，local_lemmas.hl:441/:671；LA5:1272-1286）：V 限制形 semi-ide
   `∀ z ∈ V, ρ(ρz) ≠ z`（HOL NOT_SEMI_IDE 本即 V 限制形）。路线：ρ²z = z ⇒
   轨道 {z, ρz}（kchPeriodMod 2-归约）= V ⇒ V 二元 ρ-圈 ⇒
   FF = {(z,ρz),(ρz,z)}、dart1OfFan = FF（自环 dart 由 EE 两邻居剔除）⇒
   CARD dart = 2 而 dih2k 首合取 CARD dart = 2 * CARD FF = 4，矛盾。
   即 W4 azim 五件 + kchPosDirect 的 `hno2` 前件消解。
4. `kchPlaneOrth_p35` + `kchLfCyclicSet_p35`（HOL `LOCAL_FAN_IMP_CYCLIC_SET`
   本体，local_lemmas.hl:534；ORTHONORMAL_CYCLIC 路线 local_lemmas.hl:106）：
   `cyclicSet_p3 U 0 e` 四合取（0 ≠ e、U 有限、轴向系数消零、U ∩ 轴线 = ∅）；
   平面正交核 = 混积循环恒等式（kchDotCrossCyclic_p35）+ 平面确定性
   （kchPlaneDet_p35 已在栈）。l = 0 退化支：U = {v} 单点直驳。
5. `kchKOMWBWC_face_p35`：KOMWBWC 三合取全收口（kchLfCyclicSet + kchPosDirect +
   kchAzimFirst + kchAzimLast，hno2 槽 = kchNoTwoV_p35），形
   `LocalFan → (∀ u ∈ V, EE = 2) → kchKOMWBWC_p35`。

残点交接（kchmam6 总装）：OZQVSFF（ll:2056）独立小波未动；KCHMAMG 总装未动。 -/

/-- `Equiv.Perm` 的幂即函数迭代（hypermap 轨道层的 iterate 桥）。 -/
theorem kchPermPowIterate_p35 {α : Type*} (f : Equiv.Perm α) (x : α) (n : ℕ) :
    (f ^ n) x = f^[n] x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']

/-- 件1（HOL `LOCAL_FAN_ORBIT_MAP_V`）：ρ-轨道全等于 V。 -/
theorem kchOrbitMapV_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∀ v : V3, v ∈ V → orbitF_p3 (rhoNode1 FF) v = V := by
  have hkeep := hfanL
  obtain ⟨hF, x0, hx0, hFF, -, -⟩ := hfanL
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  set H := Fan.hypermapOfFan 0 V E hF with hHdef
  have hcoe : (H.darts : Set (V3 × V3)) = Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx0
  have hface1 : ∀ d ∈ Fan.dart1OfFan V E, (H.faceMap d).1 = d.2 := by
    intro d hd
    rw [hypermapOfFan_face_apply_p35 hF d, if_pos hd]
  -- FF 内 dart 首坐标按 ρ 推进
  have hmemFF : ∀ n : ℕ, H.faceMap^[n] x0 ∈ FF := by
    intro n
    rw [hFF]
    exact ⟨n, kchPermPowIterate_p35 H.faceMap x0 n⟩
  have hshift : ∀ n : ℕ, (H.faceMap^[n] x0).1 = (rhoNode1 FF)^[n] x0.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hd : H.faceMap^[k] x0 ∈ FF := hmemFF k
      have hstep : H.faceMap^[k + 1] x0 = H.faceMap (H.faceMap^[k] x0) :=
        Function.iterate_succ_apply' H.faceMap k x0
      have h2 : (H.faceMap (H.faceMap^[k] x0)).1 = (H.faceMap^[k] x0).2 :=
        hface1 _ (hFFsub hd)
      have h3 : (H.faceMap^[k] x0).2 = rhoNode1 FF (H.faceMap^[k] x0).1 :=
        (kchRhoDet_p35 hkeep hEE2 (by simpa using hd)).symm
      rw [hstep, h2, h3, ih, Function.iterate_succ_apply']
  -- V = FF 的首坐标像
  have hVimg : V = (fun d : V3 × V3 => d.1) '' FF := by
    ext z
    constructor
    · intro hz
      exact ⟨(z, rhoNode1 FF z), (lfVertKit_p35 hkeep hEE2 hz).1, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (kchDartInV_p35 hkeep hd).1
  -- witness 首（x0.1）的 ρ-轨道即 V
  have hstage : orbitF_p3 (rhoNode1 FF) x0.1 = V := by
    ext y
    constructor
    · rintro ⟨n, hn⟩
      rw [hVimg]
      exact ⟨H.faceMap^[n] x0, hmemFF n, (hshift n).trans hn⟩
    · intro hy
      have hd : (y, rhoNode1 FF y) ∈ FF := (lfVertKit_p35 hkeep hEE2 hy).1
      rw [hFF] at hd
      obtain ⟨n, hn⟩ := hd
      refine ⟨n, ?_⟩
      rw [← hshift n, ← kchPermPowIterate_p35 H.faceMap x0 n, hn]
  -- faceMap 周期（有限 dart 集）
  have hOrbFin : (orbitMap H.faceMap x0).Finite := by
    refine Set.Finite.subset H.darts.finite_toSet ?_
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx0
  set c := (orbitMap H.faceMap x0).ncard with hcdef
  have hc0 : 0 < c := (Set.ncard_pos hOrbFin).mpr ⟨x0, ⟨0, by simp⟩⟩
  have hpow : H.faceMap^[c] x0 = x0 :=
    (kchPermPowIterate_p35 H.faceMap x0 c).symm.trans
      (H.faceMap_permutes.pow_ncard_orbitMap_apply_self x0)
  have hrhoper : (rhoNode1 FF)^[c] x0.1 = x0.1 := by
    have h1 := congrArg (fun d : V3 × V3 => d.1) hpow
    rwa [hshift c] at h1
  -- 轨道平移不变（周期 c）
  have hshiftorb : ∀ m : ℕ, orbitF_p3 (rhoNode1 FF) ((rhoNode1 FF)^[m] x0.1)
      = orbitF_p3 (rhoNode1 FF) x0.1 := by
    intro m
    ext y
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + m, by rw [Function.iterate_add_apply]; exact hk⟩
    · rintro ⟨n, hn⟩
      have hmod : m % c < c := Nat.mod_lt m hc0
      have hdm : m / c * c + m % c = m := Nat.div_add_mod' m c
      have hsplit : (m / c + 1) * c = m / c * c + c := by ring
      have hcK : m ≤ (m / c + 1) * c := by omega
      refine ⟨n + (m / c + 1) * c - m, ?_⟩
      have hK2 : n + (m / c + 1) * c - m + m = n + (m / c + 1) * c := by omega
      rw [← Function.iterate_add_apply, hK2, Function.iterate_add_apply,
        kchPeriodMul_p35 (rhoNode1 FF) hrhoper (m / c + 1)]
      exact hn
  intro v hv
  rw [← hstage] at hv
  obtain ⟨m, hm⟩ := hv
  rw [← hm, hshiftorb m, hstage]

/-- 件2（HOL `LOCAL_FAN_NOT_TWO_V_IN_E` + `LOCAL_FAN_IMP_NOT_SEMI_IDE` 的 p35 面）：
V 限制形 semi-ide —— W4 azim 五件与 kchPosDirect 的 `hno2` 前件即此。 -/
theorem kchNoTwoV_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∀ z : V3, z ∈ V → rhoNode1 FF (rhoNode1 FF z) ≠ z := by
  have hkeep := hfanL
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfanL
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  obtain ⟨hcard, -, -, -, -⟩ := hdih
  have hVE : (⋃₀ E) ⊆ V := hF.1
  intro z hzV hcon
  have hane : rhoNode1 FF z ≠ z := (kchCharLite_p35 hkeep hEE2 hzV).1
  have haV : rhoNode1 FF z ∈ V := kchIterInV_p35 hkeep hEE2 hzV 1
  -- ρ²z = z ⇒ 迭代 2-周期归约
  have hfix2 : (rhoNode1 FF)^[2] z = z := hcon
  have hmem2 : ∀ k : ℕ, (rhoNode1 FF)^[k] z ∈ ({z, rhoNode1 FF z} : Set V3) := by
    intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [kchPeriodMod_p35 (rhoNode1 FF) hfix2 k, h]
      exact Set.mem_insert _ _
    · rw [kchPeriodMod_p35 (rhoNode1 FF) hfix2 k, h]
      exact Set.mem_insert_of_mem _ rfl
  -- V = {z, ρz}
  have hV2 : V = ({z, rhoNode1 FF z} : Set V3) := by
    have horb := kchOrbitMapV_p35 hkeep hEE2 z hzV
    ext y
    constructor
    · intro hy
      rw [← horb] at hy
      obtain ⟨k, hk⟩ := hy
      rw [← hk]
      exact hmem2 k
    · intro hy
      rw [← horb]
      rcases Set.mem_insert_iff.mp hy with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
  -- FF = 两个 dart
  have hfwd : (z, rhoNode1 FF z) ∈ FF := (lfVertKit_p35 hkeep hEE2 hzV).1
  have hbwd : (rhoNode1 FF z, z) ∈ FF := by
    have h1 := (lfVertKit_p35 hkeep hEE2 haV).1
    rwa [hcon] at h1
  have hne2 : (z, rhoNode1 FF z) ≠ (rhoNode1 FF z, z) := by
    intro hh
    exact hane (congrArg Prod.fst hh).symm
  have hneIns : (z, rhoNode1 FF z) ∉ ({(rhoNode1 FF z, z)} : Set (V3 × V3)) := by
    intro hh
    exact hne2 (Set.mem_singleton_iff.mp hh)
  have hFFeq : FF = ({(z, rhoNode1 FF z), (rhoNode1 FF z, z)} : Set (V3 × V3)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨d1, d2⟩ := d
      have h1 := kchDartInV_p35 hkeep hd
      have h2 := kchDartNonColl_p35 hkeep hd
      have h3 : d1 ≠ d2 := by
        intro hcc
        refine h2 ?_
        rw [hcc]
        simpa using collinear_pair ℝ (0:V3) d2
      have h4 : d1 ∈ ({z, rhoNode1 FF z} : Set V3) := by rw [← hV2]; exact h1.1
      have h5 : d2 ∈ ({z, rhoNode1 FF z} : Set V3) := by rw [← hV2]; exact h1.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4 h5
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
      · exact absurd (h4.trans h5.symm) h3
      · rw [h4, h5]
        exact Set.mem_insert _ _
      · rw [h4, h5]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · exact absurd (h5.trans h4.symm).symm h3
    · rintro (h | h)
      · rw [h]
        exact hfwd
      · rw [Set.mem_singleton_iff.mp h]
        exact hbwd
  -- 自环 dart 剔除（EE 两邻居）
  have hzNE : (z:V3) ∉ EE_p3 z E := by
    rw [(lfVertKit_p35 hkeep hEE2 hzV).2.2.2.2.1]
    intro hmem
    rcases Set.mem_insert_iff.mp hmem with h | h
    · exact hane h.symm
    · have hiv : rhoNode1 FF (ivsRhoNode1 FF z) = z := (lfVertKit_p35 hkeep hEE2 hzV).2.2.1
      rw [← h] at hiv
      exact hane hiv
  have hEEa : EE_p3 (rhoNode1 FF z) E = {z, ivsRhoNode1 FF (rhoNode1 FF z)} := by
    have h := (lfVertKit_p35 hkeep hEE2 haV).2.2.2.2.1
    rwa [hcon] at h
  have haNE : rhoNode1 FF z ∉ EE_p3 (rhoNode1 FF z) E := by
    rw [hEEa]
    intro hmem
    rcases Set.mem_insert_iff.mp hmem with h | h
    · exact hane h
    · have hiv : rhoNode1 FF (ivsRhoNode1 FF (rhoNode1 FF z)) = rhoNode1 FF z :=
        (lfVertKit_p35 hkeep hEE2 haV).2.2.1
      rw [← h] at hiv
      exact hane (hiv.symm.trans hcon)
  have hcoe : ((Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3)) = Fan.dart1OfFan V E :=
    hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn (Fan.hypermapOfFan 0 V E hF).faceMap_permutes hx0
  -- dart1OfFan = FF
  have hdart1 : Fan.dart1OfFan V E = FF := by
    refine Set.Subset.antisymm ?_ hFFsub
    intro d hd
    obtain ⟨d1, d2⟩ := d
    rw [Fan.dart1OfFan, Set.mem_setOf_eq] at hd
    have h1 : d1 ∈ V := hVE (Set.mem_sUnion_of_mem (Set.mem_insert _ _) hd)
    have h2 : d2 ∈ V := hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hd)
    have hdne : d1 ≠ d2 := by
      intro hcc
      rw [hcc] at hd
      have hd2 : ({d2, d2} : Set V3) ∈ E := by simpa using hd
      have hm : d2 ∈ EE_p3 d2 E := by
        show ({d2, d2} : Set V3) ∈ E
        exact hd2
      rw [(lfVertKit_p35 hkeep hEE2 h2).2.2.2.2.1] at hm
      rcases Set.mem_insert_iff.mp hm with h | h
      · exact (kchCharLite_p35 hkeep hEE2 h2).1 h.symm
      · have hiv : rhoNode1 FF (ivsRhoNode1 FF d2) = d2 :=
          (lfVertKit_p35 hkeep hEE2 h2).2.2.1
        rw [← h] at hiv
        exact (kchCharLite_p35 hkeep hEE2 h2).1 hiv
    have h4 : d1 ∈ ({z, rhoNode1 FF z} : Set V3) := by rw [← hV2]; exact h1
    have h5 : d2 ∈ ({z, rhoNode1 FF z} : Set V3) := by rw [← hV2]; exact h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4 h5
    rw [hFFeq]
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
    · exact absurd (h4.trans h5.symm) hdne
    · rw [h4, h5]
      exact Set.mem_insert _ _
    · rw [h4, h5]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exact absurd (h5.trans h4.symm).symm hdne
  -- 计数矛盾：CARD dart = 2 * CARD FF（dih2k 首合取）
  have hFFcard : FF.ncard = 2 := by
    rw [hFFeq, Set.ncard_insert_of_notMem hneIns, Set.ncard_singleton]
  have h1 : ((Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3)).ncard = 2 := by
    have h2s : ((Fan.hypermapOfFan 0 V E hF).darts : Set (V3 × V3))
        = ({(z, rhoNode1 FF z), (rhoNode1 FF z, z)} : Set (V3 × V3)) := by
      rw [hypermapOfFan_darts_p35 hF, hdart1]
      exact hFFeq
    rw [h2s, Set.ncard_insert_of_notMem hneIns, Set.ncard_singleton]
  rw [Set.ncard_coe_finset (Fan.hypermapOfFan 0 V E hF).darts] at h1
  rw [h1] at hcard
  rw [hFFcard] at hcard
  norm_num at hcard

/-- 平面正交核：span{v,w} 内向量与轴 v×w 垂直（cyclic-set 的两合取共用）。 -/
private theorem kchPlaneOrth_p35 (s t : ℝ) (cv cw : Fin 3 → ℝ) :
    (s • cv + t • cw) ⬝ᵥ (crossProduct cv cw) = 0 := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
  have hv : cv ⬝ᵥ (crossProduct cv cw) = 0 := by
    rw [← cross_anticomm cw cv, dotProduct_neg, dotProduct_comm,
      kchDotCrossCyclic_p35 cw cv cv, kchCrossSelf0_p35 cv, dotProduct_zero]
    norm_num
  have hw : cw ⬝ᵥ (crossProduct cv cw) = 0 := by
    have hcc : cw ⬝ᵥ (crossProduct cv cw)
        = (crossProduct cv cw) ⬝ᵥ cw := dotProduct_comm _ _
    rw [hcc, kchDotCrossCyclic_p35 cv cw cw, kchCrossSelf0_p35 cw, dotProduct_zero]
  rw [hv, hw]
  ring

/-- 件3（HOL `LOCAL_FAN_IMP_CYCLIC_SET` 本体；ORTHONORMAL_CYCLIC 路线）：
cyclicSet_p3 U 0 e 四合取。 -/
private theorem kchLfCyclicSet_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    cyclicSet_p3 U 0 e := by
  have hkeep := hfanL
  have hmemV : ∀ n : ℕ, (rhoNode1 FF)^[n] v ∈ V := kchIterInV_p35 hfanL hEE2 hv
  have hUmem : ∀ n : ℕ, n ≤ l → (rhoNode1 FF)^[n] v ∈ U := by
    intro n hn; rw [← hU]; exact ⟨n, hn, rfl⟩
  have hVne0 : ∀ w : V3, w ∈ V → w ≠ (0:V3) := fun w hw he2 => hfanL.1.2.2.2.1 (he2 ▸ hw)
  have hne0 : e ≠ 0 := by
    intro hzc
    refine (kchCharLite_p35 hkeep hEE2 hv).2 ?_
    exact kchCollinear3Cross_p35.mpr (by rw [he, hzc])
  have hcene : ((e : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro hcc
    exact hne0 (kchCoeInj_p35 (hcc.trans kchCoeZero_p35.symm))
  have hcedot : 0 < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) :=
    kchDotSelfPos_p35 hcene
  have hecoe : ((e : V3) : Fin 3 → ℝ)
      = crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1 FF v : V3) : Fin 3 → ℝ) := by
    rw [← he]
  have hv0 : ((v : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    rw [hecoe]; simpa using kchPlaneOrth_p35 (1:ℝ) 0 _ _
  have hw0 : ((rhoNode1 FF v : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    rw [hecoe]; simpa using kchPlaneOrth_p35 (0:ℝ) (1:ℝ) _ _
  have hUfin : U.Finite := by
    rw [← hU]
    refine Set.Finite.subset (Finset.finite_toSet
      ((Finset.range (l + 1)).image fun n : ℕ => (rhoNode1 FF)^[n] v)) ?_
    rintro y ⟨n, hn, rfl⟩
    have hnle : n ≤ l := Set.mem_Iic.mp hn
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
  refine ⟨hne0.symm, hUfin, ?_, ?_⟩
  · -- 轴向系数消零
    intro p hp q hq h hpq
    by_cases hl0 : l = 0
    · -- l = 0：U = {v}，p = q = v
      have hz1 : p = v := by
        rw [← hU, hl0] at hp
        obtain ⟨k, hkle, hzk⟩ := hp
        have hk0 : k = 0 := by have := Set.mem_Iic.mp hkle; omega
        rw [hk0] at hzk
        simpa using hzk.symm
      have hz2 : q = v := by
        rw [← hU, hl0] at hq
        obtain ⟨k, hkle, hzk⟩ := hq
        have hk0 : k = 0 := by have := Set.mem_Iic.mp hkle; omega
        rw [hk0] at hzk
        simpa using hzk.symm
      exact hz1.trans hz2.symm
    · -- l ≥ 1：平面确定性 + 正交消零
      have hvP : v ∈ P := hsub (hUmem 0 (by omega))
      have hrhoP : rhoNode1 FF v ∈ P := hsub (hUmem 1 (by omega))
      have hncVR : ¬ Collinear ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) :=
        (kchCharLite_p35 hkeep hEE2 hv).2
      have hsub0 : ({(0:V3), v, rhoNode1 FF v} : Set V3) ⊆ P := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | hw
        · exact h0
        · rcases hw with rfl | rfl
          · exact hvP
          · exact hrhoP
      have hspan : affineSpan ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) = P :=
        kchPlaneDet_p35 hP hsub0 hncVR
      have hdec : ∀ u ∈ U, ∃ s t : ℝ, u = s • v + t • rhoNode1 FF v := by
        intro u hu
        have huP : u ∈ P := hsub hu
        rw [← hspan] at huP
        exact kchPosAffSpanOrigin_p35 huP
      obtain ⟨s1, t1, h1⟩ := hdec p hp
      obtain ⟨s2, t2, h2⟩ := hdec q hq
      have hpq1 : ((p : V3) : Fin 3 → ℝ)
          = s1 • ((v : V3) : Fin 3 → ℝ) + t1 • ((rhoNode1 FF v : V3) : Fin 3 → ℝ) := by
        rw [h1]; rfl
      have hpq2 : ((q : V3) : Fin 3 → ℝ)
          = s2 • ((v : V3) : Fin 3 → ℝ) + t2 • ((rhoNode1 FF v : V3) : Fin 3 → ℝ) := by
        rw [h2]; rfl
      have hsub' : ((p - q : V3) : Fin 3 → ℝ)
          = (s1 - s2) • ((v : V3) : Fin 3 → ℝ)
            + (t1 - t2) • ((rhoNode1 FF v : V3) : Fin 3 → ℝ) := by
        rw [kchCoeSub_p35, hpq1, hpq2]
        module
      have hpm : ((p - q : V3) : Fin 3 → ℝ)
          = h • (((0:V3) - e : V3) : Fin 3 → ℝ) :=
        congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hpq
      have hde : (((0:V3) - e : V3) : Fin 3 → ℝ)
          = (0 : Fin 3 → ℝ) - ((e : V3) : Fin 3 → ℝ) := by
        rw [kchCoeSub_p35, kchCoeZero_p35]
      have hce0 : ((p - q : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
        rw [hsub', add_dotProduct, smul_dotProduct, smul_dotProduct, hv0, hw0]
        ring
      have hzero' : ((p - q : V3) : Fin 3 → ℝ) ⬝ᵥ (((0:V3) - e : V3) : Fin 3 → ℝ) = 0 := by
        rw [hde, dotProduct_sub, dotProduct_zero, hce0, sub_zero]
      have h2 : ((p - q : V3) : Fin 3 → ℝ) ⬝ᵥ (((0:V3) - e : V3) : Fin 3 → ℝ)
          = h * ((((0:V3) - e : V3) : Fin 3 → ℝ) ⬝ᵥ
            (((0:V3) - e : V3) : Fin 3 → ℝ)) := by
        rw [hpm, smul_dotProduct, smul_eq_mul]
      have hmul : h * ((((0:V3) - e : V3) : Fin 3 → ℝ) ⬝ᵥ
          (((0:V3) - e : V3) : Fin 3 → ℝ)) = 0 := by
        rw [← h2, hzero']
      have hdepos : 0 < (((0:V3) - e : V3) : Fin 3 → ℝ)
            ⬝ᵥ (((0:V3) - e : V3) : Fin 3 → ℝ) := by
        rw [hde, zero_sub, dotProduct_neg, dotProduct_comm, dotProduct_neg, neg_neg]
        exact hcedot
      have hh0 : h = 0 := by
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact h0
        · exact absurd h0 hdepos.ne'
      rw [hh0, zero_smul] at hpq
      exact sub_eq_zero.mp hpq
  · -- U ∩ 轴线 = ∅
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro z ⟨hzU, hzL⟩
    have hzL2 : z ∈ affineSpan ℝ ({(0:V3), e, (0:V3)} : Set V3) := by
      have hsub3 : ({(0:V3), e} : Set V3) ⊆ ({(0:V3), e, (0:V3)} : Set V3) := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
        tauto
      exact affineSpan_mono ℝ hsub3 hzL
    have hzV2 : z ∈ V := by
      rw [← hU] at hzU
      obtain ⟨k, -, hzk⟩ := hzU
      rw [← hzk]
      exact hmemV k
    have hzP : z ∈ P := hsub hzU
    by_cases hl0 : l = 0
    · -- l = 0：z = v，v ∈ 轴线 ⇒ 正交矛盾
      have hzv : z = v := by
        rw [← hU, hl0] at hzU
        obtain ⟨k, hkle, hzk⟩ := hzU
        have hk0 : k = 0 := by have := Set.mem_Iic.mp hkle; omega
        rw [hk0] at hzk
        simpa using hzk.symm
      obtain ⟨s, t, hs⟩ := kchPosAffSpanOrigin_p35 (a := e) (b := (0:V3)) hzL2
      have hzse : z = s • e := by rw [hs]; simp
      have hA : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
        rw [hzv]; exact hv0
      have hB : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)
          = s * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) := by
        rw [hzse, kchCoeSmul_p35, smul_dotProduct, smul_eq_mul]
      have hs0 : s = 0 := by
        have hprod := hA.symm.trans hB
        rcases mul_eq_zero.mp hprod.symm with h | h
        · exact h
        · exact absurd h hcedot.ne'
      rw [hs0, zero_smul] at hzse
      exact absurd (by rw [hzse] : z = (0:V3)) (hVne0 z hzV2)
    · -- l ≥ 1：z ∈ P = affSpan{0,v,ρv} 且 z ∈ 轴线 ⇒ z = 0
      have hvP : v ∈ P := hsub (hUmem 0 (by omega))
      have hrhoP : rhoNode1 FF v ∈ P := hsub (hUmem 1 (by omega))
      have hncVR : ¬ Collinear ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) :=
        (kchCharLite_p35 hkeep hEE2 hv).2
      have hsub0 : ({(0:V3), v, rhoNode1 FF v} : Set V3) ⊆ P := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | hw
        · exact h0
        · rcases hw with rfl | rfl
          · exact hvP
          · exact hrhoP
      have hspan : affineSpan ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) = P :=
        kchPlaneDet_p35 hP hsub0 hncVR
      obtain ⟨s1, t1, h1⟩ := by
        have hzP2 : z ∈ (affineSpan ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) : Set V3) := by
          rw [hspan]; exact hzP
        exact kchPosAffSpanOrigin_p35 (a := v) (b := rhoNode1 FF v) hzP2
      obtain ⟨s, t, hs⟩ := kchPosAffSpanOrigin_p35 (a := e) (b := (0:V3)) hzL2
      have hzse : z = s • e := by rw [hs]; simp
      have hA : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
        have hzcoe : ((z : V3) : Fin 3 → ℝ)
            = s1 • ((v : V3) : Fin 3 → ℝ) + t1 • ((rhoNode1 FF v : V3) : Fin 3 → ℝ) := by
          rw [h1]; rfl
        rw [hzcoe, add_dotProduct, smul_dotProduct, smul_dotProduct, hv0, hw0]
        ring
      have hB : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)
          = s * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) := by
        rw [hzse, kchCoeSmul_p35, smul_dotProduct, smul_eq_mul]
      have hs0 : s = 0 := by
        have hprod := hA.symm.trans hB
        rcases mul_eq_zero.mp hprod.symm with h | h
        · exact h
        · exact absurd h hcedot.ne'
      rw [hs0, zero_smul] at hzse
      exact absurd (by rw [hzse] : z = (0:V3)) (hVne0 z hzV2)

/-- 件4：KOMWBWC 三合取全收口（cyclic-set + pos-direct + azim FIRST/LAST；
hno2 槽 = kchNoTwoV_p35）。 -/
private theorem kchKOMWBWC_face_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    kchKOMWBWC_p35 := by
  intro V E FF hfanL hEE2 v hv l U hU P hP h0 hsub e he
  refine ⟨kchLfCyclicSet_p35 hfanL hEE2 hv hU hP h0 hsub he, ?_, ?_⟩
  · intro i hi
    refine ⟨kchPosDirect_p35 hfanL hEE2 (kchNoTwoV_p35 hfanL hEE2) hv hU hP h0 hsub he i hi,
      ?_⟩
    intro x n hxn hnl
    exact kchAzimFirst_p35 hfanL hEE2 (kchNoTwoV_p35 hfanL hEE2) hv hU hP h0 hsub he x n
      hxn hnl
  · intro ls hls hlsne
    exact kchAzimLast_p35 hfanL hEE2 (kchNoTwoV_p35 hfanL hEE2) hv hU hP h0 hsub he hls
      hlsne

/-! ### suffix M2+FIN final state (LA35Sfx31u lines 11..; 28 duplicates skipped) -/

/-! ## KCHMAMG 总装波（ejrcfjd-kchmam6-w1）：hlsne 桥 + arcV/dihV 桥 + KCHMAMG_thm_p35

HOL `KCHMAMG`（local_lemmas.hl:3197）总装。W5 交接路线落地形：

1. `kchCardFFeqV_p35`：`FF.ncard = V.ncard`（`v ↦ (v, ρv)` 的 V→FF 像集实现：
   满射 = lfVertKit_p35.1，FF 内 dart 次坐标 = ρ 首坐标（kchRhoDet_p35），
   `Set.InjOn.ncard_image` 收卡——W5 交接注记的「fst 双向」）。
2. `kchHlsneOfCard_p35`（W5 交接注记的 `l < CARD FF ⟹ hlsne` 桥）：
   轨道周期 p = V.ncard = FF.ncard（kchOrbitCycle_p35 + 件1），
   `i < l < p ⟹ ls = ρ^[l] v ≠ ρ^[i] v`（kchOrbitCycle 两两相异输出）。
3. `kchArcVScale_p35` / `kchDihvEqArcV_p35`：LA5 `WHEN_A_B_POS_ARCV_STABLE`
   （trig2.hl:2665，LA5:5711）与 `la5_dihv_eq_arcv`（LA5:5724）的 `_p3`
   API 转写：正数缩放消去 + `dihV 0 e x y = arcV 0 x y`（x, y ⊥ e 且 e·e > 0）。
4. `kchCrossTriple_p35`：HOL `CROSS_TRIPLE`（KCHMAMG :3437 消费形）
   `(e × x) ⬝ y = (x × y) ⬝ e`。
5. `KCHMAMG_thm_p35`（public 总装定理）：`LocalFan + hEE2 + 半圈输入面
   （V 落在过 0 平面 P + 内角平角面）⟹ KCHMAMG 结论体`（即 `KCHMAMG_p35`
   去掉 `ConvexLocalFan → Circular →` 前件的结论形）。装配路：
   kchOrbitMapV_p35 → kchOrbitCycle_p35 取周期 p，U = V（Iic p 像；
   ρ^[p] v = v 使 `n ≤ p` 像 = `n < p` 像），kchKOMWBWC_face_p35 在
   `l = p` 处整圈收口——pos 面覆盖含回边 `(ρ^[p-1]v, v)` 的全部 p 条环边、
   azimCycle 面由前件直覆盖全体点，**免末点合取**（故免 hlsne；桥件2独立
   落栈备用）。azim < π 由 kchSinAzimCrossSign_p35 反证（JBDNJJB 面）；
   azim = dihV 由 `azim_dihv_same`（Kepler.Geom，非共线面 =
   kchNotCollinear3_of_cyclicSet_p35）；azim = arcV 由件3（⊥e 面 =
   kchCrossDotZero_of_mem_p35 + V ⊆ P + 平面重合 kchPlaneDet_p35）。
   未闭两槽（OZQVSFF 链，LA5 `_p2` 版即 la5_interior_angle_pi，≈150+ 行
   独立波）以半圈输入面显式承入：`hplane`（A = P 槽 + V ⊆ A 槽 +
   ⊥e 面输入）与 `hint`（interiorAngle1 = π 槽）。
-/

/-- 轴向 cross 置换（HOL `CROSS_TRIPLE` 的消费形态）：
`(e × x) ⬝ y = (x × y) ⬝ e`。 -/
private theorem kchCrossTriple_p35 (e x y : Fin 3 → ℝ) :
    (crossProduct e x) ⬝ᵥ y = (crossProduct x y) ⬝ᵥ e := by
  rw [dotProduct_comm, triple_product_permutation y e x, dotProduct_comm]

/-- LA5 `WHEN_A_B_POS_ARCV_STABLE`（trig2.hl:2665；LA5:5711）转写：
正数缩放任一自变元不改变 `arcV 0 _ _`。 -/
private theorem kchArcVScale_p35 {a b : ℝ} {x y : V3} (ha : 0 < a) (hb : 0 < b) :
    arcV 0 x y = arcV 0 (a • x) (b • y) := by
  have hcoe : ∀ z : V3, (((z - (0:V3) : V3)) : Fin 3 → ℝ) = ((z : V3) : Fin 3 → ℝ) := by
    intro z; rw [kchCoeSub_p35, kchCoeZero_p35, sub_zero]
  have hsm : ∀ (s : ℝ) (z : V3),
      (((s • z - (0:V3) : V3)) : Fin 3 → ℝ) = s • ((z : V3) : Fin 3 → ℝ) := by
    intro s z; rw [hcoe, kchCoeSmul_p35]
  have harg : (((x - (0:V3) : V3)) ⬝ᵥ ((y - (0:V3) : V3)))
        / (dist x (0:V3) * dist y (0:V3))
      = (((a • x - (0:V3) : V3)) ⬝ᵥ ((b • y - (0:V3) : V3)))
        / (dist (a • x) (0:V3) * dist (b • y) (0:V3)) := by
    have hd1 : dist (a • x) (0:V3) = a * dist x (0:V3) := by
      rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hd2 : dist (b • y) (0:V3) = b * dist y (0:V3) := by
      rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    rw [hd1, hd2]
    have hnum : (((a • x - (0:V3) : V3)) ⬝ᵥ ((b • y - (0:V3) : V3)))
        = a * b * (((x - (0:V3) : V3)) ⬝ᵥ ((y - (0:V3) : V3))) := by
      show (((a • x - (0:V3) : V3)) : Fin 3 → ℝ) ⬝ᵥ
          (((b • y - (0:V3) : V3)) : Fin 3 → ℝ)
          = a * b * ((((x - (0:V3) : V3)) : Fin 3 → ℝ) ⬝ᵥ
            (((y - (0:V3) : V3)) : Fin 3 → ℝ))
      rw [hsm a x, hsm b y, hcoe x, hcoe y, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [hnum]
    by_cases hden : dist x (0:V3) * dist y (0:V3) = 0
    · rcases mul_eq_zero.mp hden with h | h
      · have hx0 : x = 0 := dist_eq_zero.mp h
        have hz : (((x - (0:V3) : V3)) ⬝ᵥ ((y - (0:V3) : V3))) = 0 := by
          show (((x - (0:V3) : V3)) : Fin 3 → ℝ) ⬝ᵥ
            (((y - (0:V3) : V3)) : Fin 3 → ℝ) = 0
          rw [hx0, kchCoeSub_p35, kchCoeSub_p35, kchCoeZero_p35, sub_zero, sub_zero,
            dotProduct_comm, dotProduct_zero]
        rw [hz]
        norm_num
      · have hy0 : y = 0 := dist_eq_zero.mp h
        have hz : (((x - (0:V3) : V3)) ⬝ᵥ ((y - (0:V3) : V3))) = 0 := by
          show (((x - (0:V3) : V3)) : Fin 3 → ℝ) ⬝ᵥ
            (((y - (0:V3) : V3)) : Fin 3 → ℝ) = 0
          rw [hy0, kchCoeSub_p35, kchCoeSub_p35, kchCoeZero_p35, sub_zero, sub_zero,
            dotProduct_zero]
        rw [hz]
        norm_num
    · field_simp
  rw [arcV, arcV]
  exact congrArg Real.arccos harg

/-- `dihV 0 Ex x y = arcV 0 x y`：底矢 Ex 与两点正交且自点积为正
（LA5 `la5_dihv_eq_arcv`，LocalAuto5.lean:5724，`_p3` API 转写）。 -/
private theorem kchDihvEqArcV_p35 {Ex x y : V3}
    (hxe : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ) = 0)
    (hye : ((y : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ) = 0)
    (hE : 0 < ((Ex : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ)) :
    dihV 0 Ex x y = arcV 0 x y := by
  have hxeV : ((x : V3) ⬝ᵥ (Ex : V3)) = 0 := by
    show ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ) = 0
    exact hxe
  have hyeV : ((y : V3) ⬝ᵥ (Ex : V3)) = 0 := by
    show ((y : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ) = 0
    exact hye
  simp only [dihV, hxeV, hyeV, zero_smul, sub_zero]
  exact (kchArcVScale_p35 hE hE).symm

set_option Elab.async false in
set_option maxHeartbeats 10000000 in
/- **KCHMAMG azim 四合取助手**（总装的 per-vertex 槽封装）：给定 KOMWBWC
在基点 `x0.1` 处的整圈收口输出（cyclic 集 + `∀ i < p` pos/azimCycle 面）与
周期 `p`、平面重合面、轴定义，出每个环点的
`azimCycle = ρ`、`azim = dihV`、`azim = arcV`、`azim < π` 四合取。 -/

private theorem kchAzimQuad_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {x0 : V3 × V3} {p : ℕ} {P : Set V3} {e : V3}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv0 : x0.1 ∈ V) (hcy : cyclicSet_p3 V 0 e) (hpos : ∀ i : ℕ, i < p →
      0 < ((WithLp.toLp 2 (crossProduct
          (((rhoNode1 FF)^[i] x0.1 : V3) : Fin 3 → ℝ)
          (((rhoNode1 FF)^[i + 1] x0.1 : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ)) ∧
      ∀ x : V3, ∀ n : ℕ, x = (rhoNode1 FF)^[n] x0.1 → n < p →
        azimCycle_p3 V 0 e x = rhoNode1 FF x)
    (hpset : {x | ∃ m < p, (rhoNode1 FF)^[m] x0.1 = x} = V)
    (hperp : ∀ z ∈ V, ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0) :
    ∀ v' ∈ V,
      azimCycle_p3 V 0 e v' = rhoNode1 FF v' ∧
        azim 0 e v' (rhoNode1 FF v') = dihV 0 e v' (rhoNode1 FF v') ∧
        azim 0 e v' (rhoNode1 FF v') = arcV 0 v' (rhoNode1 FF v') ∧
        azim 0 e v' (rhoNode1 FF v') < Real.pi := by
  intro v' hv'
  obtain ⟨n, hn, hv'n⟩ : ∃ n : ℕ, n < p ∧ v' = (rhoNode1 FF)^[n] x0.1 := by
    have hz : v' ∈ ({(rhoNode1 FF)^[m] x0.1 | m < p} : Set V3) := by rwa [hpset]
    obtain ⟨m, hm, rfl⟩ := hz
    exact ⟨m, hm, rfl⟩
  have hkey := hpos n hn
  have hrhoV : rhoNode1 FF v' ∈ V := by
    rw [hv'n, ← Function.iterate_succ_apply' (rhoNode1 FF) n x0.1]
    exact kchIterInV_p35 hfanL hEE2 hv0 (n + 1)
  have hncE : ¬ Collinear3 0 e v' := kchNotCollinear3_of_cyclicSet_p35 hcy hv'
  have hncR : ¬ Collinear3 0 e (rhoNode1 FF v') :=
    kchNotCollinear3_of_cyclicSet_p35 hcy hrhoV
  have hltπ : azim 0 e v' (rhoNode1 FF v') < Real.pi := by
    by_contra hcon
    push_neg at hcon
    have hle := kchSinAzimCrossSign_p35 e v' (rhoNode1 FF v') (Ne.symm hcy.1)
      hncE hcon
    have hposE : 0 < (crossProduct ((e : V3) : Fin 3 → ℝ)
        ((v' : V3) : Fin 3 → ℝ)) ⬝ᵥ ((rhoNode1 FF v' : V3) : Fin 3 → ℝ) := by
      rw [kchCrossTriple_p35, hv'n,
        ← Function.iterate_succ_apply' (rhoNode1 FF) n x0.1]
      exact hkey.1
    linarith
  have hperp1 : ((v' : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 :=
    hperp v' hv'
  have hperp2 : ((rhoNode1 FF v' : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)
      = 0 := hperp _ hrhoV
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv'n]
    exact hkey.2 _ n rfl hn
  · exact azim_dihv_same hncE hncR hltπ
  · rw [azim_dihv_same hncE hncR hltπ]
    exact kchDihvEqArcV_p35 hperp1 hperp2 (kchCyclicDotSelfPos_p35 hcy)
  · exact hltπ

set_option Elab.async false in
/- **KCHMAMG 总装**（kchmam6 波；HOL `KCHMAMG` local_lemmas.hl:3197 的
可行路装配形）：`LocalFan + 两邻居 + 半圈输入面 ⟹ KCHMAMG 结论体`——
结论即 `KCHMAMG_p35` 去掉 `ConvexLocalFan → Circular →` 前件后的本体。
半圈输入面两件（OZQVSFF 链的显式承入，见块头注 5）：
`hplane`（V 落在过 0 平面；HOL 由 `LOFA_V_SUBSET_AFF_HULL` 自 convex_local_fan
+circular 提取）与 `hint`（内角平角面；HOL 由 `la5_interior_angle_pi`
+OZQVSFF 链提取）。 -/

theorem KCHMAMG_thm_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hplane : ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧ V ⊆ P)
    (hint : ∀ v ∈ V, interiorAngle1 0 FF v = Real.pi) :
    (∀ v ∈ V, interiorAngle1 0 FF v = Real.pi) ∧
    ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
          A = affineSpan ℝ ({u, v, w} : Set V3)) ∧
      (0 : V3) ∈ A ∧ V ⊆ A ∧
      ∃ e : V3,
        (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
        cyclicSet_p3 V 0 e ∧
        ∀ v ∈ V,
          azimCycle_p3 V 0 e v = rhoNode1 FF v ∧
            azim 0 e v (rhoNode1 FF v) = dihV 0 e v (rhoNode1 FF v) ∧
            azim 0 e v (rhoNode1 FF v) = arcV 0 v (rhoNode1 FF v) ∧
            azim 0 e v (rhoNode1 FF v) < Real.pi := by
  have hkeep := hfanL
  refine ⟨hint, ?_⟩
  obtain ⟨P, hP0, h0P, hsubV⟩ := hplane
  obtain ⟨uA, vA, wA, hncA, hPdef⟩ := hP0
  have hP : kchPlane_p35 P := ⟨uA, vA, wA, hncA, hPdef⟩
  obtain ⟨hF, x0, -, hFFdef, -⟩ := hfanL
  have hx0FF : x0 ∈ FF := by
    rw [hFFdef]
    exact ⟨0, by rw [pow_zero]; exact Equiv.Perm.one_apply _⟩
  have hv0 : x0.1 ∈ V := (kchDartInV_p35 hkeep hx0FF).1
  -- 轨道周期 p
  obtain ⟨p, -, hpper, hpdis, hpset, hpcard⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (kchOrbitMapV_p35 hkeep hEE2) hv0
  have hIic : (Set.Iic p : Set ℕ) = Set.Iio (p + 1) := by
    ext m
    simp only [Set.mem_Iic, Set.mem_Iio]
    omega
  have hU : ((fun n : ℕ => (rhoNode1 FF)^[n] x0.1) '' Set.Iic p) = V := by
    rw [hIic]
    ext z
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Set.mem_Iio.mp hk) with h | h
      · rw [← hpset]
        exact ⟨k, h, rfl⟩
      · show (rhoNode1 FF)^[k] x0.1 ∈ V
        rw [h, hpper]
        exact hv0
    · intro hz
      have hz2 : z ∈ ({(rhoNode1 FF)^[m] x0.1 | m < p} : Set V3) := by rwa [hpset]
      obtain ⟨m, hm, rfl⟩ := hz2
      exact ⟨m, Set.mem_Iio.mpr (by omega), rfl⟩
  -- 平面重合：P = affineSpan {x0.1, ρ x0.1, 0}
  -- （hnc0 不可直接 `kchDartNonColl_p35 hkeep hdart0`：该件结论形是
  -- `{0, d.1, d.2}`，把 `x0.2 =?= ρ x0.1` 送给 unifier 做 defeq 会无界展开
  -- （whnf 确定性超时，见 DELIVERY）；先 have 再用 kchRhoDet_p35 逐字改写。）
  have hnc0 : ¬ Collinear ℝ ({(0:V3), x0.1, rhoNode1 FF x0.1} : Set V3) := by
    have h := kchDartNonColl_p35 hkeep hx0FF
    rwa [← kchRhoDet_p35 hkeep hEE2 hx0FF] at h
  have hset3 : (({x0.1, rhoNode1 FF x0.1, (0:V3)} : Set V3))
      = ({(0:V3), x0.1, rhoNode1 FF x0.1} : Set V3) := by
    ext z; simp; tauto
  have hcol3 : ¬ Collinear ℝ ({x0.1, rhoNode1 FF x0.1, (0:V3)} : Set V3) := by
    rwa [hset3]
  have hsub3 : ({x0.1, rhoNode1 FF x0.1, (0:V3)} : Set V3) ⊆ P := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hsubV hv0
    · exact hsubV (kchIterInV_p35 hkeep hEE2 hv0 1)
    · exact h0P
  have hsetI : (insert 0 ({x0.1, rhoNode1 FF x0.1} : Set V3))
      = ({x0.1, rhoNode1 FF x0.1, (0:V3)} : Set V3) := by
    ext z; simp; tauto
  have hPsp : affineSpan ℝ (insert 0 ({x0.1, rhoNode1 FF x0.1} : Set V3)) = P := by
    rw [hsetI, kchPlaneDet_p35 hP hsub3 hcol3]
  -- 轴 e 的选取
  obtain ⟨e, hedef⟩ : ∃ e : V3,
      (WithLp.toLp 2 (crossProduct ((x0.1 : V3) : Fin 3 → ℝ)
        ((rhoNode1 FF x0.1 : V3) : Fin 3 → ℝ)) : V3) = e := ⟨_, rfl⟩
  -- KOMWBWC 整圈收口（l = p，U = V）
  obtain ⟨hcy, hpos, -⟩ := kchKOMWBWC_face_p35 hkeep hEE2 hkeep hEE2 x0.1 hv0 p V
    hU P hP h0P hsubV e hedef
  refine ⟨P, ⟨uA, vA, wA, hncA, hPdef⟩, h0P, hsubV, e, ?_, hcy, ?_⟩
  · intro x hx
    rw [← hedef]
    exact kchCrossDotZero_of_mem_p35 (a := x0.1) (b := rhoNode1 FF x0.1)
      (by
        rw [← hPsp] at hx
        exact hx)
  · have hperp : ∀ z ∈ V, ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 :=
      fun z hz => by
      rw [← hedef, dotProduct_comm]
      exact kchCrossDotZero_of_mem_p35 (a := x0.1) (b := rhoNode1 FF x0.1)
        (by
          have hzp : z ∈ P := hsubV hz
          rw [← hPsp] at hzp
          exact hzp)
    exact kchAzimQuad_p35 (P := P) hkeep hEE2 hv0 hcy hpos hpset hperp
/-! ## EJRCFJD chain W3a — the slicing-fan orbit kit (scout §4 W3a)

The wave delivers the face-orbit chapter of the diagonal slicing in the
**half-fan two-regular rendering** (the w2c handoff form: on a two-regular
edge set every `ff` step is the partner swap, so the orbit kit, the
face-cardinality bound, and the two diagonal-crossing determinations land
without the three-element `azim_cycle` geometry):

- `DETERMINE_FV_p35` — the face of the HYP carrier at a dart `d` is exactly
  the set of `ff`-iterates of `d` (the orbit characterization; HOL
  `DETERMINE_FV`, local_lemmas1.hl:2672, determines the same set through the
  `ITER (rho_node1 FF)` parametrization — the bridge to that form needs the
  three-element cycle kit and is carried by the downstream slicing wave).
- `LOFA_HYP_UNION_CARD_GT2_p35` — `2 < CARD fv` (HOL local_lemmas1.hl:1868):
  the face at any dart of the two-regular carrier holds the three pairwise
  distinct consecutive darts `d`, `ff d`, `ff (ff d)`.
- `FACE_MAP_SLICING_HYP_TRANS_POINT_p35` / `FACE_MAP_AT_TURNING_DART_p35`
  (HOL local_lemmas1.hl:2443 / :2233) — the two diagonal-crossing face steps;
  the sector placement of the diagonal endpoint (including its
  non-collinearity with `0` and the node) is taken as the geometric
  hypothesis (HOL derives it from the `aff_gt ⊆ wedge_in_fan_gt` slicing
  premise — that derivation is the half-circle wave's share), the crossing
  itself is `sigmaTableDiag_p35` + the `ff_of_hyp` unfolding — no geometry.
- `PROVE_SLICING_FAN_p35` — the augmented edge set is still a FAN
  (HOL local_lemmas1.hl:1378), with the genuinely geometric new-edge cone
  cases of `fan7` isolated as the hypothesis `hfan7new` (exactly the
  `aff_gt ⊆ wedge` content the HOL proof extracts from the slicing premise);
  `FAN7_AUGMENT_p35` reduces `fan7` of the augmentation to those cases and
  shows the old-edge content is `Kepler.Text.Fan.fan7 0 V E` verbatim.

IMPORTANT (faithfulness ledger): the HOL `E' = E UNION {{v,w}}` has three
neighbours at the two diagonal endpoints, so the two-regular orbit kit does
NOT directly instantiate on the full augmented carrier there; the honest
full-fan form needs the three-element `azim_cycle`/`ivs_azim_cycle`
determination on `{pred, succ, diag}` at the two diagonal nodes — the
sector-placement hypotheses of the two `FACE_MAP_*` items below are exactly
the shape of that input. -/

/-- The in-orbit step (HOL `Wrgcvdr_cizmrrh.IN_ORBIT_MAP_IMP_F_Y` over the
carrier): `ff` of a face element is a face element. -/
theorem fvStep_p35 {V : Set V3} {E : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E HS) {d y : V3 × V3}
    (hy : y ∈ HS.face d) : ffOfHyp_p3 0 V E y ∈ HS.face d := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨k + 1, ?_⟩
  have hstep : (HS.faceMap ^ (k + 1)) d = ⇑HS.faceMap ((HS.faceMap ^ k) d) := by
    rw [pow_succ' HS.faceMap k, Equiv.Perm.mul_apply]
  rw [hstep, hHS.2.2.2, hk]

/-- The face of a dart lies inside the dart set. -/
theorem fvSubsetDarts_p35 {V : Set V3} {E : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E V) : HS.face d ⊆ dartsOfHyp_p3 E V := by
  have hdm : d ∈ (↑HS.darts : Set (V3 × V3)) := hHS.1 ▸ hd
  intro y hy
  have hy' := orbitMap_subset_of_permutesOn HS.faceMap_permutes hdm hy
  rwa [hHS.1] at hy'

/-- The face of a dart is finite. -/
theorem fvFinite_p35 {V : Set V3} {E : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (d : V3 × V3) : (HS.face d).Finite :=
  orbitMap_finite HS.faceMap_permutes d

/-- **EJRCFJD chain W3a** — `2 < CARD fv` (HOL `LOFA_HYP_UNION_CARD_GT2`,
local_lemmas1.hl:1868, two-regular rendering): the face of the two-regular
carrier at a dart holds the three consecutive darts
`(v,w)`, `(w,c1)`, `(c1,c2)` (`c1` the partner of `v` at `w`, `c2` the
partner of `w` at `c1`), pairwise distinct by the no-fixed-node and
no-degenerate-edge facts, so the cardinality is at least three.
The HOL original states it for the augmented carrier at `(v, rho_node1 FF v)`
under the slicing premises; the first three face steps there only consume
two-regularity at the nodes away from the diagonal, which is what this
rendering takes as the premise set. -/
theorem LOFA_HYP_UNION_CARD_GT2_p35 {V : Set V3} {E : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E HS)
    (hVE : ⋃₀ E ⊆ V) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hgraph : Kepler.Text.Fan.Graph E) {v w : V3} (hvw : v ≠ w)
    (hd : (v, w) ∈ dartsOfHyp_p3 E V) :
    2 < (HS.face (v, w)).ncard := by
  have hsw : (w, v) ∈ dartsOfHyp_p3 E V := V_IN_DARTS_IMP_SWICH_SO_DO hd
  obtain ⟨c1, hEEw, hc1v, hd1, -⟩ := dartOther_p35 hVE hEE2 hsw
  have hc1w : c1 ≠ w := by
    intro hcw
    have hwm : w ∈ EE_p3 w E := by
      rw [hEEw, hcw]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
    exact graph_ne_diag_p35 hgraph hwm rfl
  have hff1 : ffOfHyp_p3 0 V E (v, w) = (w, c1) := ffDart_p35 hd hEEw hc1v
  have hsw1 : (c1, w) ∈ dartsOfHyp_p3 E V := V_IN_DARTS_IMP_SWICH_SO_DO hd1
  obtain ⟨c2, hEEc, hc2c1, hd2, -⟩ := dartOther_p35 hVE hEE2 hsw1
  have hff2 : ffOfHyp_p3 0 V E (w, c1) = (c1, c2) := ffDart_p35 hd1 hEEc hc2c1
  have hmem0 : (v, w) ∈ HS.face (v, w) := ⟨0, rfl⟩
  have hmem1 := fvStep_p35 HS hHS hmem0
  rw [hff1] at hmem1
  have hmem2 := fvStep_p35 HS hHS hmem1
  rw [hff2] at hmem2
  have hsub : ({(v, w), (w, c1), (c1, c2)} : Set (V3 × V3)) ⊆ HS.face (v, w) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hh | hh | hh
    · exact hh ▸ hmem0
    · exact hh ▸ hmem1
    · exact hh ▸ hmem2
  have h3 : ({(v, w), (w, c1), (c1, c2)} : Set (V3 × V3)).ncard = 3 := by
    have hd2n : (c1, c2) ∉ ({(v, w), (w, c1)} : Set (V3 × V3)) := by
      intro hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with hh | hh
      · rw [Prod.mk.injEq] at hh
        exact hc1v hh.1
      · rw [Prod.mk.injEq] at hh
        exact hc1w hh.1
    have hd1n : (w, c1) ∉ ({(v, w)} : Set (V3 × V3)) := by
      intro hc
      simp only [Set.mem_singleton_iff] at hc
      rw [Prod.mk.injEq] at hc
      exact hvw hc.1.symm
    have hA : (v, w) ∉ ({(w, c1), (c1, c2)} : Set (V3 × V3)) := by
      intro hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with hh | hh
      · rw [Prod.mk.injEq] at hh
        exact hvw hh.1
      · rw [Prod.mk.injEq] at hh
        exact hc1v hh.1.symm
    have hB : (w, c1) ∉ ({(c1, c2)} : Set (V3 × V3)) := by
      intro hc
      simp only [Set.mem_singleton_iff] at hc
      rw [Prod.mk.injEq] at hc
      exact hc1w hc.1.symm
    rw [Set.ncard_insert_of_notMem (a := (v, w))
        (s := ({(w, c1), (c1, c2)} : Set (V3 × V3))) hA,
      Set.ncard_insert_of_notMem (a := (w, c1))
        (s := ({(c1, c2)} : Set (V3 × V3))) hB,
      Set.ncard_singleton]
  have hfin := fvFinite_p35 (V := V) (E := E) HS (v, w)
  have hle : (3 : ℕ) ≤ (HS.face (v, w)).ncard := by
    rw [← h3]
    exact Set.ncard_le_ncard hsub hfin
  exact lt_of_lt_of_le (by norm_num : (2 : ℕ) < 3) hle

/-! ### The two diagonal-crossing face steps (HOL ff face kit)

HOL `FACE_MAP_SLICING_HYP_TRANS_POINT` (local_lemmas1.hl:2443) and
`FACE_MAP_AT_TURNING_DART` (local_lemmas1.hl:2233).  The sector placement of
the diagonal endpoint (strictly inside the `rho → ivs` open sector, itself
non-collinear with `0` and the node) is the geometric input — in HOL it is
extracted from the `aff_gt ⊆ wedge_in_fan_gt` slicing premise by the
half-circle analysis; the crossing determination itself is
`sigmaTableDiag_p35` + the `ff_of_hyp` unfolding. -/

/-- `fan7` of an edge-set augmentation reduces to `fan7` of the old set plus
the new-edge cone cases: every old-vs-old pair is the old distributivity
verbatim, and the hypothesis covers exactly the pairs with a new member.
This isolates the genuinely geometric content of HOL
`PROVE_SLICING_FAN` (the `aff_gt ⊆ wedge` half-circle analysis) as one
explicit premise. -/
theorem FAN7_AUGMENT_p35 {V : Set V3} {E E' : Set (Set V3)}
    (h7 : Kepler.Text.Fan.fan7 0 V E)
    (hnew : ∀ e1 ∈ E' ∪ {s : Set V3 | ∃ v ∈ V, s = ({v} : Set V3)},
      ∀ e2 ∈ E' ∪ {s : Set V3 | ∃ v ∈ V, s = ({v} : Set V3)},
        e1 ∉ E ∨ e2 ∉ E →
        affGe ({0} : Set V3) e1 ∩ affGe ({0} : Set V3) e2
          = affGe ({0} : Set V3) (e1 ∩ e2)) :
    Kepler.Text.Fan.fan7 0 V E' := by
  intro e1 he1 e2 he2
  have h1mem : e1 ∈ E' ∪ {s : Set V3 | ∃ v ∈ V, s = ({v} : Set V3)} := he1
  have h2mem : e2 ∈ E' ∪ {s : Set V3 | ∃ v ∈ V, s = ({v} : Set V3)} := he2
  by_cases h1 : e1 ∈ E
  · rcases he2 with h2E | h2S
    · by_cases h2 : e2 ∈ E
      · exact h7 e1 (Set.mem_union_left _ h1) e2 (Set.mem_union_left _ h2)
      · exact hnew e1 h1mem e2 h2mem (Or.inr h2)
    · exact h7 e1 (Set.mem_union_left _ h1) e2 (Set.mem_union_right _ h2S)
  · rcases he1 with h1E | h1S
    · exact hnew e1 h1mem e2 h2mem (Or.inl h1)
    · rcases he2 with h2E | h2S
      · by_cases h2 : e2 ∈ E
        · exact h7 e1 (Set.mem_union_right _ h1S) e2 (Set.mem_union_left _ h2)
        · exact hnew e1 h1mem e2 h2mem (Or.inr h2)
      · exact h7 e1 (Set.mem_union_right _ h1S) e2 (Set.mem_union_right _ h2S)

/-- **EJRCFJD chain W3a** — the augmented edge set is still a FAN
(HOL `PROVE_SLICING_FAN`, local_lemmas1.hl:1378, skeleton form): the five
set-level fan components transfer from `FAN 0 V E` verbatim (`fan6` needs
the non-collinearity of the diagonal on the new edge), and `fan7` reduces
through `FAN7_AUGMENT_p35` to the new-edge cone cases `hfan7new` — precisely
the content the HOL proof extracts from the slicing premise
`aff_gt {vec 0} {v,w} ⊆ wedge_in_fan_gt x E` (the half-circle geometry,
downstream wave). -/
theorem PROVE_SLICING_FAN_p35 {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : Kepler.Text.Fan.FAN 0 V E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hcol : ¬ Collinear ℝ (insert (0 : V3) {v, w}))
    (hfan7new : ∀ e2 ∈ (E ∪ {{v, w}}) ∪ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)},
      affGe ({0} : Set V3) ({v, w} : Set V3) ∩ affGe ({0} : Set V3) e2
        = affGe ({0} : Set V3) (({v, w} : Set V3) ∩ e2)) :
    Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}) := by
  obtain ⟨hVE, hG, hf1, hf2, hf6, h7⟩ := hfan
  refine ⟨?_, ?_, hf1, hf2, ?_, ?_⟩
  · intro z hz
    obtain ⟨e, he, hze⟩ := hz
    rcases he with hEe | hDe
    · exact hVE (Set.mem_sUnion_of_mem hze hEe)
    · rw [show e = ({v, w} : Set V3) from hDe,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hze
      rcases hze with hh | hh
      · exact hh ▸ hv
      · exact hh ▸ hw
  · intro e he
    rcases he with hEe | hDe
    · exact hG e hEe
    · rw [show e = ({v, w} : Set V3) from hDe]
      have h2 : ({v, w} : Set V3).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (a := v) (s := ({w} : Set V3))
          hwv (Set.finite_singleton w), Set.ncard_singleton]
      refine ⟨Set.Finite.insert v (Set.finite_singleton w), ?_⟩
      rw [← Set.ncard_eq_toFinset_card ({v, w} : Set V3)
        (Set.Finite.insert v (Set.finite_singleton w))]
      exact h2
  · intro e he
    rcases he with hEe | hDe
    · exact hf6 e hEe
    · have he1 : e = ({v, w} : Set V3) := hDe
      rw [he1]
      exact hcol
  · refine FAN7_AUGMENT_p35 h7 ?_
    intro e1 he1 e2 he2 hd
    by_cases h1 : e1 = ({v, w} : Set V3)
    · rw [h1]
      exact hfan7new e2 he2
    · by_cases h2 : e2 = ({v, w} : Set V3)
      · rw [h2]
        have H := hfan7new e1 he1
        rw [Set.inter_comm (affGe ({0} : Set V3) ({v, w} : Set V3))
          (affGe ({0} : Set V3) e1), Set.inter_comm ({v, w} : Set V3) e1] at H
        exact H
      · have h1' : e1 ∈ E ∪ {s : Set V3 | ∃ v ∈ V, s = ({v} : Set V3)} := by
          rcases he1 with hE1 | hS1
          · rcases hE1 with hh | hh
            · exact Set.mem_union_left _ hh
            · exact absurd hh h1
          · exact Set.mem_union_right _ hS1
        have h2' : e2 ∈ E ∪ {s : Set V3 | ∃ v ∈ V, s = ({v} : Set V3)} := by
          rcases he2 with hE2 | hS2
          · rcases hE2 with hh | hh
            · exact Set.mem_union_left _ hh
            · exact absurd hh h2
          · exact Set.mem_union_right _ hS2
        exact h7 e1 h1' e2 h2'

end Kepler.Text
