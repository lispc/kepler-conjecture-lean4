/-
Kepler.Text.Local.LA35.EjrcfjdLunar — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.EjrcfjdNoncol

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## EJRCFJD chain F2 — 抽象面结构（HOL `DETERMINE_FV` 移植）+ hvisit 窗口参数化
（lane `ejrcfjd-dw-F2-face-w1`，2026-10-28）

HOL `DETERMINE_FV`（local_lemmas1.hl:2672）的抽象形：对角增广载体
`E ∪ {{v, w}}` 上，基 dart `(v, rhoNode1 FF v)` 的面 = ρ-轨道首次命中 `w`
之前的窗口 dart 加上折返 dart `(w, v)`。供给链（HOL 行号）：

1. `LOOP_SET_DETER_FIRTS_ELMS`（local_lemmas.hl:3161）——首次命中下标 `N` 的
   良基选取（此处 `Nat.find` 直出，`f2FirstHit_p35`）；
2. `FACE_MAP_SLICING_HYP_TRANS_POINT`（local_lemmas1.hl:2443）——M1 内
   `FACE_MAP_SLICING_HYP_TRANS_POINT_p35`（对角 dart `(w, v) ↦ (v, ρ v)` 沿 ρ 出穿）；
3. `FACE_MAP_AT_TURNING_DART`（local_lemmas1.hl:2233）——M1 内
   `FACE_MAP_AT_TURNING_DART_p35`（折返 dart `(ivsρ w, w) ↦ (w, v)`）；
4. 面的轨道刻画 `DETERMINE_FV_p35`（M1 W3a 两正则渲染，面 = ff-迭代集）。

几何输入（sector placement / 三邻居表 / 非共线）全部由 A 车道件
`diagPlace_p35` + `eeAugThree_p35` + `hs3DiagNe_p35` + `lfVertKit_p35` +
`kchDartNonColl_p35`/`dartNonColl2_p35` 从 `hEE2` 全闭，故本块唯一显式
前提加项是 `hEE2`；不需要 `hnc`。ρ-轨道覆盖用 LA35Pre 的
`kchOrbitMapV_p35`（hEE2 闸住）+ `kchOrbitCycle_p35`。 -/

/-- ρ 在 V 上单（周期点论证：`ρ^[p] v = v`、`0 < p`，窗口下标取模归约 +
窗口两两相异性）。 -/
private theorem f2RhoInjOnV_p35 {V : Set V3} {FF : Set (V3 × V3)}
    {v : V3} (hv : v ∈ V)
    (horb : ∀ z ∈ V, orbitF_p3 (rhoNode1 FF) z = V)
    {p : ℕ} (hp0 : 0 < p) (hp : (rhoNode1 FF)^[p] v = v)
    (hwinj : ∀ i j : ℕ, i < j → j < p → (rhoNode1 FF)^[i] v ≠ (rhoNode1 FF)^[j] v)
    {x y : V3} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : rhoNode1 FF x = rhoNode1 FF y) : x = y := by
  have hxO : x ∈ orbitF_p3 (rhoNode1 FF) v := by rw [horb v hv]; exact hx
  have hyO : y ∈ orbitF_p3 (rhoNode1 FF) v := by rw [horb v hv]; exact hy
  obtain ⟨i, hi⟩ := hxO
  obtain ⟨j, hj⟩ := hyO
  -- 轨道点归约到 < p 的窗口代表
  obtain ⟨i', hi'x, hi'p⟩ : ∃ t, x = (rhoNode1 FF)^[t] v ∧ t < p :=
    ⟨i % p, hi.symm.trans (kchPeriodMod_p35 (rhoNode1 FF) hp i), Nat.mod_lt _ hp0⟩
  obtain ⟨j', hj'y, hj'p⟩ : ∃ t, y = (rhoNode1 FF)^[t] v ∧ t < p :=
    ⟨j % p, hj.symm.trans (kchPeriodMod_p35 (rhoNode1 FF) hp j), Nat.mod_lt _ hp0⟩
  have hxi' : rhoNode1 FF x = (rhoNode1 FF)^[i' + 1] v := by
    rw [hi'x]
    exact (Function.iterate_succ_apply' (rhoNode1 FF) i' v).symm
  have hyj' : rhoNode1 FF y = (rhoNode1 FF)^[j' + 1] v := by
    rw [hj'y]
    exact (Function.iterate_succ_apply' (rhoNode1 FF) j' v).symm
  have hEq : (rhoNode1 FF)^[i' + 1] v = (rhoNode1 FF)^[j' + 1] v := by
    rw [← hxi', ← hyj', hxy]
  rcases Nat.lt_trichotomy i' j' with hlt | heq | hgt
  · rcases Nat.lt_or_ge (j' + 1) p with hj1 | hj1
    · exact absurd hEq (hwinj (i' + 1) (j' + 1) (by omega) hj1)
    · have hj'p1 : j' + 1 = p := le_antisymm (by omega) hj1
      have hEq' : (rhoNode1 FF)^[0] v = (rhoNode1 FF)^[i' + 1] v := by
        rw [Function.iterate_zero_apply, hEq, hj'p1, hp]
      exact absurd hEq' (hwinj 0 (i' + 1) (by omega) (by omega))
  · have hx2 : x = (rhoNode1 FF)^[j'] v := by rw [heq] at hi'x; exact hi'x
    exact hx2.trans hj'y.symm
  · rcases Nat.lt_or_ge (i' + 1) p with hi1 | hi1
    · exact absurd hEq.symm (hwinj (j' + 1) (i' + 1) (by omega) hi1)
    · have hi'p1 : i' + 1 = p := le_antisymm (by omega) hi1
      have hEq' : (rhoNode1 FF)^[0] v = (rhoNode1 FF)^[j' + 1] v := by
        rw [Function.iterate_zero_apply, hEq.symm, hi'p1, hp]
      exact absurd hEq' (hwinj 0 (j' + 1) (by omega) (by omega))

/-- 首中下标（HOL `LOOP_SET_DETER_FIRTS_ELMS` local_lemmas.hl:3161 的 Nat.find 形）：
`w` 落在 `v` 的 ρ-轨道上，取首次命中的正下标。 -/
private theorem f2FirstHit_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) :
    ∃ N : ℕ, 0 < N ∧ (rhoNode1 FF)^[N] v = w ∧
      ∀ m : ℕ, m < N → (rhoNode1 FF)^[m] v ≠ w := by
  have horb := kchOrbitMapV_p35 hfanL hEE2
  have hwO : w ∈ orbitF_p3 (rhoNode1 FF) v := by rw [horb v hv]; exact hw
  obtain ⟨j, hj⟩ := hwO
  have j0 : j ≠ 0 := by
    intro hc
    rw [hc, Function.iterate_zero_apply] at hj
    exact hwv hj
  have hex : ∃ n, 0 < n ∧ (rhoNode1 FF)^[n] v = w :=
    ⟨j, Nat.pos_of_ne_zero j0, hj⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro m hm hcon
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · rw [hm0, Function.iterate_zero_apply] at hcon
    exact hwv hcon
  · exact Nat.find_min hex hm ⟨hm0, hcon⟩

/-- **F2 迁移件** —— 首中下标 + 双节点几何清单 + 三个面迁移
（内点步 = HOL local_lemmas1.hl:2443 的二邻居消耗、折返步 = :2233、
对角穿出步 = :2443；sector placement 由 A 车道 `diagPlace_p35` 从
`hEE2` 全闭）。`HS`/`hHS` 不进入本件（面刻画只在核心件用）。 -/
private theorem f2TransKit_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfanL : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E) :
    ∃ N : ℕ, 1 < N ∧ (rhoNode1 FF)^[N] v = w ∧
      (∀ m : ℕ, m < N → (rhoNode1 FF)^[m] v ≠ w) ∧
      (∀ n : ℕ, ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)
        ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V) ∧
      (w, v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V ∧
      (∀ n : ℕ, n + 1 < N →
        ffOfHyp_p3 0 V (E ∪ {{v, w}}) ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)
          = ((rhoNode1 FF)^[n + 1] v, (rhoNode1 FF)^[n + 1 + 1] v)) ∧
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) ((rhoNode1 FF)^[N - 1] v, w) = (w, v) ∧
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) (w, v) = (v, rhoNode1 FF v) := by
  classical
  -- == 0. 首中下标与 N ≥ 2 ==
  obtain ⟨N, hN0, hNhit, hNmin⟩ := f2FirstHit_p35 hfanL hEE2 hv hw hwv
  have kitv := lfVertKit_p35 hfanL hEE2 hv
  have kitw := lfVertKit_p35 hfanL hEE2 hw
  have hNne1 : N ≠ 1 := by
    intro hc
    rw [hc, Function.iterate_one] at hNhit
    refine hdiag ?_
    rw [← hNhit]
    exact kchDartInE_p35 hfanL kitv.1
  have hN2 : 1 < N := by omega
  refine ⟨N, hN2, hNhit, hNmin, ?_⟩
  -- == 1. ρ-周期世界 ==
  have horb : ∀ z ∈ V, orbitF_p3 (rhoNode1 FF) z = V := kchOrbitMapV_p35 hfanL hEE2
  obtain ⟨p, hp0, hpv, hwinj, hset, -⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (V := V) horb hv
  have hitV : ∀ m : ℕ, (rhoNode1 FF)^[m] v ∈ V := kchIterInV_p35 hfanL hEE2 hv
  have hinjV := @f2RhoInjOnV_p35 (V := V) (FF := FF) v hv horb p hp0 hpv hwinj
  -- ρ^[p-1] v = ivsρ v，从而 N ≠ p-1（hdiag），得 N < p
  have hpredv : (rhoNode1 FF)^[p - 1] v = ivsRhoNode1 FF v := by
    refine hinjV (hitV (p - 1)) kitv.2.2.2.1 ?_
    have a1 : rhoNode1 FF ((rhoNode1 FF)^[p - 1] v) = v := by
      rw [← Function.iterate_succ_apply' (rhoNode1 FF) (p - 1) v,
        show Nat.succ (p - 1) = p from by omega, hpv]
    rw [a1, kitv.2.2.1]
  have hsDv : w ≠ rhoNode1 FF v ∧ w ≠ ivsRhoNode1 FF v := hs3DiagNe_p35 hfanL hEE2 hv hdiag
  have hNnp : N ≠ p - 1 := by
    intro hc
    rw [hc, hpredv] at hNhit
    exact hsDv.2 hNhit.symm
  have hwV : w ∈ ({(rhoNode1 FF)^[n] v | n < p} : Set V3) := by rw [hset]; exact hw
  obtain ⟨j, hjp, hjw⟩ := hwV
  have hNltp : N < p := by
    rcases Nat.lt_or_ge j N with h | h
    · exact absurd hjw (hNmin j (by omega))
    · omega
  -- == 2. 窗口 dart 的载体成员 ==
  have hFFit : ∀ m : ℕ, ((rhoNode1 FF)^[m] v, (rhoNode1 FF)^[m + 1] v) ∈ FF := by
    intro m
    have h := (lfVertKit_p35 hfanL hEE2 (hitV m)).1
    rw [← Function.iterate_succ_apply' (rhoNode1 FF) m v] at h
    exact h
  have hwdart : ∀ m : ℕ, ((rhoNode1 FF)^[m] v, (rhoNode1 FF)^[m + 1] v)
      ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
    intro m
    refine Set.mem_union_left _ ?_
    show ({(rhoNode1 FF)^[m] v, (rhoNode1 FF)^[m + 1] v} : Set V3) ∈ E ∪ {{v, w}}
    exact Set.mem_union_left _ (kchDartInE_p35 hfanL (hFFit m))
  have hdwv : (w, v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
    refine Set.mem_union_left _ ?_
    show ({w, v} : Set V3) ∈ E ∪ {{v, w}}
    exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr (Set.pair_comm w v))
  -- == 3. 双节点几何清单（sector placement / 三邻居 / 非共线）==
  have hdiagW : ({w, v} : Set V3) ∉ E := fun hc => hdiag (by rw [Set.pair_comm] at hc; exact hc)
  have hsubW : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx z hz
    rw [Set.pair_comm] at hz
    exact hsub x hx hz
  obtain ⟨hncaw, hposw, hltw⟩ := diagPlace_p35 hfanL hEE2 hv hw hwv hsub hdiag
  obtain ⟨hncav, hposv, hltv⟩ :=
    diagPlace_p35 hfanL hEE2 hw hv (Ne.symm hwv) hsubW hdiagW
  have hsDw : v ≠ rhoNode1 FF w ∧ v ≠ ivsRhoNode1 FF w :=
    hs3DiagNe_p35 (v := w) (w := v) hfanL hEE2 hw hdiagW
  have hEEv : EE_p3 v (E ∪ {{w, v}}) = {ivsRhoNode1 FF v, rhoNode1 FF v, w} :=
    eeAugThree_p35 (v := w) (w := v) hfanL hEE2 hv (Ne.symm hwv) hsDv.1 hsDv.2
  have hEEw : EE_p3 w (E ∪ {{v, w}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v} :=
    eeAugThree_p35 hfanL hEE2 hw hwv hsDw.1 hsDw.2
  have hE'swap : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := w4rAugPairComm_p35
  -- == 4. 三个迁移件 ==
  -- T1（内点步，HOL :2443 的二邻居消耗）：窗口 dart 沿 ρ 前进
  have T1 : ∀ n : ℕ, n + 1 < N →
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)
        = ((rhoNode1 FF)^[n + 1] v, (rhoNode1 FF)^[n + 1 + 1] v) := by
    intro n hn
    have hy := hitV (n + 1)
    have hyv : (rhoNode1 FF)^[n + 1] v ≠ v := by
      intro hcc
      exact hwinj 0 (n + 1) (by omega) (by omega)
        (by rw [hcc, Function.iterate_zero_apply])
    have hyw : (rhoNode1 FF)^[n + 1] v ≠ w := hNmin (n + 1) hn
    have hxE : (rhoNode1 FF)^[n] v = ivsRhoNode1 FF ((rhoNode1 FF)^[n + 1] v) := by
      refine hinjV (hitV n)
        ((lfVertKit_p35 hfanL hEE2 (hitV (n + 1))).2.2.2.1) ?_
      rw [(lfVertKit_p35 hfanL hEE2 (hitV (n + 1))).2.2.1]
      exact (Function.iterate_succ_apply' (rhoNode1 FF) n v).symm
    have hEEy : EE_p3 ((rhoNode1 FF)^[n + 1] v) (E ∪ {{v, w}})
        = ({ivsRhoNode1 FF ((rhoNode1 FF)^[n + 1] v),
            rhoNode1 FF ((rhoNode1 FF)^[n + 1] v)} : Set V3) := by
      rw [eeAugNe_p35 (u := (rhoNode1 FF)^[n + 1] v) hyv hyw,
        (lfVertKit_p35 hfanL hEE2 hy).2.2.2.2.1]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hEEf : EE_p3 ((rhoNode1 FF)^[n + 1] v) (E ∪ {{v, w}})
        = ({(rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1 + 1] v} : Set V3) := by
      rw [hEEy, ← hxE]
      have h2 : rhoNode1 FF ((rhoNode1 FF)^[n + 1] v) =
        (rhoNode1 FF)^[n + 1 + 1] v :=
        (Function.iterate_succ_apply' (rhoNode1 FF) (n + 1) v).symm
      rw [h2]
    have hcne : (rhoNode1 FF)^[n + 1 + 1] v ≠ (rhoNode1 FF)^[n] v := by
      intro hcc
      have e : (rhoNode1 FF)^[n + 1 + 1] v
          = (rhoNode1 FF)^[2] ((rhoNode1 FF)^[n] v) := by
        rw [show n + 1 + 1 = 2 + n from by omega, ← Function.iterate_add_apply]
      rw [e, Function.iterate_succ_apply', Function.iterate_one] at hcc
      exact kchNoTwoV_p35 hfanL hEE2 ((rhoNode1 FF)^[n] v) (hitV n) hcc
    rw [ffDart_p35 (V := V) (E := E ∪ {{v, w}}) (v := (rhoNode1 FF)^[n] v)
      (w := (rhoNode1 FF)^[n + 1] v) (c := (rhoNode1 FF)^[n + 1 + 1] v)
      (hwdart n) hEEf hcne]
  -- T2（折返步，HOL :2233）：(ρ^[N-1] v, w) ↦ (w, v)
  have hN1v : (rhoNode1 FF)^[N - 1] v = ivsRhoNode1 FF w := by
    refine hinjV (hitV (N - 1)) kitw.2.2.2.1 ?_
    have a1 : rhoNode1 FF ((rhoNode1 FF)^[N - 1] v) = w := by
      rw [← Function.iterate_succ_apply' (rhoNode1 FF) (N - 1) v,
        show Nat.succ (N - 1) = N from by omega, hNhit]
    rw [a1, kitw.2.2.1]
  have hdN1 : ((rhoNode1 FF)^[N - 1] v, w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
    refine Set.mem_union_left _ ?_
    show ({(rhoNode1 FF)^[N - 1] v, w} : Set V3) ∈ E ∪ {{v, w}}
    refine Set.mem_union_left _ ?_
    rw [hN1v]
    exact kchDartInE_p35 hfanL kitw.2.1
  have T2 : ffOfHyp_p3 0 V (E ∪ {{v, w}}) ((rhoNode1 FF)^[N - 1] v, w) = (w, v) := by
    rw [hN1v]
    rw [← hE'swap]
    have hd' : (ivsRhoNode1 FF w, w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
      rw [hE'swap, ← hN1v]
      exact hdN1
    have hEEw' : EE_p3 w (E ∪ {{w, v}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v} := by
      rw [hE'swap]; exact hEEw
    exact FACE_MAP_AT_TURNING_DART_p35 (V := V) (E := E) (FF := FF) (v := w) (w := v)
      (x := ivsRhoNode1 FF w) (Ne.symm hwv) hd' rfl hEEw'
      (fun hc => kchDartNonColl_p35 hfanL kitw.1 hc)
      (dartNonColl2_p35 hfanL kitw.2.1)
      (Ne.symm kitw.2.2.2.2.2) hsDw.1 hsDw.2
      hncaw hposw hltw
  -- T3（对角穿出步，HOL :2443）：(w, v) ↦ (v, ρ v)
  have T3 : ffOfHyp_p3 0 V (E ∪ {{v, w}}) (w, v) = (v, rhoNode1 FF v) := by
    rw [← hE'swap]
    have hd' : (w, v) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
      rw [hE'swap]
      exact hdwv
    exact FACE_MAP_SLICING_HYP_TRANS_POINT_p35 (V := V) (E := E) (FF := FF) (v := w)
      (w := v) (Ne.symm hwv) hd' hEEv
      (fun hc => kchDartNonColl_p35 hfanL kitv.1 hc)
      (dartNonColl2_p35 hfanL kitv.2.1) (Ne.symm kitv.2.2.2.2.2) hsDv.1 hsDv.2
      hncav hposv hltv
  exact ⟨hwdart, hdwv, T1, T2, T3⟩

/-- **F2 核心件** —— HOL `DETERMINE_FV`（local_lemmas1.hl:2672）的抽象形：
对角增广载体上基 dart `(v, rhoNode1 FF v)` 的面 = ρ-轨道窗口 + 折返 dart。
`N` = ρ-轨道自 `v` 首次命中 `w` 的下标（存在量化，附首中性两件；
`1 < N` 因 `N = 1` 会给出 `{v, w} ∈ E` 与 `hdiag` 矛盾）。 -/
theorem f2FaceCore_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfanL : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS) :
    ∃ N : ℕ, 1 < N ∧ (rhoNode1 FF)^[N] v = w ∧
      (∀ m : ℕ, m < N → (rhoNode1 FF)^[m] v ≠ w) ∧
      HS.face (v, rhoNode1 FF v)
        = insert (w, v)
            {d | ∃ n : ℕ, n < N ∧ d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} := by
  classical
  obtain ⟨N, hN2, hNhit, hNmin, hwdart, hdwv, T1, T2, T3⟩ :=
    f2TransKit_p35 hfanL hEE2 hv hw hwv hsub hdiag
  refine ⟨N, hN2, hNhit, hNmin, ?_⟩
  -- == 5. 面的窗口刻画 ==
  have hmem0 : (v, rhoNode1 FF v)
      ∈ insert (w, v)
          {d | ∃ n : ℕ, n < N ∧ d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} :=
    Set.mem_insert_of_mem _ ⟨0, by omega, rfl⟩
  have hwalk : ∀ k : ℕ, (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[k] (v, rhoNode1 FF v)
      ∈ insert (w, v)
          {d | ∃ n : ℕ, n < N ∧ d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} := by
    intro k
    induction k with
    | zero => exact hmem0
    | succ k ih =>
        rw [Function.iterate_succ_apply'
          (ffOfHyp_p3 0 V (E ∪ {{v, w}})) k (v, rhoNode1 FF v)]
        rcases Set.mem_insert_iff.mp ih with h | h
        · rw [h, T3]; exact hmem0
        · obtain ⟨n, hn, hdart⟩ := h
          rw [hdart]
          rcases Nat.lt_or_ge (n + 1) N with h1 | h1
          · rw [T1 n h1]
            exact Set.mem_insert_of_mem _ ⟨n + 1, h1, rfl⟩
          · have hb : (rhoNode1 FF)^[n + 1] v = w := by
              rw [show n + 1 = N from by omega]; exact hNhit
            rw [hb, show n = N - 1 from by omega, T2]
            exact Set.mem_insert_iff.mpr (Or.inl rfl)
  have hcascade : ∀ n : ℕ, n < N →
      (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[n] (v, rhoNode1 FF v)
        = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
        intro hn
        rw [Function.iterate_succ_apply'
          (ffOfHyp_p3 0 V (E ∪ {{v, w}})) m (v, rhoNode1 FF v), ih (by omega),
          T1 m (by omega)]
  have hfold : (ffOfHyp_p3 0 V (E ∪ {{v, w}}))^[N] (v, rhoNode1 FF v) = (w, v) := by
    have hsplit : N = N - 1 + 1 := by omega
    rw [hsplit, Function.iterate_succ_apply'
      (ffOfHyp_p3 0 V (E ∪ {{v, w}})) (N - 1) (v, rhoNode1 FF v),
      hcascade (N - 1) (by omega)]
    rw [show (N - 1) + 1 = N from by omega, hNhit, T2]
  rw [DETERMINE_FV_p35 HS hHS (v, rhoNode1 FF v)]
  ext z
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk]
    exact hwalk k
  · intro hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact ⟨N, by rw [h]; exact hfold⟩
    · obtain ⟨n, hn, hdart⟩ := h
      exact ⟨n, by rw [hcascade n hn]; exact hdart.symm⟩

set_option linter.unusedVariables false in
/-- **F2 主件**（B 车道 DELIVERY §3 F2 陈述逐字 + 编排者裁定的显式前提
`hEE2`）——对角增广超图的基面 `(v, rhoNode1 FF v)` 携带 hvisit 窗口
参数化：周期 `k = p`（ρ-轨道周期，= card V）、窗长 `k' = N + 1`（N =
ρ-轨道自 v 首次命中 w 的下标；`k' < k` 因 `w ≠ ivsρ v` 即 `hdiag`）、
起点 `r = 0`、注入序列 `vv i = ρ^[i % p] v`。`hfanAug`/`hdV` 为 F2 陈述
逐字前提（本证明未消费，`hdV` 可由 `slotE_ofEE2_p35` 从 `hEE2` 导出）。 -/
theorem F_PRIME_ABSTRACT_p35 (V E FF v w) (hfan : ConvexLocalFan V E FF)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hdiag : ({v, w} : Set V3) ∉ E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∃ (k k' r : ℕ) (vv : ℕ → V3), 0 < k ∧ 0 < k' ∧ k' < k ∧ Periodic vv k ∧
      (∀ i j : ℕ, i < k → j < k → i ≠ j → vv i ≠ vv j) ∧
      Set.range (fun i : ℕ => (vv (i % k' + r), vv ((i + 1) % k' + r)))
        = HS.face (v, rhoNode1 FF v) := by
  obtain ⟨hLF, -⟩ := hfan
  obtain ⟨N, hN2, hNhit, hNmin, hface⟩ :=
    f2FaceCore_p35 hLF hEE2 hv hw hwv hsub hdiag HS hHS
  have horb : ∀ z ∈ V, orbitF_p3 (rhoNode1 FF) z = V := kchOrbitMapV_p35 hLF hEE2
  obtain ⟨p, hp0, hpv, hwinj, hset, -⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (V := V) horb hv
  have kitv := lfVertKit_p35 hLF hEE2 hv
  -- N < p（首中性 + 轨道覆盖）与 N ≠ p - 1（w ≠ ivsρ v），得窗长 N + 1 < p
  have hpredv : (rhoNode1 FF)^[p - 1] v = ivsRhoNode1 FF v := by
    have hitV : ∀ m : ℕ, (rhoNode1 FF)^[m] v ∈ V := kchIterInV_p35 hLF hEE2 hv
    have hinjV := @f2RhoInjOnV_p35 (V := V) (FF := FF) v hv horb p hp0 hpv hwinj
    refine hinjV (hitV (p - 1)) kitv.2.2.2.1 ?_
    have a1 : rhoNode1 FF ((rhoNode1 FF)^[p - 1] v) = v := by
      rw [← Function.iterate_succ_apply' (rhoNode1 FF) (p - 1) v,
        show Nat.succ (p - 1) = p from by omega, hpv]
    rw [a1, kitv.2.2.1]
  have hsDv : w ≠ rhoNode1 FF v ∧ w ≠ ivsRhoNode1 FF v := hs3DiagNe_p35 hLF hEE2 hv hdiag
  have hNnp : N ≠ p - 1 := by
    intro hc
    rw [hc, hpredv] at hNhit
    exact hsDv.2 hNhit.symm
  have hwV : w ∈ ({(rhoNode1 FF)^[n] v | n < p} : Set V3) := by rw [hset]; exact hw
  obtain ⟨j, hjp, hjw⟩ := hwV
  have hNltp : N < p := by
    rcases Nat.lt_or_ge j N with h | h
    · exact absurd hjw (hNmin j (by omega))
    · omega
  have hklt : N + 1 < p := by omega
  -- 序列与窗口算术
  have hkey : ∀ i : ℕ, i % (N + 1) ≤ N := fun i =>
    Nat.le_of_lt_succ (Nat.mod_lt i (by omega))
  have hsuccmod : ∀ i : ℕ, i % (N + 1) < N →
      (i + 1) % (N + 1) = i % (N + 1) + 1 := by
    intro i hiN
    have hA : i % (N + 1) + 1 < N + 1 := by omega
    have hB : (1:ℕ) % (N + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    calc (i + 1) % (N + 1)
        = (i % (N + 1) + 1 % (N + 1)) % (N + 1) := Nat.add_mod i 1 (N + 1)
      _ = (i % (N + 1) + 1) % (N + 1) := by rw [hB]
      _ = i % (N + 1) + 1 := Nat.mod_eq_of_lt hA
  have hper : Periodic (fun i : ℕ => (rhoNode1 FF)^[i % p] v) p := by
    intro i
    show (rhoNode1 FF)^[(i + p) % p] v = (rhoNode1 FF)^[i % p] v
    rw [Nat.add_mod_right]
  have hinj : ∀ i j : ℕ, i < p → j < p → i ≠ j →
      (fun i : ℕ => (rhoNode1 FF)^[i % p] v) i
        ≠ (fun i : ℕ => (rhoNode1 FF)^[i % p] v) j := by
    intro i j hi hj hne hcc
    have hcc' : (rhoNode1 FF)^[i % p] v = (rhoNode1 FF)^[j % p] v := hcc
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hcc'
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hcc' (hwinj i j h hj)
    · exact hne h
    · exact absurd hcc'.symm (hwinj j i h hi)
  have e1 : ∀ i : ℕ, (i % (N + 1)) % p = i % (N + 1) := fun i =>
    Nat.mod_eq_of_lt (by have := hkey i; have := hNltp; omega)
  have hFr : Set.range (fun i : ℕ =>
      ((fun i : ℕ => (rhoNode1 FF)^[i % p] v) (i % (N + 1) + 0),
        (fun i : ℕ => (rhoNode1 FF)^[i % p] v) ((i + 1) % (N + 1) + 0)))
      = HS.face (v, rhoNode1 FF v) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      show ((rhoNode1 FF)^[i % (N + 1) % p] v, (rhoNode1 FF)^[(i + 1) % (N + 1) % p] v)
        ∈ HS.face (v, rhoNode1 FF v)
      rw [hface]
      rcases Nat.lt_or_ge (i % (N + 1)) N with h | h
      · rw [e1 i, hsuccmod i h,
          Nat.mod_eq_of_lt (show i % (N + 1) + 1 < p
            from by have := hkey i; have := hNltp; omega)]
        exact Set.mem_insert_of_mem _ ⟨i % (N + 1), h, rfl⟩
      · have hN : i % (N + 1) = N := le_antisymm (hkey i) (by omega)
        have hB : (i + 1) % (N + 1) = 0 := by
          rw [Nat.add_mod, show (1:ℕ) % (N + 1) = 1 from Nat.mod_eq_of_lt (by omega),
            hN, Nat.mod_self]
        rw [hN, hB, Nat.mod_eq_of_lt hNltp, Nat.zero_mod, hNhit]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · intro hz
      rw [hface] at hz
      rcases Set.mem_insert_iff.mp hz with h | h
      · refine ⟨N, ?_⟩
        show ((rhoNode1 FF)^[(N % (N + 1) + 0) % p] v,
            (rhoNode1 FF)^[((N + 1) % (N + 1) + 0) % p] v) = z
        have hNm : N % (N + 1) < p := by have := hkey N; omega
        rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hNm, Nat.mod_self,
          Nat.zero_mod, Nat.mod_eq_of_lt (show N < N + 1 from by omega), hNhit]
        exact h.symm
      · obtain ⟨n, hn, hdart⟩ := h
        refine ⟨n, ?_⟩
        show ((rhoNode1 FF)^[(n % (N + 1) + 0) % p] v,
            (rhoNode1 FF)^[((n + 1) % (N + 1) + 0) % p] v) = z
        rw [Nat.add_zero, Nat.add_zero, e1 n,
          hsuccmod n (by rw [Nat.mod_eq_of_lt (show n < N + 1 from by omega)]; exact hn),
          Nat.mod_eq_of_lt (show n % (N + 1) + 1 < p
            from by have := hkey n; have := hNltp; omega),
          Nat.mod_eq_of_lt (show n < N + 1 from by omega)]
        exact hdart.symm
  refine ⟨p, N + 1, 0, fun i => (rhoNode1 FF)^[i % p] v, hp0, by omega, hklt,
    hper, hinj, hFr⟩

-- ===== merged block: lane NC2 (续141 M1f 合并, 编排者) =====
/-! ## NC2 车道 — `¬ Circular V E` 主件装配（ejrcfjd-dw-NC2-circ-w1，2026-10-28）

NC 车道（ejrcfjd-dw-NC-noncol-w1）DELIVERY §2 三行装配文本的落地。NC 车道在
「大上下文头部一串应用 + contra 应用」合体时 elaborator 稳定 whnf 5M 心跳烧穿
（头部各 tactic 单独过、contra 单独过、合体烧）；本块按写法纪律装配：
- 所有 `have` 不带类型注解（`have h := term`），类型随项而得、不让 unifier 反推；
- 头部打包件（`nc2CircWedgePack_p35`）的 ∃ 结论每个分量完全显式
  （无 metavariable、楔端点 `ivsRhoNode1 FF v` 逐字入型）；
- contra 应用逐槽 `refine … ?_`，三枚 `V ⊆ P` 槽独立 `exact` 物化；
- Set-literal 形（`{0, v, w}` vs `insert 0 {v,w}`）逐字书写对齐，不让
  unifier 猜。

数学链（Circular 支，全原料闭于 M1d）：`VPLANE_OF_CIRCULAR_p35`（平面化，
`Circular V E` → 过 0 平面 `P ⊇ V`）→ dart `(v, ρv)`（`lfVertKit_p35`）处
`hsub` + `WEDGE_IN_FAN_LOFA_DETER2_p35` 给半和点 `y ∈ wedge 0 v (ρv) (ιv)`
（惯用法同 M1d `diagPlace_p35`），即 `0 < azim 0 v (ρv) y < azim 0 v (ρv) (ιv)`；
`y ∈ aff{0,v,w} ⊆ P`（`P` 为 kch 平面 = affineSpan 载体）；全体点共面 `P`
⟹ `ncAzimPlaneDich_p35` 二分 ⟹ `ncDichContra_p35` 严格夹逼矛盾。
主件 `ncNotCircular_p35` = EJRCFJD 根五前提 + `hEE2` 直出 `¬ Circular V E`，
N 车道 `hanti`（经 `ncHantiOfNotCircular_p35`）由此解锁。 -/

set_option maxHeartbeats 400000 in
/-- **Circular 支头部打包**（NC DELIVERY §2 第 1 行的重建件）：根五前提 +
`hEE2` + `Circular V E` 打包出收口所需全部原料的 ∃ 形——ρ-伙伴 `rv`、
半和点 `y`、过 0 平面 `P`、以及 dart 非共线与楔内严格夹逼。结论每个分量
完全显式；各分量在体内先 `have` 钉形再总装。 -/
theorem nc2CircWedgePack_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2) (hcirc : Circular V E)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E) :
    ∃ rv y : V3, ∃ P : Set V3, rv ∈ V ∧ ivsRhoNode1 FF v ∈ V ∧
      v ≠ (0:V3) ∧ w ≠ (0:V3) ∧ (v, rv) ∈ FF ∧ kchPlane_p35 P ∧
      (0:V3) ∈ P ∧ V ⊆ P ∧ y ∈ P ∧
      (0:ℝ) < azim (0:V3) v rv y ∧
      azim (0:V3) v rv y < azim (0:V3) v rv (ivsRhoNode1 FF v) := by
  obtain ⟨P, hPk, h0P, hVP⟩ := VPLANE_OF_CIRCULAR_p35 hfan hEE2 hcirc
  have hfanL := hfan.1
  have h0V : (0:V3) ∉ V := hfan.1.1.2.2.2.1
  obtain ⟨hdart, -, -, hivV, hEEv, hne⟩ := lfVertKit_p35 hfanL hEE2 hv
  have hρV := (kchDartInV_p35 hfanL hdart).2
  have h0v : (0:V3) ≠ v := fun hc => h0V (hc ▸ hv)
  have h0w : (0:V3) ≠ w := fun hc => h0V (hc ▸ hw)
  have hv0 := Ne.symm h0v
  have hw0 := Ne.symm h0w
  -- 半和点落 `affGt {0} {v, w}`（diagPlace_p35 同法）
  have hz1 : ((1:ℝ) - 1 / 2 - 1 / 2) = 0 := by norm_num
  have hmem : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ affGt ({0} : Set V3) {v, w} := by
    refine affGt_two_mem_p35 (v0 := 0) (v1 := v) (v2 := w) (c1 := 1/2) (c2 := 1/2)
      (by norm_num) (by norm_num) (by norm_num) ?_ h0v h0w hwv
    rw [hz1, zero_smul, zero_add]
  have hsub' : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ wedgeInFanGt_p3 (v, rhoNode1 FF v) E :=
    hsub (v, rhoNode1 FF v) hdart hmem
  -- 楔展开（`wedgeInFanGt_two_p35`，lfVertKit 两元 EE 形直接给）
  have hwedge : wedgeInFanGt_p3 (v, rhoNode1 FF v) E
      = Kepler.Geom.wedge (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) :=
    wedgeInFanGt_two_p35 (d := (v, rhoNode1 FF v)) hEEv hne rfl
  have hwmem : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈
      Kepler.Geom.wedge (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) := by
    rw [← hwedge]
    exact hsub'
  obtain ⟨-, hposm, hltm⟩ := wedgeMem_p35 hwmem
  -- 半和点落平面 P：aff{0,v,w} ⊆ P（P = 某 affineSpan 载体，含 0、v、w）
  have hyaff : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈
      (affineSpan ℝ ({(0:V3), v, w} : Set V3) : Set V3) :=
    ncMemSpanPair_p35 (c1 := 1/2) (c2 := 1/2) rfl
  have hPsub : ({(0:V3), v, w} : Set V3) ⊆ P := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact h0P
    · exact hVP hv
    · exact hVP hw
  have hyP : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ P := by
    obtain ⟨p1, p2, p3, -, hPeq⟩ := hPk
    have hPs' : ({(0:V3), v, w} : Set V3) ⊆
        (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := by
      rw [← hPeq]
      exact hPsub
    have hle := affineSpan_le.mpr hPs'
    rw [hPeq]
    exact hle hyaff
  exact ⟨rhoNode1 FF v, (((1:ℝ)/2)•v + ((1:ℝ)/2)•w), P, hρV, hivV, hv0, hw0,
    hdart, hPk, h0P, hVP, hyP, hposm, hltm⟩

set_option maxHeartbeats 400000 in
/-- **Circular 支不相容核**（NC DELIVERY §2 第 2 行）：打包件 obtain 后逐分量
钉形，contra 应用逐槽 refine——三枚 `V ⊆ P` 槽独立 `exact`，dart 非共线槽
（`kchDartNonColl_p35` 输出形 `{0, hdart.1, hdart.2}` ↔ `{0, v, rv}`）由
投影 defeq 平凡闭合，全部为微小单步统一。 -/
theorem nc2CircSliceFalse_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2) (hcirc : Circular V E)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E) : False := by
  obtain ⟨rv, y, P, hρV, hivV, hv0, hw0, hdart, hPk, h0P, hVP, hyP, hpos, hlt⟩ :=
    nc2CircWedgePack_p35 (V := V) (E := E) (FF := FF) (v := v) (w := w)
      hfan hEE2 hcirc hv hw hwv hsub
  have hncv := kchDartNonColl_p35 hfan.1 hdart
  refine ncDichContra_p35 (P := P) (v := v) (rv := rv)
    (ivv := ivsRhoNode1 FF v) (y := y) hPk h0P ?_ hv0 ?_ hncv ?_ hyP hpos hlt
  · exact hVP hv
  · exact hVP hρV
  · exact hVP hivV

set_option maxHeartbeats 400000 in
/-- **主件**：EJRCFJD 根五前提 + `hEE2` ⟹ `¬ Circular V E`
（NC DELIVERY §3 的一行装配；`nc2CircSliceFalse_p35` 编译后即得）。 -/
theorem ncNotCircular_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V)
    (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) : ¬ Circular V E :=
  fun hcirc => nc2CircSliceFalse_p35 (V := V) (E := E) (FF := FF) (v := v) (w := w)
    hfan hEE2 hcirc hv hw hwv hsub

set_option maxHeartbeats 400000 in
/-- **共线对出 Lunar**（Lunar 支前沿归约件）：根五前提 + `hEE2` 下，`V` 内
任意相异共线对 `(a, b)` 必为 `Lunar a b V E`——`CVLF_CIRCULAR_LUNAR_p35`
二分 + `ncNotCircular_p35` 消去 Circular 支（`Lunar` 定义首合取支即
`¬Circular V E`，二分是平凡装置）。剩余工作 = `Lunar` 出矛盾
（HOL `PROVE_THE_SLICE_ASSUMPTION` Lunar 支 ：5747-5966，HKIRPEP 链
local_lemmas.hl:6027），见 `ncSliceNoncollinear_p35` 门形。 -/
theorem nc2LunarOfCollinear_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w a b : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V)
    (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hcol : Collinear ℝ ({(0:V3), a, b} : Set V3)) : Lunar a b V E := by
  have hvwAB : ({a, b} : Set V3) ⊆ V := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  rcases CVLF_CIRCULAR_LUNAR_p35 hfan hvwAB hcol hab with hc | hl
  · exact absurd hc (ncNotCircular_p35 hfan hv hw hwv hsub hEE2)
  · exact hl

set_option maxHeartbeats 400000 in
/-- **切片非共线（Lunar 门形条件主件）**：根五前提 + `hEE2` + Lunar 杀手门
（`hnl`：`V` 内相异共线对均非 Lunar——即 Lunar 支证假的消费形）⟹ 全非共线
`∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t`。Circular 支经
`nc2LunarOfCollinear_p35`（= `ncNotCircular_p35` + CVLF）全闭。两门形
（此处 ¬Lunar 形 / 「共线对必 circular」形）经 `Lunar` 定义首合取支平凡互转。 -/
theorem ncSliceNoncollinear_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V)
    (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hnl : ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
      Collinear ℝ ({(0:V3), a, b} : Set V3) → ¬ Lunar a b V E) :
    ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t := by
  intro z hz t ht htz hcol
  have hzV : z ∈ V := by
    rcases Set.mem_insert_iff.mp hz with h1 | h1
    · rw [h1]; exact hv
    · rw [h1]; exact hw
  exact absurd (nc2LunarOfCollinear_p35 (V := V) (E := E) (FF := FF) (a := z) (b := t)
      hfan hv hw hwv hsub hEE2 hzV ht (Ne.symm htz) hcol)
    (hnl z hzV t ht (Ne.symm htz) hcol)

-- ===== merged block: lane NL (续142 M1g 合并, 编排者) =====
-- ===== lane NL (ejrcfjd-dw-NL-lunar-w1, Lunar 支) =====
/-! ## Lunar 支：`z ∈ {v, w}` 处共线顶点不可 Lunar（HOL `PROVE_THE_SLICE_ASSUMPTION`
Lunar 分支 local_lemmas1.hl:5747-5966 的移植）

HOL Lunar 分支消费链（行号链）：
1. `HKIRPEP`（local_lemmas.hl:6027）@local_lemmas1.hl:5747：`convex_local_fan +
   lunar (v,w) V E` 出**轨道两半**（`?i. i < CARD V ∧ i ≠ 0 ∧ i ≠ 1 ∧
   w = ITER i ρ v ∧ {ITER l ρ v | 0 < l < i} = aff_gt {0,v} {ρv} ∩ V`，对称
   j-半经 `LUNAR_COMM` 换序）+ 内角平角/正性四支；
2. `CARD_V_TWO_HAFL_CIRCLE`（local_lemmas1.hl:4671）@:5752：`i + j = CARD V`；
3. `POINT_PRESENTED_IN_RHOND1`（local_lemmas1.hl:3877）@:5759：切片伙伴
   `w = ITER n ρ v`（n < CARD V 且最小）；
4. 案分 `n = 0 / n < i / n = i / n > i`（:5763/:5765/:5857/:5906），各支以
   `hsub`（半和点 `y` 落 dart `(v, ρv)` 处楔）+ 楔内严格夹逼 vs 雉内方位角
   推矛盾（:5801-5805/:5929-5944/:5961-5966）。

**已闭于本块**（LA35 面，零 sorry）：
- 第 2、3 步为纯轨道计数，经 `kchOrbitMapV_p35` + `kchOrbitCycle_p35`
  （LA35Pre 在面）直出：`nlPointPresented_p35`、`nlCardTwoHalfCircle_p35`
  （不消费 `i < CARD V` 前件——轨道周期计数路线更省）；
- 第 4 步全部分支矛盾闭于本块：`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`（ll:4719）
  ↦ `kchCharLite_p35`（LA35Pre 在面，两合取面）、`LOCAL_FAN_RHO_NODE_PROS2`
  ↦ `lfVertKit_p35`、`WEDGE_IN_FAN_LOFA_DETER2` ↦ `wedgeInFanGt_two_p35`、
  `Planarity.exists_in_aff_gt_disjoint`+`AFF_GT_SUB_AFF_UNION` 消费 ↦
  `affGt_two_mem_p35` 半和点、`LOFA_IMP_V_DIFF` ↦ `0 ∉ V` 面事实；
  HOL 的 aff_gt 单调/换生成元三件（`COLL_IN_AFF_GT_AFF_GT_EQ` ll:5488、
  `AFF_GT_MONO_TRANS` ll:4343、`COLL_IN_AFF_GT_TOO` ll:5427）在 Lean 侧由
  `nlMemAffGtPair1_p35` 逐系数显式算术替代（面 `Affsign` 无锚点符号约束，
  雉成员即显式系数分解，配合 `module` 线性组合）；方位角换生成元
  （`AZIM_EQ_0_ALT`/`AZIM_EQ_ALT` 消费形）↦ `nlAzimRay_p35`：`y = c•b + d•v`
  （`0 < c`）时 `azim 0 v a y = azim 0 v a b`——经 `azimSpec_exists` +
  `azim_eq_of_spec`（Kepler.Geom 在面）把 b 的 AzimSpec 表示线性搬运到 y，
  免标架坐标比对。

**精确前沿 = `hHK` 界面**（本块唯一未闭输入，即 HKIRPEP 结论的轨道-雉两半；
内角平角四支 `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`(ll:4222)/
`LUNAR_IMP_INTERIOR_ANGLE_EQQ`(ll:5915)/`AFF_IVS_RHO_NODE_EQQ`(ll:5578)/
`CONVEX_LOFA_IMP_INANGLE_LE_PI`(ll:5818)/`INTERIOR_ANGLE1_POS`(ll:3989)
与集合等式反向（`AFF_GT_SAME_WITH_ENDS` 链）**均不被四分支消费**，未入界面）：
HKIRPEP 依赖 `HALP_CIRCLE_IS_INTERSECTION`（ll:5653）←
`LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100`（ll:5534）←
`LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT`（ll:4726，体约 810 行）←
`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` + `HALF_CIRCULAR_IN_PLANE`（ll:4431），
属独立 HKIRPEP 波（约 1500+ 行 HOL），本车道预算内不渲染。
`Lunar` 的首合取支 `¬ Circular V E` 由 `ncNotCircular_p35`（M1f 已闭）
单独给出；本块四分支不消费它（HOL 同构：Lunar 支矛盾纯由轨道-楔几何出）。

z = w 支经根前提换序（HOL :5654-5660 `INSERT_COMM` 对称支）：`hsub`/`hcol`
的集合字面量经 `Set.insert_comm` 换序后套 z = v 支件。 -/

/-- 单生成元二元锚锥成员的系数刻画（HOL `AFF_GT_MONO`/`COLL_IN_AFF_GT_*`
消费面的替代：面 `Affsign` 只约束目标点严格正，锚点系数自由）。 -/
theorem nlMemAffGtPair1_p35 {v0 v1 x z : V3} (hv01 : v0 ≠ v1)
    (hx0 : x ≠ v0) (hx1 : x ≠ v1) :
    z ∈ affGt ({v0, v1} : Set V3) ({x} : Set V3) ↔
      ∃ β δ : ℝ, 0 < β ∧ z - v0 = β • (x - v0) + δ • (v1 - v0) := by
  have hfin : (({v0, v1} : Set V3) ∪ {x}).Finite :=
    (Set.Finite.insert v0 (Set.finite_singleton v1)).union (Set.finite_singleton x)
  have h3 : hfin.toFinset = ({v0, v1, x} : Finset V3) := by
    ext u
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsum : ∀ f : V3 → ℝ, ∑ u ∈ hfin.toFinset, f u = f v0 + f v1 + f x := by
    intro f
    rw [h3, Finset.sum_insert (show v0 ∉ ({v1, x} : Finset V3) from by simp [hv01, Ne.symm hx0]),
      Finset.sum_insert (show v1 ∉ ({x} : Finset V3) from by simp [Ne.symm hx1]),
      Finset.sum_singleton]
    ring
  have hsumv : ∀ f : V3 → ℝ, ∑ u ∈ hfin.toFinset, f u • u
      = f v0 • v0 + f v1 • v1 + f x • x := by
    intro f
    rw [h3, Finset.sum_insert (show v0 ∉ ({v1, x} : Finset V3) from by simp [hv01, Ne.symm hx0]),
      Finset.sum_insert (show v1 ∉ ({x} : Finset V3) from by simp [Ne.symm hx1]),
      Finset.sum_singleton]
    abel
  unfold affGt Affsign
  constructor
  · rintro ⟨f, hf, hz, hpos, hone⟩
    rw [hsumv f] at hz
    rw [hsum f] at hone
    have hβ := hpos x (by simp)
    refine ⟨f x, f v1, hβ, ?_⟩
    have hf0 : f v0 = 1 - f v1 - f x := by linarith
    rw [hz, hf0]
    module
  · rintro ⟨β, δ, hβ, hz⟩
    refine ⟨fun u => if u = x then β else if u = v1 then δ else 1 - β - δ, hfin, ?_, ?_, ?_⟩
    · rw [hsumv _,
        show z = (z - v0) + v0 from (sub_add_cancel z v0).symm, hz]
      have e0 : ((if v0 = x then β else if v0 = v1 then δ else 1 - β - δ : ℝ)) = 1 - β - δ := by
        simp [hv01, Ne.symm hx0]
      have e1 : ((if v1 = x then β else if v1 = v1 then δ else 1 - β - δ : ℝ)) = δ := by
        simp [Ne.symm hx1]
      have ex : ((if x = x then β else if x = v1 then δ else 1 - β - δ : ℝ)) = β := by
        simp
      rw [e0, e1, ex]
      module
    · intro u hu
      have hu' : u = x := Set.mem_singleton_iff.mp hu
      subst hu'
      simpa using hβ
    · rw [hsum _]
      simp [hv01, hx0, hx1, Ne.symm hx0, Ne.symm hx1]

/-- 方位角生成元线性搬运（HOL `AZIM_EQ_0_ALT`/`AZIM_EQ_ALT` 的消费形）：
`y = c•b + d•v` 且 `0 < c` 时，绕轴 `(0, v)` 由生成元 `b` 换成 `y` 方位角不变。
证明 = `azimSpec_exists` + `azim_eq_of_spec`：把 b 的 AzimSpec 帧表示
`b - 0 = r2(cos(ψ+θ)e1 + sin(ψ+θ)e2) + h2•(v-0)` 线性搬到
`y - 0 = c•(b-0) + d•(v-0)`（r2、h2 槽分别换 `c*r2`、`c*h2 + d`），角度槽不变。 -/
private theorem nlAzimRay_p35 {v a b y : V3} (hv0 : v ≠ (0:V3))
    (ha : ¬ Collinear3 (0:V3) v a) (hb : ¬ Collinear3 (0:V3) v b)
    {c d : ℝ} (hc : 0 < c) (hy : y = c • b + d • v) :
    azim (0:V3) v a y = azim (0:V3) v a b := by
  have hstep : ((y - (0:V3) : V3)) = c • ((b - (0:V3) : V3)) + d • ((v - (0:V3) : V3)) := by
    rw [hy]
    simp only [sub_zero]
  obtain ⟨θ, hspec⟩ := azimSpec_exists (v := (0:V3)) (w := v) ha hb
  have hbθ : azim (0:V3) v a b = θ := azim_eq_of_spec ha hb hspec
  obtain ⟨hb0, hb1, h1, h2, hframes⟩ := hspec
  have hncy : ¬ Collinear3 (0:V3) v y := by
    intro hcon
    obtain ⟨e, he⟩ := (collinear3_iff_smul hv0).mp hcon
    have hdc : c ≠ 0 := ne_of_gt hc
    rw [he] at hstep
    have h5 : c • ((b - (0:V3) : V3)) = (e - d) • ((v - (0:V3) : V3)) := by
      have h6 : (e - d) • ((v - (0:V3) : V3))
          = e • ((v - (0:V3) : V3)) - d • ((v - (0:V3) : V3)) := sub_smul e d _
      rw [h6, hstep]
      module
    have h8 : ((b - (0:V3) : V3)) = ((e - d) / c) • ((v - (0:V3) : V3)) := by
      refine (smul_right_injective (M := V3) hdc ?_).symm
      show c • (((e - d) / c) • ((v - (0:V3) : V3))) = c • ((b - (0:V3) : V3))
      rw [smul_smul]
      have h7 : c * ((e - d) / c) = e - d := by
        field_simp
      rw [h7]
      exact h5.symm
    refine hb ((collinear3_iff_smul hv0).mpr ⟨((e - d) / c), h8⟩)
  have hyθ : AzimSpec (0:V3) v a y θ :=
    ⟨hb0, hb1, h1, c * h2 + d, fun e1 e2 e3 heON haxis hwne =>
      let ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ :=
        hframes e1 e2 e3 heON haxis hwne
      ⟨ψ, r1, c * r2, hrep1, by
        rw [hstep, hrep2]
        module, hr1, by positivity⟩⟩
  exact azim_eq_of_spec ha hncy hyθ |>.trans hbθ.symm

/-- 切片顶点的 ρ-表示（HOL `POINT_PRESENTED_IN_RHOND1`，local_lemmas1.hl:3877；
`kchOrbitMapV_p35` + `kchOrbitCycle_p35` 直出：最小 n 经周期前 p 项两两相异
即得）。 -/
theorem nlPointPresented_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hv : v ∈ V) (hw : w ∈ V) :
    ∃ n : ℕ, n < V.ncard ∧ (rhoNode1 FF)^[n] v = w ∧
      ∀ m : ℕ, m < n → (rhoNode1 FF)^[m] v ≠ w := by
  have horb := kchOrbitMapV_p35 hfanL hEE2
  obtain ⟨p, hp0, hpx, hdis, hset, hcard⟩ := kchOrbitCycle_p35 horb hv
  have hw' : w ∈ ({(rhoNode1 FF)^[k] v | k < p} : Set V3) := by
    rw [hset]
    exact hw
  obtain ⟨n, hn, hnw⟩ := hw'
  refine ⟨n, ?_, hnw, ?_⟩
  · rw [hcard]
    exact hn
  · intro m hm hcon
    exact hdis m n hm hn (hcon.trans hnw.symm)

/-- 半圈两极轨道步数互补（HOL `CARD_V_TWO_HAFL_CIRCLE`，local_lemmas1.hl:4671；
HOL 消费点 :5752。前件 `v ≠ w` 与 `i, j < CARD V` 逐字保留（HOL 同形）：轨道
周期计数路线——`ρ^[i+j] v = v` 与最小周期 p = `V.ncard` 案分比较——小于 p 违
两两相异、大于 p 经 `kchOrbitKey_p35`（`i + j < 2p` 由 i, j < p 出）亦违两两
相异、为零经 `v ≠ w` 出，故 `i + j = p`。 -/
theorem nlCardTwoHalfCircle_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hv : v ∈ V) (hwv : v ≠ w)
    {i j : ℕ} (hi : i < V.ncard) (hj : j < V.ncard)
    (hit : (rhoNode1 FF)^[i] v = w) (hjt : (rhoNode1 FF)^[j] w = v) :
    i + j = V.ncard := by
  have horb := kchOrbitMapV_p35 hfanL hEE2
  obtain ⟨p, hp0, hpx, hdis, -, hcard⟩ := kchOrbitCycle_p35 horb hv
  have hilt : i < p := by rw [← hcard]; exact hi
  have hjlt : j < p := by rw [← hcard]; exact hj
  have hcycle : (rhoNode1 FF)^[i + j] v = v := by
    rw [Nat.add_comm, Function.iterate_add_apply, hit]
    exact hjt
  rcases Nat.eq_zero_or_pos (i + j) with hk0 | hkpos
  · have hi0 : i = 0 := by omega
    rw [hi0, Function.iterate_zero_apply] at hit
    exact absurd hit hwv
  rcases Nat.lt_trichotomy (i + j) p with hlt | heq | hgt
  · have hcon := hdis 0 (i + j) hkpos hlt
    rw [Function.iterate_zero_apply] at hcon
    exact absurd hcycle.symm hcon
  · rw [heq]
    exact hcard.symm
  · have hkey := kchOrbitKey_p35 horb hv (Nat.le_of_lt hgt)
      (by rw [hpx]; exact hcycle.symm)
    have hcon := hdis 0 ((i + j) - p) (by omega) (by omega)
    rw [Function.iterate_zero_apply] at hcon
    exact absurd hkey.symm hcon

set_option maxHeartbeats 400000 in
/-- **楔内半和点三元组**（NC2 已验证链独立成件：`affGt` 半和点 + dart `(v, ρv)`
处 `hsub` + `wedgeInFanGt_two_p35` 楔展开 + `wedgeMem_p35` 夹逼；HOL
Planarity.exists_in_aff_gt_disjoint + AFF_GT_SUB_AFF_UNION + WEDGE_IN_FAN_LOFA_DETER2
消费链的合并面）。 -/
private theorem nlHalfsumWedge_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) (hv0 : v ≠ (0:V3)) (hw0 : w ≠ (0:V3))
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E) :
    ¬ Collinear3 (0:V3) v (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∧
      0 < azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∧
      azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)
        < azim (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) := by
  obtain ⟨hdart, -, -, -, hEEv, hneiv⟩ := lfVertKit_p35 hfanL hEE2 hv
  have hwedge : wedgeInFanGt_p3 (v, rhoNode1 FF v) E
      = Kepler.Geom.wedge (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) :=
    wedgeInFanGt_two_p35 (d := (v, rhoNode1 FF v)) hEEv hneiv rfl
  have hz1 : ((1:ℝ) - 1/2 - 1/2) = 0 := by norm_num
  have hycone : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ affGt ({0} : Set V3) {v, w} := by
    refine affGt_two_mem_p35 (v0 := 0) (v1 := v) (v2 := w) (c1 := (1:ℝ)/2) (c2 := (1:ℝ)/2)
      (by norm_num) (by norm_num) (by norm_num) (by rw [hz1, zero_smul, zero_add])
      (Ne.symm hv0) (Ne.symm hw0) hwv
  have hy1 : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ wedgeInFanGt_p3 (v, rhoNode1 FF v) E :=
    hsub (v, rhoNode1 FF v) hdart hycone
  have hywedge : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)
      ∈ Kepler.Geom.wedge (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) := by
    rw [← hwedge]
    exact hy1
  exact wedgeMem_p35 hywedge

set_option maxHeartbeats 400000 in
/-- 两锥支（n < i / n > i）共用收口：`w` 落生成元 `g`（ρv 或 ιv）的开口锥
（系数 β > 0）⟹ 半和点同锥 ⟹ `nlAzimRay_p35` 生成元换算：
n < i 支 `azim 0 v (ρv) y = azim 0 v (ρv) (ρv) = 0` vs 楔内 `0 <`；
n > i 支 `azim 0 v (ρv) y = azim 0 v (ρv) (ιv)` vs 楔内严格小于。 -/
private theorem nlBranchCone_p35 {v w g : V3} {β δ : ℝ}
    (hβ : 0 < β) (hv0 : v ≠ (0:V3)) (hg0 : g ≠ (0:V3))
    (hncρ : ¬ Collinear3 (0:V3) v (rhoNode1 FF v))
    (hncg : ¬ Collinear3 (0:V3) v g)
    (hwcoef : w - (0:V3) = β • (g - (0:V3)) + δ • (v - (0:V3)))
    (hypos : 0 < azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w))
    (hylt : azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)
        < azim (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v))
    (hgx : g = rhoNode1 FF v ∨ g = ivsRhoNode1 FF v) : False := by
  have hw' : w = β • g + δ • v := by
    simp only [sub_zero] at hwcoef
    exact hwcoef
  have hyray : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)
      = ((β / 2) • g + ((1:ℝ)/2 + δ / 2) • v) := by
    rw [hw']; module
  have hyaz := nlAzimRay_p35 (v := v) (a := rhoNode1 FF v) (b := g)
    hv0 hncρ hncg (c := β / 2) (by linarith) hyray
  rcases hgx with h | h
  · -- g = ρv：方位角 = azim_self = 0，vs 楔内 0 <
    have hz : azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)
        = azim (0:V3) v (rhoNode1 FF v) (rhoNode1 FF v) :=
      hyaz.trans (congrArg (fun x => azim (0:V3) v (rhoNode1 FF v) x) h)
    rw [azim_self] at hz
    linarith
  · -- g = ιv：方位角 = 终点角，vs 楔内严格小于
    have hz : azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)
        = azim (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) :=
      hyaz.trans (congrArg (fun x => azim (0:V3) v (rhoNode1 FF v) x) h)
    linarith

set_option maxHeartbeats 400000 in
/-- **Lunar 支头部原料 · ρ 侧**：kchCharLite 于 `v` 出 `ρv ≠ v` 与轴点非共线，
`0 ∉ V` 出 `ρv ≠ 0`。 -/
theorem nlLunarKitA1_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v : V3} (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (h0V : (0:V3) ∉ V) :
    (rhoNode1 FF v ≠ v) ∧
    (rhoNode1 FF v ≠ (0:V3)) ∧
    ¬ Collinear3 (0:V3) v (rhoNode1 FF v) := by
  obtain ⟨hdart, -, -, -, -, -⟩ := lfVertKit_p35 hfanL hEE2 hv
  have hρV : rhoNode1 FF v ∈ V := (kchDartInV_p35 hfanL hdart).2
  have hρ0 : rhoNode1 FF v ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hρV)
  obtain ⟨hrvne, hncrho⟩ := kchCharLite_p35 hfanL hEE2 hv
  exact ⟨hrvne, hρ0, hncrho⟩

set_option maxHeartbeats 400000 in
/-- **Lunar 支头部原料 · ιv 非退化**：`0 ∉ V` 出 `ιv ≠ 0`，`ρ(ιv) = v` +
kchCharLite 于 `ιv` 出 `ιv ≠ v`。 -/
private theorem nlLunarKitA2_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v : V3} (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) (h0V : (0:V3) ∉ V) :
    (ivsRhoNode1 FF v ≠ (0:V3)) ∧
    (ivsRhoNode1 FF v ≠ v) := by
  obtain ⟨-, -, hrhoiv, hivV, -, -⟩ := lfVertKit_p35 hfanL hEE2 hv
  have hiv0 : ivsRhoNode1 FF v ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hivV)
  obtain ⟨hrivne, -⟩ := kchCharLite_p35 hfanL hEE2 hivV
  have hivv : ivsRhoNode1 FF v ≠ v := fun he => hrivne (hrhoiv.trans he.symm)
  exact ⟨hiv0, hivv⟩

set_option maxHeartbeats 400000 in
/-- **Lunar 支头部原料 · ιv 轴点非共线**：dart `(ιv, v)` 的
`kchDartNonColl_p35` + 三点集合换序（inline subset，不走 nlCollSwap）。 -/
private theorem nlLunarKitA3_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v : V3} (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V) :
    ¬ Collinear3 (0:V3) v (ivsRhoNode1 FF v) := by
  obtain ⟨-, hivdart, -, -, -, -⟩ := lfVertKit_p35 hfanL hEE2 hv
  have h := kchDartNonColl_p35 hfanL hivdart
  refine fun hc => h (hc.subset ?_)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

set_option maxHeartbeats 400000 in
/-- **Lunar 支轨道-楔原料**（NC2 pack 同法）：楔内半和点三元组 + 轨道计数
（`n` 最小表示 + `i + j = CARD V` + 两锥成员函数），结论逐分量显式。 -/
private theorem nlLunarKitB_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w t : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hzt : t ≠ v)
    (hHK : ∃ i j : ℕ,
      2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] v = t ∧
      (∀ l : ℕ, 0 < l → l < i →
        (rhoNode1 FF)^[l] v ∈ affGt ({(0:V3), v} : Set V3) {rhoNode1 FF v}) ∧
      2 ≤ j ∧ j < V.ncard ∧ (rhoNode1 FF)^[j] t = v ∧
      (∀ l : ℕ, 0 < l → l < j →
        (rhoNode1 FF)^[l] t ∈ affGt ({(0:V3), v} : Set V3) {ivsRhoNode1 FF v})) :
    ¬ Collinear3 (0:V3) v (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∧
    0 < azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∧
    azim (0:V3) v (rhoNode1 FF v) (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)
      < azim (0:V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) ∧
    ∃ n i j : ℕ,
      n < V.ncard ∧ (rhoNode1 FF)^[n] v = w ∧
      i + j = V.ncard ∧
      (rhoNode1 FF)^[i] v = t ∧
      (∀ l : ℕ, 0 < l → l < i →
        (rhoNode1 FF)^[l] v ∈ affGt ({(0:V3), v} : Set V3) {rhoNode1 FF v}) ∧
      (rhoNode1 FF)^[j] t = v ∧
      (∀ l : ℕ, 0 < l → l < j →
        (rhoNode1 FF)^[l] t ∈ affGt ({(0:V3), v} : Set V3) {ivsRhoNode1 FF v}) := by
  have hfanL := hfan.1
  have h0V : (0:V3) ∉ V := hfan.1.1.2.2.2.1
  have hv0 : v ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hv)
  have hw0 : w ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hw)
  obtain ⟨hycol, hypos, hylt⟩ := nlHalfsumWedge_p35 hfanL hEE2 hv hw hwv hv0 hw0 hsub
  obtain ⟨n, hncard, hnW, -⟩ := nlPointPresented_p35 hfanL hEE2 hv hw
  obtain ⟨i, j, -, hilt, hit, hicn, -, hjlt, hjt, hjcn⟩ := hHK
  have hcard := nlCardTwoHalfCircle_p35 hfanL hEE2 hv hzt.symm hilt hjlt hit hjt
  exact ⟨hycol, hypos, hylt, n, i, j, hncard, hnW, hcard, hit, hicn, hjt, hjcn⟩

set_option maxHeartbeats 400000 in
/-- **Lunar 支四分支矛盾核（z = v 单侧）**：打包件 obtain 后案分 `n = 0 / n < i /
n = i / n > i` 与 HOL :5763/:5765/:5857/:5906 同位：
- n = 0：`w = v` 违 `v ≠ w`；
- n < i：`w = ρ^[n] v`（`0 < n < i`）落 ρv-锥 ⟹ `nlBranchCone_p35`（g = ρv 支）；
- n = i：`t = w` ⟹ 共线前提换 `w` ⟹ 半和点在轴线（0,v）上 ⟹ 楔内 `¬Collinear3` 违之；
- n > i：`w = ρ^[n-i] t`（`0 < n-i < j`，经 `i + j = CARD V`）落 ιv-锥
  ⟹ `nlBranchCone_p35`（g = ιv 支）。 -/
private theorem nlLunarKillOne_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w t : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hzt : t ≠ v)
    (hcol : Collinear ℝ ({(0:V3), v, t} : Set V3))
    (hHK : ∃ i j : ℕ,
      2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] v = t ∧
      (∀ l : ℕ, 0 < l → l < i →
        (rhoNode1 FF)^[l] v ∈ affGt ({(0:V3), v} : Set V3) {rhoNode1 FF v}) ∧
      2 ≤ j ∧ j < V.ncard ∧ (rhoNode1 FF)^[j] t = v ∧
      (∀ l : ℕ, 0 < l → l < j →
        (rhoNode1 FF)^[l] t ∈ affGt ({(0:V3), v} : Set V3) {ivsRhoNode1 FF v})) :
    False := by
  have h0V : (0:V3) ∉ V := hfan.1.1.2.2.2.1
  obtain ⟨hrvne, hρ0, hncrho3⟩ := nlLunarKitA1_p35 hfan.1 hEE2 hv h0V
  obtain ⟨hiv0, hivv⟩ := nlLunarKitA2_p35 hfan.1 hEE2 hv h0V
  have hnciv3 := nlLunarKitA3_p35 hfan.1 hEE2 hv
  obtain ⟨hycol, hypos, hylt,
      ⟨n, i, j, hncard, hnW, hcard, hit, hicn, hjt, hjcn⟩⟩ :=
    nlLunarKitB_p35 hfan hv hw hwv hsub hEE2 hzt hHK
  have hv0 : v ≠ (0:V3) := fun he => h0V (he ▸ hv)
  rcases Nat.lt_trichotomy n i with hni | hni | hni
  · -- n < i（含 n = 0 支）
    rcases n with _ | m
    · have hvw0 : v = w := by rw [← hnW]; simp
      exact hwv hvw0
    · have hwmem : w ∈ affGt ({(0:V3), v} : Set V3) {rhoNode1 FF v} := by
        rw [← hnW]
        exact hicn (m + 1) (by omega) hni
      obtain ⟨β, δ, hβ, hwcoef⟩ :=
        (nlMemAffGtPair1_p35 (v0 := (0:V3)) (v1 := v) (x := rhoNode1 FF v)
          (Ne.symm hv0) hρ0 hrvne).mp hwmem
      exact nlBranchCone_p35 hβ hv0 hρ0 hncrho3 hncrho3 hwcoef hypos hylt
        (Or.inl rfl)
  · -- n = i：t = w，共线前提落到 w
    have htiw : (rhoNode1 FF)^[i] v = w := by
      rw [← hni]
      exact hnW
    have htw : t = w := hit.symm.trans htiw
    have hcw : Collinear ℝ ({(0:V3), v, w} : Set V3) := by
      rw [← htw]
      exact hcol
    obtain ⟨c, hcwv⟩ := (collinear3_iff_smul hv0).mp hcw
    have hw' : w = c • v := by
      simp only [sub_zero] at hcwv
      exact hcwv
    have hyy : ((((1:ℝ)/2)•v + ((1:ℝ)/2)•w : V3) - (0:V3))
        = (((1:ℝ) + c) / 2) • (v - (0:V3)) := by
      rw [hw']
      simp only [sub_zero]
      module
    exact hycol ((collinear3_iff_smul hv0).mpr ⟨((1:ℝ) + c) / 2, hyy⟩)
  · -- n > i：w = ρ^[n-i] t 落 ιv-锥
    have hwit : (rhoNode1 FF)^[n - i] t = w := by
      have h1 : (rhoNode1 FF)^[n - i] t = (rhoNode1 FF)^[n - i] ((rhoNode1 FF)^[i] v) := by
        rw [hit]
      rw [h1, ← Function.iterate_add_apply, ← hnW]
      have hexp : n - i + i = n := by omega
      rw [hexp]
    have hwmem : w ∈ affGt ({(0:V3), v} : Set V3) {ivsRhoNode1 FF v} := by
      rw [← hwit]
      exact hjcn (n - i) (by omega) (by omega)
    obtain ⟨β, δ, hβ, hwcoef⟩ :=
      (nlMemAffGtPair1_p35 (v0 := (0:V3)) (v1 := v) (x := ivsRhoNode1 FF v)
        (Ne.symm hv0) hiv0 hivv).mp hwmem
    exact nlBranchCone_p35 hβ hv0 hiv0 hncrho3 hnciv3 hwcoef hypos hylt
      (Or.inr rfl)

set_option maxHeartbeats 400000 in
/-- **Lunar 杀手（弱门，HOL 原形）**：根五前提 + `hEE2` + `hHK` 界面（HKIRPEP
轨道-雉两半，唯一前沿输入，见块头注）⟹ `∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z →
Collinear ℝ {0,z,t} → ¬ Lunar z t V E`。z = w 支经根前提换序（HOL :5654-5660
`INSERT_COMM` 对称支）。 -/
theorem nlLunarKillAt_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hHK : ∀ a b : V3, a ∈ V → b ∈ V → a ≠ b →
      Collinear ℝ ({(0:V3), a, b} : Set V3) → Lunar a b V E →
      ∃ i j : ℕ,
        2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] a = b ∧
        (∀ l : ℕ, 0 < l → l < i →
          (rhoNode1 FF)^[l] a ∈ affGt ({(0:V3), a} : Set V3) {rhoNode1 FF a}) ∧
        2 ≤ j ∧ j < V.ncard ∧ (rhoNode1 FF)^[j] b = a ∧
        (∀ l : ℕ, 0 < l → l < j →
          (rhoNode1 FF)^[l] b ∈ affGt ({(0:V3), a} : Set V3) {ivsRhoNode1 FF a})) :
    ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z →
      Collinear ℝ ({(0:V3), z, t} : Set V3) → ¬ Lunar z t V E := by
  intro z hz t ht htz hcol hLunar
  rcases Set.mem_insert_iff.mp hz with hz1 | hz1
  · have hz2 : v = z := hz1.symm
    subst hz2
    exact nlLunarKillOne_p35 (V := V) (E := E) (FF := FF) (v := v) (w := w) (t := t)
      hfan hv hw hwv hsub hEE2 htz hcol (hHK v t hv ht htz.symm hcol hLunar)
  · rw [Set.mem_singleton_iff] at hz1
    have hz2 : w = z := hz1.symm
    subst hz2
    have hseteq : ({w, v} : Set V3) = {v, w} := by
      ext u
      simp
      tauto
    have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
      intro x hx s hs
      rw [hseteq] at hs
      exact hsub x hx hs
    exact nlLunarKillOne_p35 (V := V) (E := E) (FF := FF) (v := w) (w := v) (t := t)
      hfan hw hv hwv.symm hsub' hEE2 htz hcol (hHK w t hw ht htz.symm hcol hLunar)

set_option maxHeartbeats 400000 in
/-- **切片非共线（Lunar 门形主件，无门）**：根五前提 + `hEE2` + `hHK` 界面 ⟹
`∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t`。照 `ncSliceNoncollinear_p35`
证明体：`nc2LunarOfCollinear_p35` 出 `Lunar z t` 与本车道弱门 `nlLunarKillAt_p35`
的实例化对撞（hnl 门在此被弱门 + `hHK` 替代，HOL :5747-5966 全链除 HKIRPEP
界面外已闭）。 -/
theorem nlSliceNoncollinear_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hHK : ∀ a b : V3, a ∈ V → b ∈ V → a ≠ b →
      Collinear ℝ ({(0:V3), a, b} : Set V3) → Lunar a b V E →
      ∃ i j : ℕ,
        2 ≤ i ∧ i < V.ncard ∧ (rhoNode1 FF)^[i] a = b ∧
        (∀ l : ℕ, 0 < l → l < i →
          (rhoNode1 FF)^[l] a ∈ affGt ({(0:V3), a} : Set V3) {rhoNode1 FF a}) ∧
        2 ≤ j ∧ j < V.ncard ∧ (rhoNode1 FF)^[j] b = a ∧
        (∀ l : ℕ, 0 < l → l < j →
          (rhoNode1 FF)^[l] b ∈ affGt ({(0:V3), a} : Set V3) {ivsRhoNode1 FF a})) :
    ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t := by
  intro z hz t ht htz hcol
  have hzV : z ∈ V := by
    rcases Set.mem_insert_iff.mp hz with h1 | h1
    · rw [h1]; exact hv
    · rw [h1]; exact hw
  exact absurd (nc2LunarOfCollinear_p35 (V := V) (E := E) (FF := FF) (a := z) (b := t)
      hfan hv hw hwv hsub hEE2 hzV ht (Ne.symm htz) hcol)
    (nlLunarKillAt_p35 (V := V) (E := E) (FF := FF) (v := v) (w := w)
      hfan hv hw hwv hsub hEE2 hHK z hz t ht htz hcol)

-- ===== merged block: lane W (续143 M1h 合并, 编排者) =====
-- ===== lane W (ejrcfjd-dw-W-window-w1, 2026-10-28)：W4 装配窗口槽（W4AsmWindowSlot_p35）供出 =====

/-! ## dw-W-window-w1（EJRCFJD 深水攻坚，车道 W）：W4 装配的四个窗口槽
供出。纯追加块，不改既有行。

交付顺序 W1 → W2 → W3 → W4：
- **W1 原扇窗口槽** `w1OrigWindow_p35`（数据体 `w1Body_p35`）：原凸局扇的
  窗口槽（`fv := FF`、`E' := E` 实例化，类型直接对上装配前提的形状）；
  c = `ιu`（`lfVertKit_p35` 二邻）、k = 轨道周期 = `V.ncard`
  （`kchOrbitMapV_p35` + `kchOrbitCycle_p35`）、ρ = 原轨道；方位界直接来自
  原扇凸性闭楔（`wSectorAt_p35`/`wDartSector_p35` =
  `sandwichTwoOfConvex_p35` 在 `lfVertKit_p35` 两邻分解上的实例）；覆盖/
  成员来自轨道件（`kchIterInV_p35`/`kchPeriodMod_p35`）；非共线来自
  `hncu` + fan6（`kchDartNonColl_p35`）。
- **W2 原扇单调** `w2OrigMono_p35`：W1 槽体 + `nwNoWrapOfWindow_p35`
  （hanti ← `ncHantiOfNotCircular_p35 hnotcirc` 对原边；对角边不出现于原扇
  窗口）⟹ hnowrap ⟹ `monoWindowNowrap_p35` ⟹ `i < j < V.ncard` 的轨道
  方位单调。
- **W3 切片窗口槽**（抽象 (a, b) 形）：基 dart `w3SliceBase_p35`（c = b、
  k = N+1、ρ = 原轨道前缀；`EE_p3 a (ePrime …) = {ρa, b}`；方位界 = W1 的
  界限制到前缀，N < V.ncard）；对角 dart `w3SliceDiag_p35`（c = `ιb` =
  ρ^[N-1] a（前像唯一 `wRhoPreimEq_p35`）、walk = b ↦ a ↦ ρa ↦ … ↦ ιb；
  `EE_p3 b (ePrime …) = {a, ιb}`；方位界 = W2 在 b 处单调 +
  `azimAddTriple_p35` 做减法 `azim 0 b a z = azim 0 b ρb z − θ_a`，θ_a =
  `azim 0 b ρb a`；逐 dart 界来自原扇凸性闭扇，`i = 0` 支 = `azimAxis_p35`
  轴零，`i = 1` 支 = `azim_self`）。
- **W4 装配前提逐字形**：`w4SlotUU_p35` / `w4SlotWU_p35` / `w4SlotUW_p35` /
  `w4SlotWW_p35`（含 `d ∈ fv` 支：基 dart 经 hcore 的 n = 0 项、对角 dart
  经 insert）。

显式前提（DELIVERY 逐条列使用点）：`hEE2`、`hnc`、`hnotcirc`、
`hcoreU`/`hcoreW`（F2/FR 合龙形逐字）。HOL 对应：COVEX_OF_LOFA_HALF_CIRCLE
的两次 `MONO_AZIM_AS_BTA_I`（local_lemmas.hl:4261/:4505）对原扇。 -/

/-- 有向双邻折成 `ePrime` 二邻（W 车道共用）：`{x, y1}` 经 dart `(x, y1)`、
`{x, y2}` 经 dart `(y2, x)` 落 fv，且 E'-邻接过滤成两点集。 -/
private theorem wEEprimeTwo_p35 {x y1 y2 : V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)}
    (h1 : ({x, y1} : Set V3) ∈ E') (hd1 : (x, y1) ∈ fv)
    (h2 : ({x, y2} : Set V3) ∈ E') (hd2 : (y2, x) ∈ fv)
    (hEE : EE_p3 x E' ⊆ ({y1, y2} : Set V3)) :
    EE_p3 x (ePrime_p3 E' fv) = ({y1, y2} : Set V3) := by
  ext z
  have hL : z ∈ EE_p3 x (ePrime_p3 E' fv) ↔ z ∈ ({y1, y2} : Set V3) := by
    simp only [EE_p3, Set.mem_setOf_eq]
    constructor
    · intro hz
      simp only [ePrime_p3, Set.mem_setOf_eq] at hz
      obtain ⟨a0, b0, hab0, hE0, -⟩ := hz
      have hzE : ({x, z} : Set V3) ∈ E' := by rw [hab0]; exact hE0
      exact hEE (show z ∈ EE_p3 x E' from hzE)
    · intro hz
      rcases Set.mem_insert_iff.mp hz with h | h
      · exact ⟨x, y1, by rw [h], h1, hd1⟩
      · exact ⟨y2, x, by rw [h]; exact Set.pair_comm x y2,
          (by rw [← Set.pair_comm x y2]; exact h2), hd2⟩
  exact hL

/-- ρ 前像唯一：`ρ x = ρ y = t` 且 x, y ∈ V ⟹ x = y（轨道周期两两相异 +
kchPeriodMod）。 -/
theorem wRhoPreimEq_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {x y t : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hxV : x ∈ V) (hyV : y ∈ V)
    (hx : rhoNode1 FF x = t) (hy : rhoNode1 FF y = t) : x = y := by
  obtain ⟨p, hp0, hpx, hdis, himg, -⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (V := V)
      (kchOrbitMapV_p35 hfan hEE2) hxV
  have hyO : y ∈ ({x_1 | ∃ n < p, (rhoNode1 FF)^[n] x = x_1} : Set V3) := by
    rw [himg]; exact hyV
  obtain ⟨j, hj1, hj2⟩ : ∃ j < p, (rhoNode1 FF)^[j] x = y := by
    simpa using hyO
  have hyj : rhoNode1 FF ((rhoNode1 FF)^[j] x) = t := by rw [hj2]; exact hy
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0, Function.iterate_zero] at hj2
    exact hj2
  · rcases Nat.lt_or_ge (j + 1) p with hlt | hge
    · have hne := hdis 1 (j + 1) (by omega) hlt
      rw [Function.iterate_one] at hne
      rw [Function.iterate_succ_apply' (rhoNode1 FF) j x] at hne
      exact absurd (hx.trans hyj.symm) hne
    · have hjp : j + 1 = p := le_antisymm (by omega) hge
      have hne := hdis 0 1 (by omega) (by omega)
      rw [Function.iterate_one] at hne
      have hjp2 : (rhoNode1 FF)^[j + 1] x = x := by rw [hjp]; exact hpx
      have heqA : (rhoNode1 FF) ((rhoNode1 FF)^[j] x) = x :=
        (Function.iterate_succ_apply' (rhoNode1 FF) j x).symm.trans hjp2
      exact absurd ((hx.trans hyj.symm).trans heqA).symm hne

/-- **W1 供给件（原扇顶点闭楔扇形）**：原凸局扇在顶点 u 处的 dart `(u, ρu)`
的闭扇含全体 V 且扇角 ≤ π（`lfVertKit_p35` 两邻 + `sandwichTwoOfConvex_p35`
两点收口）。 -/
theorem wSectorAt_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : ConvexLocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {u : V3} (hu : u ∈ V) (z : V3) (hz : z ∈ V) :
    0 ≤ azim 0 u (rhoNode1 FF u) z ∧ azim 0 u (rhoNode1 FF u) z ≤ Real.pi := by
  have hlf : LocalFan V E FF := hfan.1
  obtain ⟨k1, -, -, -, k5, k6⟩ := lfVertKit_p35 hlf hEE2 hu
  have hsand := sandwichTwoOfConvex_p35 hfan k1 k5 (Ne.symm k6)
  exact ⟨(hsand.2 z hz).1, le_trans (hsand.2 z hz).2 hsand.1⟩

/-- **W1 供给件（原扇逐 dart 闭扇）**：FF 的每个 dart 处的闭扇含全体 V
且扇角 ≤ π。 -/
theorem wDartSector_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : ConvexLocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {d : V3 × V3} (hd : d ∈ FF) (z : V3) (hz : z ∈ V) :
    0 ≤ azim 0 d.1 d.2 z ∧ azim 0 d.1 d.2 z ≤ Real.pi := by
  have hlf : LocalFan V E FF := hfan.1
  have hdV := kchDartInV_p35 hlf hd
  obtain ⟨k1, -, -, -, k5, k6⟩ := lfVertKit_p35 hlf hEE2 hdV.1
  have hρ : rhoNode1 FF d.1 = d.2 := kchRhoDet_p35 hlf hEE2 hd
  rw [← hρ]
  have hsand := sandwichTwoOfConvex_p35 hfan k1 k5 (Ne.symm k6)
  exact ⟨(hsand.2 z hz).1, le_trans (hsand.2 z hz).2 hsand.1⟩

/-- 原扇 FF 的 ePrime 二邻（W1 槽体的 EE 支）：每个顶点 u 处
`EE_p3 u (ePrime_p3 E FF) = {ρu, ιu}`（两支有向 dart 分别经 `(u, ρu)`、
`(ιu, u)` 落 FF）。 -/
private theorem wEEprimeFF_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {u : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hu : u ∈ V) :
    EE_p3 u (ePrime_p3 E FF) = ({rhoNode1 FF u, ivsRhoNode1 FF u} : Set V3) := by
  obtain ⟨k1, k2, -, -, k5, -⟩ := lfVertKit_p35 hfan hEE2 hu
  have hE1 : ({u, rhoNode1 FF u} : Set V3) ∈ E := kchDartInE_p35 hfan k1
  have hE2 : ({u, ivsRhoNode1 FF u} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    exact kchDartInE_p35 hfan k2
  exact wEEprimeTwo_p35 hE1 k1 hE2 k2 (by intro z hz; rw [k5] at hz; exact hz)

set_option linter.unusedVariables false in
/-- **W1 体（原扇窗口槽的 `nwWindowBody_p35` 数据）**：c = `ιu`、
k = `V.ncard`（轨道周期）、ρ = 原轨道。 -/
private theorem w1Body_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {u : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hu : u ∈ V) (hncu : ∀ t ∈ V, t ≠ u → ¬ Collinear3 0 u t) :
    nwWindowBody_p35 V E FF (u, rhoNode1 FF u) (ivsRhoNode1 FF u) V.ncard
      (fun n => (rhoNode1 FF)^[n] u) := by
  have hlf : LocalFan V E FF := hfan.1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := lfVertKit_p35 hlf hEE2 hu
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have hu0 : u ≠ 0 := fun hc => h0V (hc ▸ hu)
  have hiterV : ∀ m : ℕ, (rhoNode1 FF)^[m] u ∈ V := kchIterInV_p35 hlf hEE2 hu
  have horb : orbitF_p3 (rhoNode1 FF) u = V := kchOrbitMapV_p35 hlf hEE2 u hu
  obtain ⟨p, hp0, hpx, hdis, himg, hcard⟩ :=
    kchOrbitCycle_p35 (f := rhoNode1 FF) (kchOrbitMapV_p35 hlf hEE2) hu
  have hb1 : ¬ Collinear3 0 u (rhoNode1 FF u) :=
    kchDartNonColl_p35 (V := V) (E := E) (FF := FF) hlf
      (d := (u, rhoNode1 FF u)) k1
  -- 周期 ≥ 2
  have h2p : 2 ≤ p := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hp0) with h1 | h2
    · rw [← h1] at hpx
      have hru : rhoNode1 FF u = u := by
        rw [show rhoNode1 FF u = (rhoNode1 FF)^[Nat.succ 0] u from rfl]
        exact hpx
      rw [hru] at hb1
      exact absurd (collinear3_pair_right (v0 := (0:V3)) (v1 := u) (x := u) rfl) hb1
    · exact h2
  -- 前像唯一：ρ^[p-1] u = ιu
  have hpre : (rhoNode1 FF)^[p - 1] u = ivsRhoNode1 FF u := by
    have h1 : rhoNode1 FF ((rhoNode1 FF)^[p - 1] u) = u := by
      rw [(Function.iterate_succ_apply' (rhoNode1 FF) (p - 1) u).symm,
        show Nat.succ (p - 1) = p from by omega, hpx]
    exact wRhoPreimEq_p35 hlf hEE2 (hiterV (p - 1)) k4 h1 k3
  have h1' : EE_p3 (u, rhoNode1 FF u).1 (ePrime_p3 E FF)
      = ({(u, rhoNode1 FF u).2, ivsRhoNode1 FF u} : Set V3) := by
    simpa using wEEprimeFF_p35 hlf hEE2 hu
  refine ⟨h1', k6, ?_, rfl, ?_, ?_, hu0, hb1, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hcard]; exact h2p
  · rw [hcard]; exact hpre
  · -- 覆盖：vPrime V FF = V
    intro z hz
    simp only [vPrime_p3, Set.mem_setOf_eq] at hz
    obtain ⟨hzV, -⟩ := hz
    have hzo : z ∈ orbitF_p3 (rhoNode1 FF) u := by rw [horb]; exact hzV
    obtain ⟨m, hm⟩ := hzo
    refine ⟨m % p, by rw [hcard]; exact Nat.mod_lt _ hp0, ?_⟩
    show (rhoNode1 FF)^[m % p] u = z
    rw [← kchPeriodMod_p35 (rhoNode1 FF) hpx m]
    exact hm
  · -- 内点非共线
    intro i h0i hik
    rw [hcard] at hik
    exact hncu ((rhoNode1 FF)^[i] u) (hiterV i)
      (fun hc => hdis 0 i h0i (by omega) hc.symm)
  · -- 内点非零
    intro i h0i hik
    exact fun hc => h0V (hc ▸ hiterV i)
  · -- 内点方位界
    intro i h0i hik
    exact wSectorAt_p35 hfan hEE2 (u := u) hu ((rhoNode1 FF)^[i] u) (hiterV i)
  · -- 逐 dart 支
    intro i hik
    have hxk := lfVertKit_p35 hlf hEE2 (hiterV i)
    have hdartFF : ((rhoNode1 FF)^[i] u, (rhoNode1 FF)^[i + 1] u) ∈ FF := by
      have h1 := hxk.1
      rw [show rhoNode1 FF ((rhoNode1 FF)^[i] u)
          = (rhoNode1 FF)^[i + 1] u from by
            rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) i u),
              Nat.succ_eq_add_one]] at h1
      exact h1
    have hncD := kchDartNonColl_p35 hlf hdartFF
    exact ⟨hncD, wDartSector_p35 hfan hEE2 hdartFF u hu⟩
  · -- 成员
    intro j hj
    simp only [vPrime_p3, Set.mem_setOf_eq]
    exact ⟨hiterV j, rhoNode1 FF ((rhoNode1 FF)^[j] u),
      (lfVertKit_p35 hlf hEE2 (hiterV j)).1⟩
  · -- 步 dart
    intro i hik
    have h1 := (lfVertKit_p35 hlf hEE2 (hiterV i)).1
    rw [show rhoNode1 FF ((rhoNode1 FF)^[i] u)
        = (rhoNode1 FF)^[i + 1] u from by
          rw [Eq.symm (Function.iterate_succ_apply' (rhoNode1 FF) i u),
            Nat.succ_eq_add_one]] at h1
    exact h1

/-- **W1 原扇窗口槽**：原凸局扇的窗口槽（`fv := FF`、`E' := E` 实例化，
类型直接对上装配前提的形状）。 -/
theorem w1OrigWindow_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {u : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hu : u ∈ V) (hncu : ∀ t ∈ V, t ≠ u → ¬ Collinear3 0 u t) :
    W4AsmWindowSlot_p35 V E FF (u, rhoNode1 FF u) :=
  nwSlotIff_p35.mpr ⟨ivsRhoNode1 FF u, V.ncard, fun n => (rhoNode1 FF)^[n] u,
    w1Body_p35 hfan hEE2 hu hncu⟩

set_option linter.unusedVariables false in
/-- **W2 原扇单调**：W1 槽体 + `nwNoWrapOfWindow_p35`（hanti ←
`ncHantiOfNotCircular_p35 hnotcirc` 对原边）⟹ hnowrap ⟹
`monoWindowNowrap_p35` ⟹ `i < j < V.ncard` 的轨道方位单调
（HOL `MONO_AZIM_AS_BTA_I` 对原扇，local_lemmas.hl:4261/:4505）。 -/
theorem w2OrigMono_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {u : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hu : u ∈ V) (hncu : ∀ t ∈ V, t ≠ u → ¬ Collinear3 0 u t)
    (hnotcirc : ¬ Circular V E)
    {i j : ℕ} (hij : i < j) (hjk : j < V.ncard) :
    azim 0 u (rhoNode1 FF u) ((rhoNode1 FF)^[i] u)
      ≤ azim 0 u (rhoNode1 FF u) ((rhoNode1 FF)^[j] u) := by
  have hlf : LocalFan V E FF := hfan.1
  obtain ⟨k1, -, -, -, -, -⟩ := lfVertKit_p35 hlf hEE2 hu
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have hu0 : (0:V3) ≠ u := fun hc => h0V (hc ▸ hu)
  have hiterV : ∀ m : ℕ, (rhoNode1 FF)^[m] u ∈ V := kchIterInV_p35 hlf hEE2 hu
  have hsub' : FF ⊆ dartsOfHyp_p3 E V := by
    intro d hd
    exact Set.mem_union_left _
      (show d ∈ ordPairs_p3 E by
        simp only [ordPairs_p3, Set.mem_setOf_eq]
        exact kchDartInE_p35 hlf hd)
  have hanti : ∀ i : ℕ, i + 1 < V.ncard →
      (-(u:V3)) ∉ affGt ({(0:V3)} : Set V3)
        ({(rhoNode1 FF)^[i] u, (rhoNode1 FF)^[i + 1] u} : Set V3) := by
    intro i hik
    have hxk := lfVertKit_p35 hlf hEE2 (hiterV i)
    have hdE : ({(rhoNode1 FF)^[i] u, (rhoNode1 FF)^[i + 1] u} : Set V3) ∈ E := by
      have he := kchDartInE_p35 hlf hxk.1
      rw [(Function.iterate_succ_apply' (rhoNode1 FF) i u).symm] at he
      exact he
    exact ncHantiOfNotCircular_p35 hnotcirc hu (Ne.symm hu0) hdE
  have hnw := nwNoWrapOfWindow_p35 (V := V) (E' := E) (fv := FF)
    (p := (u, rhoNode1 FF u)) (c := ivsRhoNode1 FF u) (k := V.ncard)
    (ρ := fun n => (rhoNode1 FF)^[n] u)
    hlf.1 hsub' k1 (w1Body_p35 hfan hEE2 hu hncu) hanti
  obtain ⟨-, -, -, hr0, -, -, hv0, hbp2, hvx, hvx0, hbnds, hdart, -, -⟩ :=
    w1Body_p35 hfan hEE2 hu hncu
  exact monoWindowNowrap_p35 V.ncard (fun n => (rhoNode1 FF)^[n] u) hr0 hv0
    hbp2 hvx hvx0 hbnds hdart hnw hij hjk

-- ===== 车道 W 交付边界（ejrcfjd-dw-W-window-w1, 2026-10-28）=====
-- 已闭（本探针 EXIT=0，公理 = 标准三）：W1 原扇窗口槽（w1Body_p35/w1OrigWindow_p35）
-- + W2 原扇轨道方位单调（w2OrigMono_p35）+ 供给件
--（wRhoPreimEq_p35/wSectorAt_p35/wDartSector_p35/wEEprimeFF_p35）。
-- 前沿（W3 切片窗口槽 w3SliceBase_p35/w3SliceDiag_p35 与 W4 装配前提件
-- w4SlotUU/WU/UW/WW_p35）见 $S/frontier_w3w4.lean 与 DELIVERY.md §前沿。

-- ===== merged block: lane HK (续144 M1i 合并, 编排者) =====
-- ===== lane HK (ejrcfjd-dw-HK-hkirpep-w1, HKIRPEP 链移植) =====

end Kepler.Text
