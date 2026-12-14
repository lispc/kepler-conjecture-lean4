/-
  Part 2/2 of `Kepler.Text.TameLp`, split verbatim from
  `Kepler/Text/TameLp.lean` @ HEAD 004237b6 (module refactor lane refactor-c1b).
  No statement, definition or proof body was edited; only file layout.  Imports Part01.
-/
import Kepler.Graphs.StaticPeel.HypermapExt
import Kepler.Text.Fan
import Kepler.Assembly.GoodListDefs
import Kepler.Text.TopologyFan
import Kepler.Text.PackingAuto2
import Kepler.Text.LocalAuto2
import Kepler.Text.LocalAuto16
import Kepler.Geom.AzimLemmas
import Kepler.Text.ConformingDefs
import Kepler.Text.ConformingAuto1
import Kepler.Text.ConformingAuto21
import Kepler.Text.ConformingAuto23
import Kepler.Text.ContraFan
import Kepler.Text.ConformingAuto6
import Kepler.Geom.LuneVolume

import Kepler.Text.TameLp.Part01

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

/-! ## 9. MQMSMAB 装配章（tame/ssreflect/MQMSMAB-compiled.hl，HOL `Mqmsmab.MQMSMAB`
= `contravening V → tame_planar_hypermap (hypermap_of_fan (V,ESTD V))`）。
Lean 折算为 `hypermapOfFanTl` 版帽石 `MQMSMAB`（§0b 重标转移已备，Assembly 侧
`mqmsmab` 消费时经 §0b congr 家族换实例）。结构五段对照（HOL 步 1-46）：
步 1-14 十二合取逐项（`contravening_lp_fan` + JGTDEBU1-8/10/11 + SZIPOAS +
BDJYFFB1 + `CRTTXAT (JGTDEBU4 contrV) (fully_surrounded_perimeter_bound …)`
收 tame_9a——本章 CRTTXAT 消费点）；步 15-20 tame_13a 权重
（`sum_tauVEF_upper_bound` + Flyspeck 常数算术 4π−20sol0 < tgt）；步 21-41
adm_1（3≤card≤6 枚举 × `ineq_tauK_tauVEF_std`×4，JEJTVGB 前提由 `hmain` 分量
直接供给）；步 42-47 adm_2（`KCBLRQC` r=0 分支）；步 48-55 adm_3（`BDJYFFB2`
+ EXTENSION 集合等换元）。上游 5 枚外部锚占位件（fully_surrounded_perimeter_bound /
sum_tauVEF_upper_bound / ineq_tauK×4）以「消费含占位前提定理」形式流动，
本节零新增占位行。 -/

/-! ### 9a. Flyspeck 常数算术种子（步 18：`Flyspeck_constants.bounds` + arith_tac）。
全树无可见的 sol0 下界件（`LocalAuto19.sol0Bounds_p19` 自身 NEEDS 双占位且
模块不在本文件可见闭包），此处以件⑤ Taylor 机自证够用的弱化版 `0.55127 < sol0`：
`arccos(1/3) ≥ 1.2309544` 经半角恒等式 + `taylor_cos_lo` 认证（0.6154772 = 半角，
六阶 Taylor 余项 ≈ 5.1e-7 ≪ 有理余量 5.2e-7 量级安全），配 `Real.pi_lt_d6`
（π < 3.141593）收 `4π − 20·sol0 < 1.541 = tgt`。 -/

/-- 半角数值种子：`0.816497 ≤ cos 0.6154772`（六阶 Taylor 下界 + 有理收口；
0.6154772 = 1.2309544 的半角）。 -/
private theorem cos_6154772_ge : (816497 / 10 ^ 6 : ℝ) ≤ Real.cos (6154772 / 10 ^ 7) := by
  have hlo := taylor_cos_lo (6154772 / 10 ^ 7) (by norm_num) (by norm_num)
  have h2 : (816497 / 10 ^ 6 : ℝ) ≤ 1 - (6154772 / 10 ^ 7 : ℝ) * (6154772 / 10 ^ 7) / 2
      + (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7)
        * (6154772 / 10 ^ 7) / 24
      - (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7)
        * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) / 720 := by
    norm_num
  exact le_trans h2 hlo

/-- 数值：`1/3 ≤ cos 1.2309544`（半角倍角恒等式 + 上条；倍角界
2·(816497/10⁶)² − 1 = 0.66666812… ≥ 1/3 余量充足）。 -/
private theorem cos_12309544_ge_third : (1 / 3 : ℝ) ≤ Real.cos (12309544 / 10 ^ 7) := by
  have hhalf := cos_6154772_ge
  have hsq : (816497 / 10 ^ 6 : ℝ) ^ 2 ≤ Real.cos (6154772 / 10 ^ 7) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf 2
  have h2t : (2 : ℝ) * (6154772 / 10 ^ 7) = 12309544 / 10 ^ 7 := by norm_num
  rw [← h2t, Real.cos_two_mul (6154772 / 10 ^ 7)]
  have hr : (1 / 3 + 1 : ℝ) ≤ 2 * (816497 / 10 ^ 6 : ℝ) ^ 2 := by norm_num
  linarith [hsq, hr]

/-- 数值：`arccos(1/3) ≥ 1.2309544`（cos antitone；1.2309544 < π 经
`Real.pi_gt_d4`）。 -/
private theorem arccos_one_third_ge_12309544 :
    (12309544 / 10 ^ 7 : ℝ) ≤ Real.arccos (1 / 3) := by
  have hc := cos_12309544_ge_third
  have hmem : 12309544 / 10 ^ 7 ≤ Real.pi := by linarith [Real.pi_gt_d4]
  rw [← Real.arccos_cos (by norm_num) hmem]
  exact Real.arccos_le_arccos hc

/-- Flyspeck 常数算术（`Flyspeck_constants.bounds` 弱化消费版）：`0.55127 < sol0`。
（HOL 原件用 `0.551285 < sol0`；0.55127 已足收口 4π−20sol0 < tgt，
诚实例化注记：下游如需 0.551285 需六阶以上 Taylor。） -/
private theorem sol0_gt_55127 : (0.55127 : ℝ) < sol0 := by
  have hA := arccos_one_third_ge_12309544
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hdef : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  linarith

/-- Flyspeck 常数算术（MQMSMAB 步 18 `Flyspeck_constants.bounds` + arith_tac 的
Lean 落地）：`4π − 20·sol0 < tgt`。 -/
theorem four_pi_sub_20_sol0_lt_tgt : 4 * Real.pi - 20 * sol0 < tgt := by
  have h1 := sol0_gt_55127
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have h3 : tgt = 1.541 := rfl
  linarith

/-! ### 9b. adm_1 / adm_2 / adm_3 三分量（步 21-55）. -/

/-- MQMSMAB 步 53-55（EXTENSION 集合等换元）：限定子集
`{f ∈ set_of_face_meeting_node H d | card f = 3}` 与
`set_of_triangles_meeting_node H d` 是同一个集合，setSum 相等。
（本引理对任意 `Hypermap α` 成立，供 `MQMSMAB_adm3` 与 Assembly 侧复用。） -/
theorem setSum_setOfTrianglesMeetingNode_eq {α : Type*} [DecidableEq α]
    (H : Hypermap α) (d : α) (w : Set α → ℝ) :
    setSum {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 3} w
      = setSum (setOfTrianglesMeetingNode H d) w := by
  have hset : {f : Set α | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 3}
      = setOfTrianglesMeetingNode H d := by
    ext F
    simp only [setOfFaceMeetingNode, setOfTrianglesMeetingNode, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨y, hy, rfl, hyn⟩, hcard⟩
      exact ⟨y, hy, rfl, hcard, hyn⟩
    · rintro ⟨y, hy, rfl, hcard, hyn⟩
      exact ⟨⟨y, hy, rfl, hyn⟩, hcard⟩
  rw [hset]


/-- MQMSMAB 步 42-47（adm_2 的 r=0 分支）：`set_of_exceptional_meeting_node`
基数为零时引 `KCBLRQC`（let-形以 defeq 断言展开消费），`0 < r` 支与 r=0
矛盾，取 `bTame` 支即得。 -/
theorem MQMSMAB_adm2 (V : Set V3) (hc : Contravening V) (hlpfan : LpFan V (ESTD V))
    (hmain : lp_main_estimate) (hineq : KcblrqcIneqDef) :
    Adm2 (hypermapOfFanTl V (ESTD V) hlpfan.1) (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro d hd hr0
  have hdc : d ∈ dartOfFan V (ESTD V) := Set.mem_union_right _ (dartsTl_mem hd)
  have hk : (0 : ℕ) < (typeOfNode (hypermapOfFanTl V (ESTD V) hlpfan.1) d).2.2 ∨
      bTame (typeOfNode (hypermapOfFanTl V (ESTD V) hlpfan.1) d).1
          (typeOfNode (hypermapOfFanTl V (ESTD V) hlpfan.1) d).2.1 ≤
        setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hlpfan.1) d)
          (fun f => tauVEF_p2 V (ESTD V) f) :=
    KCBLRQC V hc hmain hineq hlpfan.1 d hdc
  rcases hk with h0 | hge
  · exfalso
    have hproj : (typeOfNode (hypermapOfFanTl V (ESTD V) hlpfan.1) d).2.2
        = (setOfExceptionalMeetingNode
            (hypermapOfFanTl V (ESTD V) hlpfan.1) d).ncard := rfl
    omega
  · exact hge

/-- MQMSMAB 步 48-55（adm_3）：type = (5,0,1) 时引 `BDJYFFB2`（严格版
`aTame < …`），经 `setSum_setOfTrianglesMeetingNode_eq` 换元收 `≤`。 -/
theorem MQMSMAB_adm3 (V : Set V3) (hc : Contravening V) (hlpfan : LpFan V (ESTD V))
    (hmain : lp_main_estimate) (hineq : KcblrqcIneqDef) :
    Adm3 (hypermapOfFanTl V (ESTD V) hlpfan.1) (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro d hd htype
  have hdc : d ∈ dartOfFan V (ESTD V) := Set.mem_union_right _ (dartsTl_mem hd)
  have h := BDJYFFB2 V hc hmain hineq hlpfan.1 d hdc htype
  rw [← setSum_setOfTrianglesMeetingNode_eq]
  exact le_of_lt h


/-! ## 9. y-kit 定义层（lp_ineqs_proofs Fan 节 Dart/DartMore/StdDart/Nonlinear-Y
小节 + lp_ineqs_defs.hl y_fan 定义族；2026-10-23 Lane N W1）

HOL 锚点：lp_ineqs_defs.hl:16-23,34（y1..y9_fan、y4'_fan 定义）、
lp_ineqs_proofs-compiled.hl:1296-1475（Dart 节 y1/y2/y6 界 + fd_in/ifd_in）、
:1478-1509（Dart3）、:1533-1651（StdDart/Inner = std2 族）、:1654-1881（DartMore
y3/y4/y5 界）、:2184-2259（Nonlinear-Y：ys_eq/ys_eq_alt）、
INVERSE_F_FAN_PAIR_EXT_EXPLICIT（fan/hypermap_and_fan.hl:519）。

编码偏差注记：HOL y-kit 各节以 `d IN dart_of_fan (V,E)` 为节前提，再经
`dart1_eq`（FullySurrounded ⟹ dart1 = dart，lp_ineqs_proofs:1178）折算到 dart1
上使用；Lean 侧 `hypermapOfFanTl` 的 dart 集按构造即 `dart1OfFan`
（COMPONENTS_HYPERMAP_OF_FAN 偏差注记，§2），四目标 `darts_k` 消费亦在 dart1
上，故本节各件一律取 `d ∈ dart1OfFan V E` 为前提（省去 dart1_eq 折算；
`yk_dart1_eq` 单独保留 FullySurrounded 桥供 W2 的 f_surr 链使用）。
`dist` 对偶：HOL 二元组距离 `dist (v,w) = ‖v−w‖` 折算为 Lean `dist d.1 d.2`
（§7 arc kit 同约定，非 Prod 上确界度量）。-/

/-! ### 9a. y_fan 定义族（lp_ineqs_defs.hl:16-23,34 逐字镜像） -/

/-- HOL `y1_fan`（lp_ineqs_defs.hl:16）：dart 第一分量范数。 -/
noncomputable def y1Fan (d : V3 × V3) : ℝ := ‖d.1‖

/-- HOL `y2_fan`（lp_ineqs_defs.hl:17）：dart 第二分量范数。 -/
noncomputable def y2Fan (d : V3 × V3) : ℝ := ‖d.2‖

/-- HOL `y3_fan`（lp_ineqs_defs.hl:18）：`inverse f` 第一分量范数
（apex 0 烤定，同 lp_ineqs 无参形）。 -/
noncomputable def y3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  ‖(Function.invFun (fFanPairExt 0 V E) d).1‖

/-- HOL `y4_fan`（lp_ineqs_defs.hl:19）：`f d` 的二元组距离。 -/
noncomputable def y4Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2

/-- HOL `y5_fan`（lp_ineqs_defs.hl:20）：`inverse f d` 的二元组距离。 -/
noncomputable def y5Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (Function.invFun (fFanPairExt 0 V E) d).1
    (Function.invFun (fFanPairExt 0 V E) d).2

/-- HOL `y6_fan`（lp_ineqs_defs.hl:21）：dart 二元组距离。 -/
noncomputable def y6Fan (d : V3 × V3) : ℝ := dist d.1 d.2

/-- HOL `y4'_fan`（lp_ineqs_defs.hl:34）：`dist (SND x, FST (inverse f x))`。 -/
noncomputable def y4pFan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist d.2 (Function.invFun (fFanPairExt 0 V E) d).1

/-- HOL `y8_fan`（lp_ineqs_defs.hl:22）：`y5_fan (inverse f x)`。 -/
noncomputable def y8Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  y5Fan V E (Function.invFun (fFanPairExt 0 V E) d)

/-- HOL `y9_fan`（lp_ineqs_defs.hl:23）：`dist (f d)`（与 y4_fan 逐字同式，
HOL 保留双名，此处忠实镜像）。 -/
noncomputable def y9Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2

/-! ### 9b. 逆映射显式形（INVERSE_F_FAN_PAIR_EXT_EXPLICIT 折算） -/

/-- HOL `INVERSE_F_FAN_PAIR_EXT_EXPLICIT`（hypermap_and_fan.hl:519）的逐点形：
`f_fan_pair_ext` 的函数逆在 dart1 上 = `(σ_v w, v)`，在 dart1 外 = 恒等
（HOL 全函数等式 `inverse (f_fan_pair_ext (V,E)) =
res ((v,w). σ_(vec 0) v w, v) (dart1_of_fan (V,E))` 的 funext 拆开形；
Lean `Function.invFun` 即 HOL `inverse`）。 -/
theorem yk_invFunFFanPairExt_apply (hfan : FAN 0 V E) (d : V3 × V3) :
    Function.invFun (fFanPairExt 0 V E) d =
      if d ∈ dart1OfFan V E then (sigmaFan 0 V E d.1 d.2, d.1) else d := by
  have hfg : ∀ e : V3 × V3, fFanPairExt 0 V E
        (if e ∈ dart1OfFan V E then (sigmaFan 0 V E e.1 e.2, e.1) else e) = e := by
    intro e
    by_cases he : e ∈ dart1OfFan V E
    · rw [if_pos he]
      -- (σ e.1 e.2, e.1) ∈ dart1，且 f 作用其上回到 e
      have hmemV := FAN_in_setOfEdge 0 V E e.1 e.2 hfan he
      have hsoe : e.2 ∈ setOfEdge e.1 V E := hmemV.2.2.1
      have hs : sigmaFan 0 V E e.1 e.2 ∈ setOfEdge e.1 V E :=
        sigma_fan_in_setOfEdge hfan hsoe
      have hge1 : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E := by
        have h := (properties_of_setOfEdge_fan 0 V E e.1
          (sigmaFan 0 V E e.1 e.2) hfan).mpr hs
        rwa [Set.pair_comm] at h
      have hfe : fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1)
          = fFanPair 0 V E (sigmaFan 0 V E e.1 e.2, e.1) := by
        simp only [fFanPairExt]
        exact if_pos hge1
      have hinv : inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2) = e.2 := by
        have hcomp := (inverse_sigma_fan_comp hfan hsoe).1
        have hext : extensionSigmaFan 0 V E e.1 e.2 = sigmaFan 0 V E e.1 e.2 := by
          simp only [extensionSigmaFan, if_neg (not_not.mpr hsoe)]
        rw [← hext]
        exact congrFun hcomp e.2
      show fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1) = e
      rw [hfe]
      show (e.1, inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2)) = e
      rw [hinv]
    · rw [if_neg he]
      have hfe : fFanPairExt 0 V E e = e := by
        simp only [fFanPairExt, if_neg he]
      rw [hfe]
  have hgf : ∀ e : V3 × V3,
      (if fFanPairExt 0 V E e ∈ dart1OfFan V E
        then (sigmaFan 0 V E (fFanPairExt 0 V E e).1 (fFanPairExt 0 V E e).2,
          (fFanPairExt 0 V E e).1)
        else fFanPairExt 0 V E e) = e := by
    intro e
    by_cases he : e ∈ dart1OfFan V E
    · have hfe : fFanPairExt 0 V E e = (e.2, inverseSigmaFan 0 V E e.2 e.1) := by
        simp only [fFanPairExt, if_pos he]
        rfl
      have hfp : fFanPair 0 V E e = (e.2, inverseSigmaFan 0 V E e.2 e.1) := rfl
      have hf1 : (e.2, inverseSigmaFan 0 V E e.2 e.1) ∈ dart1OfFan V E := by
        rw [← hfp]
        exact fFanPair_mem_dart1 hfan he
      have hσ : sigmaFan 0 V E e.2 (inverseSigmaFan 0 V E e.2 e.1) = e.1 :=
        (inverseSigmaFan_eq hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he).2.2.2
          rfl).2
      rw [hfe, if_pos hf1]
      show (sigmaFan 0 V E e.2 (inverseSigmaFan 0 V E e.2 e.1), e.2) = e
      rw [hσ]
    · have hfe : fFanPairExt 0 V E e = e := by
        simp only [fFanPairExt, if_neg he]
      rw [hfe, if_neg he]
  have hfq : fFanPairExt 0 V E (Function.invFun (fFanPairExt 0 V E) d) = d :=
    Function.invFun_eq
      ⟨if d ∈ dart1OfFan V E then (sigmaFan 0 V E d.1 d.2, d.1) else d, hfg d⟩
  have hinj : Function.Injective (fFanPairExt 0 V E) :=
    Function.LeftInverse.injective
      (g := fun e =>
        if e ∈ dart1OfFan V E then (sigmaFan 0 V E e.1 e.2, e.1) else e)
      hgf
  apply hinj
  rw [hfq]
  exact (hfg d).symm

/-- HOL `fd_in`（lp_ineqs_proofs:1511，dart1 折算形）：dart1 在
`f_fan_pair_ext` 下封闭（Fan.lean `fFanPair_mem_dart1` 的 ext 版）。 -/
theorem yk_fd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPairExt 0 V E d ∈ dart1OfFan V E := by
  rw [show fFanPairExt 0 V E d = fFanPair 0 V E d from by
    simp only [fFanPairExt, if_pos hd]]
  exact fFanPair_mem_dart1 hfan hd

/-- HOL `ifd_in`（lp_ineqs_proofs:1518，dart1 折算形）：dart1 在函数逆下封闭
（逆在 dart1 上 = `(σ_v w, v)`，仍为 dart1）。 -/
theorem yk_ifd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := by
  rw [yk_invFunFFanPairExt_apply hfan d, if_pos hd]
  have hmemV := FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd
  have hs : sigmaFan 0 V E d.1 d.2 ∈ setOfEdge d.1 V E :=
    sigma_fan_in_setOfEdge hfan hmemV.2.2.1
  have h := (properties_of_setOfEdge_fan 0 V E d.1
    (sigmaFan 0 V E d.1 d.2) hfan).mpr hs
  rwa [Set.pair_comm] at h

/-- dart 的两个分量都在 V 中（HOL `in_dart_inV`/`PAIR_IN_DART_OF_FAN`，
dart1 折算形；fst 侧同 §2c `dartOfFan_fst_mem`）。 -/
theorem yk_in_dart_inV (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).1,
    (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.1⟩

/-! ### 9c. 支撑估计（norm_v / dart1_eq / pack_dist / in_std） -/

/-- HOL `norm_v`（lp_ineqs_proofs:1204）：V 中向量范数 ∈ [2, 2h0]。 -/
theorem yk_norm_v (hsub : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V) :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  have hmem : v ∈ ballAnnulus := hsub hv
  have hlow := two_le_norm_of_mem_ballAnnulus hmem
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball] at hmem
  have h2 : dist v 0 = ‖v‖ := by rw [dist_eq_norm, sub_zero]
  refine ⟨hlow, ?_⟩
  rw [← h2]
  exact hmem.1

/-- HOL `dart1_eq`（lp_ineqs_proofs:1178 的 FullySurrounded 形，经
add_triangle-compiled.hl:207 `fully_surrounded_dart_of_fan_eq`）：
FullySurrounded 下无孤立点。 -/
theorem yk_dart1_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    dartOfFan V E = dart1OfFan V E := by
  refine dartOfFan_eq_dart1_of_surrounded hfan (fun v hv => ?_)
  have h := SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv
    (fun d hd _ => hfs d hd)
  omega

/-- HOL `pack_dist`（lp_ineqs_proofs:1219，dart1 折算形）：dart1 对的二元组
距离 ≥ 2（packing 下界，经 `edge_ne_of_fan` + `Packing.dist_ge_two`）。 -/
theorem yk_pack_dist (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : 2 ≤ dist d.1 d.2 := by
  have hmem := FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd
  exact Packing.dist_ge_two hpack hmem.1 hmem.2.1 (edge_ne_of_fan hfan hd)

/-- HOL `in_std`（lp_ineqs_proofs:1539，dart1 折算形）：E = ESTD V 时 dart
二元组距离 ≤ 2h0（= 2.52）且 ≤ 3（`IN_ESTD` 的 dist ≤ 2h0 + 算术）。 -/
theorem yk_in_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    dist d.1 d.2 ≤ 2 * h0 ∧ dist d.1 d.2 ≤ 3 := by
  rw [hE] at hd
  obtain ⟨v, w, he, -, -, -, hle⟩ := hd
  have h23 : (2 : ℝ) * h0 ≤ 3 := by norm_num [h0]
  rcases Set.pair_eq_pair_iff.mp he with h | h
  · rw [h.1, h.2]
    exact ⟨hle, le_trans hle h23⟩
  · rw [h.1, h.2, dist_comm]
    exact ⟨hle, le_trans hle h23⟩

/-! ### 9d. y 界（Dart 节 :1421-1456 + DartMore 节 :1715-1743 +
StdDart/Inner 节 :1550-1630） -/

/-- HOL `y1_lo`（lp_ineqs_proofs:1421）。 -/
theorem y1_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y1Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).1

/-- HOL `y1_hi`（lp_ineqs_proofs:1435）。 -/
theorem y1_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y1Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).2

/-- HOL `y2_lo`（lp_ineqs_proofs:1428）。 -/
theorem y2_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y2Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).1

/-- HOL `y2_hi`（lp_ineqs_proofs:1442）。 -/
theorem y2_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y2Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).2

/-- HOL `y6_lo`（lp_ineqs_proofs:1449）。 -/
theorem y6_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y6Fan d :=
  yk_pack_dist hfan hpack hd

/-- HOL `y3_lo`（lp_ineqs_proofs:1715）：经 `ifd_in` + `in_dart_inV` +
`norm_v`。 -/
theorem y3_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y3Fan V E d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).1

/-- HOL `y3_hi`（lp_ineqs_proofs:1722）。 -/
theorem y3_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y3Fan V E d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).2

/-- HOL `y4_lo`（lp_ineqs_proofs:1729）：经 `fd_in` + `pack_dist`。 -/
theorem y4_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y4Fan V E d :=
  yk_pack_dist hfan hpack (yk_fd_in hfan hd)

/-- HOL `y5_lo`（lp_ineqs_proofs:1736）：经 `ifd_in` + `pack_dist`。 -/
theorem y5_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y5Fan V E d :=
  yk_pack_dist hfan hpack (yk_ifd_in hfan hd)

/-- HOL `y4_hi_std`（lp_ineqs_proofs:1556）：E = ESTD V 时 y4 ≤ 3。 -/
theorem y4_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_fd_in hfan hd)).2

/-- HOL `y5_hi_std`（lp_ineqs_proofs:1563）。 -/
theorem y5_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).2

/-- HOL `y6_hi_std`（lp_ineqs_proofs:1570）。 -/
theorem y6_hi_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 3 :=
  (yk_in_std hE hd).2

/-- HOL `y8_hi_std`（lp_ineqs_proofs:1578）：y8 = y5∘inv f ≤ 2h0
（`ifd_in` 两次 + `in_std`）。 -/
theorem y8_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y8Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan (yk_ifd_in hfan hd))).1

/-- HOL `y9_hi_std`（lp_ineqs_proofs:1586）：经 `fd_in` + `in_std`。 -/
theorem y9_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y9Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

/-- HOL `y4_hi_std2`（lp_ineqs_proofs:1598）。 -/
theorem y4_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

/-- HOL `y5_hi_std2`（lp_ineqs_proofs:1605）。 -/
theorem y5_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).1

/-- HOL `y6_hi_std2`（lp_ineqs_proofs:1612）。 -/
theorem y6_hi_std2 (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 2 * h0 :=
  (yk_in_std hE hd).1

/-! ### 9e. ys_eq（Nonlinear-Y 节 :2184-2259，定义层顶石） -/

/-- HOL `ys_eq`（lp_ineqs_proofs:2187，dart1 折算形）：y1..y6 在 dart
`(v, w)` 上全部显式化——核心 = `yk_invFunFFanPairExt_apply`。 -/
theorem ys_eq (hfan : FAN 0 V E) {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧
      y3Fan V E (v, w) = ‖sigmaFan 0 V E v w‖ ∧
      y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) ∧
      y5Fan V E (v, w) = dist v (sigmaFan 0 V E v w) ∧
      y6Fan (v, w) = dist v w := by
  have hinv : Function.invFun (fFanPairExt 0 V E) (v, w)
      = (sigmaFan 0 V E v w, v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hvw]
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
  · show ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
      = ‖sigmaFan 0 V E v w‖
    rw [hinv]
  · show dist (v, w).2 (Function.invFun (fFanPairExt 0 V E) (v, w)).1
      = dist w (sigmaFan 0 V E v w)
    rw [hinv]
  · show dist (Function.invFun (fFanPairExt 0 V E) (v, w)).1
      (Function.invFun (fFanPairExt 0 V E) (v, w)).2
      = dist v (sigmaFan 0 V E v w)
    rw [hinv, dist_comm]

/-- HOL `ys_eq_alt`（lp_ineqs_proofs:2241，投影形）。 -/
theorem ys_eq_alt (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y1Fan d = ‖d.1‖ ∧ y2Fan d = ‖d.2‖ ∧
      y3Fan V E d = ‖sigmaFan 0 V E d.1 d.2‖ ∧
      y4pFan V E d = dist d.2 (sigmaFan 0 V E d.1 d.2) ∧
      y5Fan V E d = dist d.1 (sigmaFan 0 V E d.1 d.2) ∧
      y6Fan d = dist d.1 d.2 := by
  obtain ⟨v, w⟩ := d
  exact ys_eq hfan hd

/-! ### 9f. y4'_eq_y4（Dart3 节 lp_ineqs_proofs:1478-1509；2026-10-23 Lane P W2）

HOL `y4'_eq_y4`（:1497）经 `f_fan_pair3`（add_triangle-compiled.hl:608）：
3 元面上 `f d = (w, σ_v w)` 使 y4'（inv f 显式形）与 y4（f 显式形）逐字相等。
证明消费 §3a' W2 kit 的 `wk_fan3`（文件序：kit 先于 §9，引用合法）。 -/

/-- HOL `y4'_eq_y4`（lp_ineqs_proofs:1497，Dart3 节）：`y4'_fan = y4_fan` 在
`d ∈ darts_k 3` 上（`f_fan_pair3` 路线）。 -/
theorem y4p_eq_y4 (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    y4pFan V E d = y4Fan V E d := by
  obtain ⟨hdarts, hcard3⟩ := hd
  obtain ⟨v, w⟩ := d
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hdarts
  obtain ⟨-, hfeq, -, -, -, -, -, -⟩ := wk_fan3 hfan hd1 hcard3
  have hp : y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    simp only [y4pFan]
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd1]
  have hq : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    have h7 : y4Fan V E (v, w)
        = dist (fFanPair 0 V E (v, w)).1 (fFanPair 0 V E (v, w)).2 := by
      simp only [y4Fan, fFanPairExt, if_pos hd1]
    rw [h7, ← faceMapTl_apply (V := V) (E := E) (hfan := hfan) hd1, hfeq]
  rw [hp, hq]

/-! ### 9g. W4·W1 墙件（Lane AA 2026-10-23）：
`Cfyxfty.AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`（CFYXFTY.hl:982-1022）

wdart/conforming 侦察（docs/scouts/conforming-wall-scout.md + WAVES.md §W1a）
钉死的唯一真墙件。简化链（勿逐字抄 HOL 的 aff_ge 分解步）：
σ := sigmaFan x V E e.1 e.2；
`aff_gt_1_3_subset_dart_leads_into_fan`（PlanarityAuto12:270，hsigma := rfl）
给 affGt {x} {σ, e.1, e.2} ⊆ dartLeadsInto x V E e.1 e.2；
`DARTSET_LEADS_INTO_FAN`（PlanarityComponent:375）换 dartsetLeadsIntoFan f；
affGt {x} {e.1, e.2} ⊆ closure(affGt {x} {σ, e.1, e.2}) 由密度胶水私件
`wk_affGt12_subset_closure_affGt13` 给出（HOL 的 CLOSURE_AFF_GT_1_3_EQ_AFF_GE_1_3
消费侧替代：不走 affGe 闭性——OPEN_DIFF_AFF_GE 只给 closure(affGt) ⊆ affGe
的"错向"包含——而是经公开件 `aff_gt_1_2`/`AFF_GT_1_3` 的显式系数形，用内点
p = (x+v+u+w)/4 的凸扰动直接构造逼近点）。
注意：闭扇步不需要 CLOSED_WEDGE（PackingAuto18:5629-5644 现为未证桩，
W1b 须另行立项）也不需要
properties_fully_surrounded / fan80 的非共面内容（fan80 仅作为上游
aff_gt_1_3_subset_dart_leads_into_fan 的假设透传）。
HOL 证明中的 ext_dart 超图同构步在 pair-dart 编码下整体消失（侦察已核），
不移植。 -/

/-- 密度胶水（W4·W1 私件）：开扇 `affGt {x} {u, w}` 含于三点开锥
`affGt {x} {v, u, w}` 的闭包。HOL CFYXFTY.hl:940
`CLOSURE_AFF_GT_1_3_EQ_AFF_GE_1_3`（closure(aff_gt) = aff_ge，需非共面）
的替代：本包含对任意点成立，只需 Disjoint（去重求和的显式系数形条件）。
构造：内点 p = (x+v+u+w)/4 ∈ affGt {x} {v,u,w}（v 侧系数 1/4 > 0），
逼近点 y' = (1-t)•y + t•p 的 u/w 侧锥系数 (1-t)·t + t/4 > 0（t ≤ 1）。 -/
private theorem wk_affGt12_subset_closure_affGt13 {x u v w : V3}
    (hdis12 : Disjoint ({x} : Set V3) ({u, w} : Set V3))
    (hdis13 : Disjoint ({x} : Set V3) ({v, u, w} : Set V3)) :
    affGt ({x} : Set V3) ({u, w} : Set V3) ⊆
      closure (affGt ({x} : Set V3) ({v, u, w} : Set V3)) := by
  intro z hz
  rw [aff_gt_1_2 hdis12] at hz
  obtain ⟨t1, t2, t3, ht2, ht3, hsum, hzeq⟩ := hz
  rw [AFF_GT_1_3 x v u w hdis13, Metric.mem_closure_iff]
  intro ε hε
  set p : V3 := (1 / 4 : ℝ) • x + (1 / 4 : ℝ) • v + (1 / 4 : ℝ) • u + (1 / 4 : ℝ) • w
    with hpdef
  have hpmem : p ∈ affGt ({x} : Set V3) ({v, u, w} : Set V3) := by
    rw [AFF_GT_1_3 x v u w hdis13, Set.mem_setOf_eq]
    exact ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num,
      by norm_num, rfl⟩
  set t : ℝ := min (1 / 2) (ε / (2 * (‖z - p‖ + 1))) with htdef
  have hN : 0 ≤ ‖z - p‖ := norm_nonneg _
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min (by norm_num) (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := by
    rw [htdef]
    exact le_trans (min_le_left _ _) (by norm_num)
  have htmin : t ≤ ε / (2 * (‖z - p‖ + 1)) := by rw [htdef]; exact min_le_right _ _
  refine ⟨(1 - t) • z + t • p, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨(1 - t) * t1 + t / 4, t / 4, (1 - t) * t2 + t / 4, (1 - t) * t3 + t / 4,
      ?_, by positivity, ?_, ?_, ?_⟩
    · have h10 : 0 ≤ 1 - t := by linarith
      have h20 : 0 ≤ (1 - t) * t2 := mul_nonneg h10 ht2.le
      linarith
    · have h10 : 0 ≤ 1 - t := by linarith
      have h30 : 0 ≤ (1 - t) * t3 := mul_nonneg h10 ht3.le
      linarith
    · linear_combination (1 - t) * hsum
    · rw [hzeq, hpdef]
      module
  · rw [dist_eq_norm]
    have hsub : z - ((1 - t) • z + t • p) = t • (z - p) := by
      rw [hzeq, hpdef]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖z - p‖ ≤ ε / (2 * (‖z - p‖ + 1)) * ‖z - p‖ :=
          mul_le_mul_of_nonneg_right htmin hN
      _ < ε := by
          have hpos : 0 < 2 * (‖z - p‖ + 1) := by linarith
          have hlt : ε / (2 * (‖z - p‖ + 1)) * ‖z - p‖
              < ε / (2 * (‖z - p‖ + 1)) * (‖z - p‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε hpos)
          have heq : ε / (2 * (‖z - p‖ + 1)) * (‖z - p‖ + 1) = ε / 2 := by
            field_simp
          linarith [hlt, half_lt_self hε]

/-- HOL CFYXFTY.hl:982 `Cfyxfty.AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`：
FAN + 邻数 > 1 + fan80 + f 为 hypermap_of_fan 的面 + e ∈ f，则
`affGt {x} {e.1, e.2} ⊆ closure (dartsetLeadsIntoFan x V E f)`。
W4·W1 主件（Lane AA 2026-10-23）；证明链见 §9g 头注。
面成员取边技巧照抄
PlanarityComponent.dartset_leads_into_is_topological_component_yfan
（faceSet → darts = dart1OfFan → {e.1, e.2} ∈ E）。
实例注记：本模块闭包内 dartDecEq2 抢占 Hypermap 投影的实例合成
（§0a 陷阱），投影一律 `@`-显式钉 instProd 味（与 DARTSET_LEADS_INTO_FAN
陈述的 PlanarityComponent 烤定味一致）。 -/
theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN
    (x : V3) (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hf : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) (he : e ∈ f) :
    affGt ({x} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan x V E f) := by
  have hdarts : (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E := by
    change (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) = dart1OfFan V E
    exact (finite_dart1_fan hfan).coe_toFinset
  have he_darts : e ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) := by
    have heU : e ∈ ⋃₀ @Hypermap.faceSet (V3 × V3)
        (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan) :=
      Set.mem_sUnion.mpr ⟨f, hf, he⟩
    have hsu := sUnion_setOfOrbits
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan))
    change e ∈ (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3))
    rw [hsu]
    simpa [Hypermap.faceSet] using heU
  have he_dart1 : e ∈ dart1OfFan V E := by rw [← hdarts]; exact he_darts
  have hvw : ({e.1, e.2} : Set V3) ∈ E := by simpa [dart1OfFan] using he_dart1
  have he2S : e.2 ∈ setOfEdge e.1 V E :=
    (properties_of_setOfEdge_fan x V E e.1 e.2 hfan).mp hvw
  have hσS : sigmaFan x V E e.1 e.2 ∈ setOfEdge e.1 V E :=
    sigma_fan_in_setOfEdge hfan he2S
  have huv' : ({e.1, sigmaFan x V E e.1 e.2} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan x V E e.1 (sigmaFan x V E e.1 e.2) hfan).mpr hσS
  have hpair : ({e.1, sigmaFan x V E e.1 e.2} : Set V3)
      = ({sigmaFan x V E e.1 e.2, e.1} : Set V3) := by
    ext a; simp; tauto
  have huv : ({sigmaFan x V E e.1 e.2, e.1} : Set V3) ∈ E := by rwa [hpair] at huv'
  have hnc : ¬ Collinear3 x e.1 e.2 := fan_not_collinear hfan hvw
  have hxe1 : x ≠ e.1 :=
    fun heq => hnc (collinear3_of_eq (v := x) (w := e.1) (w1 := e.2) heq.symm)
  have hxe2 : x ≠ e.2 :=
    fun heq => hnc (collinear3_pair_left (v0 := x) (v1 := e.1) heq.symm)
  have hncσ : ¬ Collinear3 x (sigmaFan x V E e.1 e.2) e.1 := fan_not_collinear hfan huv
  have hxσ : x ≠ sigmaFan x V E e.1 e.2 :=
    fun heq => hncσ (collinear3_of_eq (v := x) (w := sigmaFan x V E e.1 e.2)
      (w1 := e.1) heq.symm)
  have hdis12 : Disjoint ({x} : Set V3) ({e.1, e.2} : Set V3) := by
    rw [Set.disjoint_left]
    intro a ha hb
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with h | h
    · exact hxe1 h
    · exact hxe2 h
  have hdis13 : Disjoint ({x} : Set V3)
      ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3) := by
    rw [Set.disjoint_left]
    intro a ha hb
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with h | h | h
    · exact hxσ h
    · exact hxe1 h
    · exact hxe2 h
  calc affGt ({x} : Set V3) ({e.1, e.2} : Set V3)
      ⊆ closure (affGt ({x} : Set V3)
          ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3)) :=
        wk_affGt12_subset_closure_affGt13 hdis12 hdis13
    _ ⊆ closure (dartLeadsInto x V E e.1 e.2) :=
        closure_mono (aff_gt_1_3_subset_dart_leads_into_fan x V E
          (sigmaFan x V E e.1 e.2) e.1 e.2 hfan huv hvw rfl hcard hfan80)
    _ = closure (dartsetLeadsIntoFan x V E f) := by
        rw [DARTSET_LEADS_INTO_FAN hfan hcard hfan80 hf e he]

/-- W4·W1 主件的 Tl 接口版：面成员改走 `hypermapOfFanTl` 的 faceSet
（TameLp 章 `faceSetOfFan` 惯例，dartDecEq2 味）。faceSet 作为集合经
§0b 字段级 rfl 桥对实例参数不敏感（setOfOrbits 的数据不含实例）。 -/
theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl
    (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN 0 V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 0 V E)
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) (he : e ∈ f) :
    affGt ({0} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan 0 V E f) := by
  have hfs : (hypermapOfFanTl V E hfan).faceSet =
      @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan) := by
    unfold Hypermap.faceSet
    rw [dartsTl_eq, faceMapTl_eq]
  refine AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN 0 V E f e hfan hcard hfan80
    (hfs ▸ hf) he


/-! ### 9h. W4·W2 前段（Lane AD 2026-10-24）：face-reversal 轨道簿记件 +
LocalFan (vPrime, ePrime, f) 构造 checkpoint 件（全 private、零消费者、零新增禁词桩）。

**语义勘误（对 AA 修正指认的字面陈述）**：任务书/AA §5.3 的
`(v,w) ∈ f → (w,v) ∈ f`（f = hypermapOfFan 的 faceSet 成员，全扇面轨道）
**为假**——全扇面轨道单向（每条无向边的两个 dart 分属相邻两面；三角扇
V={v0,v1,v2}、E=三条边的实例可直接复核：faceMap 轨道 = 3 个正向 dart，
不含反向）。HOL 锚（LVDUCXU.hl DIH_K_HYP_E_PRIME:2088 /
FF_DISJOINT_ITS_IMAGE_CARD_EQ:1423）实证 W2c 真正需要的簿记 = 本块的
**轨道交错件**：nodeMap '' f = edgeMap '' f（= 轨道反向 = reverse f；
comp_eq_one 经 nodeMap_mul_faceMap（Hypermap.lean:836 现成）+ edgeMap 对合）、
面轨道两端 ∈ vPrime（"w 侧成员"内容 = faceMap 轨道闭包，非 reversal）、
FAN 继承。字面 reversal 陈述按纪律不落（疑似假陈述，记录于交付报告）。

命名：yk2_*（§9 的 yk_* 系列的 W5 续编，全 private）。 -/
/-! #### 9h.0 apply 副本（AzimBridge.lean:213-239 private workhorses 自带；
dot 投影/引理应用一律 @-钉定 instProd 实例，见 AA §5.4 踩雷实录）。 -/

variable {V : Set V3} {E : Set (Set V3)} {x : V3}

/-! ### apply 副本（AzimBridge:213-239 private workhorses，TameLp 侧自带） -/

private theorem yk2_darts_coe (hfan : FAN x V E) :
    (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E :=
  (finite_dart1_fan hfan).coe_toFinset

private theorem yk2_mem_darts_iff (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) ↔ d ∈ dart1OfFan V E := by
  constructor
  · intro hmem
    have h2 : d ∈ (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) := Finset.mem_coe.mpr hmem
    rw [yk2_darts_coe hfan] at h2
    exact h2
  · intro hmem
    have h2 : d ∈ (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) := by
      rw [yk2_darts_coe hfan]
      exact hmem
    exact Finset.mem_coe.mp h2

private theorem yk2_apply_nodeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then nFanPair x V E d else d := by
  show (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan)) d = _
  unfold hypermapOfFan extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(finite_dart1_fan hfan).coe_toFinset]

private theorem yk2_apply_faceMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  show (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan)) d = _
  unfold hypermapOfFan extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(finite_dart1_fan hfan).coe_toFinset]

private theorem yk2_apply_edgeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then eFanPair V E d else d := by
  show (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan)) d = _
  unfold hypermapOfFan extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(finite_dart1_fan hfan).coe_toFinset]

/-! ### dart1 交换封闭 + edgeMap 对合 -/

private theorem yk2_mem_dart1_pair_comm {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (d.2, d.1) ∈ dart1OfFan V E := by
  have hE : ({d.1, d.2} : Set V3) ∈ E := hd
  have hswap : ({d.2, d.1} : Set V3) = ({d.1, d.2} : Set V3) := by
    ext a; simp; tauto
  show ({d.2, d.1} : Set V3) ∈ E
  rw [hswap]
  exact hE

private theorem yk2_edgeMap_involutive (hfan : FAN x V E) :
    @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan)
      * @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan) = 1 := by
  refine Equiv.Perm.ext fun d => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hd : d ∈ dart1OfFan V E
  · have he : (d.2, d.1) ∈ dart1OfFan V E := yk2_mem_dart1_pair_comm hd
    rw [yk2_apply_edgeMap hfan d, if_pos hd,
      show (eFanPair V E d : V3 × V3) = (d.2, d.1) from rfl,
      yk2_apply_edgeMap hfan (d.2, d.1), if_pos he]
    rfl
  · rw [yk2_apply_edgeMap hfan d, if_neg hd,
      yk2_apply_edgeMap hfan d, if_neg hd]

/-! ### 一般交错恒等式（comp_eq_one 路线，任意 Hypermap + edgeMap 对合） -/

/-- 一般交错主恒等式：edgeMap 对合下 `edgeMap = nodeMap * faceMap`
（nodeMap * faceMap = edgeMap⁻¹ + 对合消逆）。 -/
private theorem yk2_gen_interleave_fw {α : Type*} [DecidableEq α] (H : Hypermap α)
    (hinvo : H.edgeMap * H.edgeMap = 1) :
    H.edgeMap = H.nodeMap * H.faceMap := by
  have h1 := Hypermap.nodeMap_mul_faceMap H
  have hinv : H.edgeMap⁻¹ = H.edgeMap := by
    have hh : H.edgeMap⁻¹ * (H.edgeMap * H.edgeMap) = H.edgeMap⁻¹ * 1 := by rw [hinvo]
    rw [inv_mul_cancel_left, mul_one] at hh
    exact hh.symm
  rw [hinv] at h1
  exact h1.symm

/-- 一般对称交错恒等式：`nodeMap = edgeMap * faceMap⁻¹`（fw + 群消去）。 -/
private theorem yk2_gen_interleave_bw {α : Type*} [DecidableEq α] (H : Hypermap α)
    (hinvo : H.edgeMap * H.edgeMap = 1) :
    H.nodeMap = H.edgeMap * H.faceMap⁻¹ := by
  rw [yk2_gen_interleave_fw H hinvo, mul_inv_cancel_right]

/-! ### 探针 2：轨道闭包 + 像交换 + vPrime/ePrime 簿记 -/

/-- 面轨道缩写（@-钉定实例；b = 基 dart）。 -/
private noncomputable def yk2_faceOrbit (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (b : V3 × V3) : Set (V3 × V3) :=
  orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan)) b

private theorem yk2_faceOrbit_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d ∈ yk2_faceOrbit x V E hfan b := by
  obtain ⟨n, hn⟩ := hd
  refine ⟨n + 1, ?_⟩
  rw [pow_succ', Equiv.Perm.mul_apply, hn]

private theorem yk2_faceOrbit_symm_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ yk2_faceOrbit x V E hfan b := by
  have hperm : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := hperm.exists_pow_eq_inv
  have hjs : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm
      = @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) ^ j := hj
  refine ⟨j + k, ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply, hk, hjs]

/-! ### 探针 2b：像交换 + 两端簿记 -/

/-- 面轨道 ⊆ dart1（face_subset_darts + coe 桥）。 -/
private theorem yk2_faceOrbit_subset_dart1 (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) : yk2_faceOrbit x V E hfan b ⊆ dart1OfFan V E := by
  intro d hd
  have hx' : b ∈ @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) := (yk2_mem_darts_iff hfan b).mpr hb
  have hsub := @Hypermap.face_subset_darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
    b (hypermapOfFan x V E hfan) hx'
  exact (yk2_mem_darts_iff hfan d).mp (Finset.mem_coe.mp (hsub hd))

/-- 交错点式（节点侧）：`nodeMap d = edgeMap (faceMap⁻¹ d)`。 -/
private theorem yk2_node_apply_eq_edge_faceInv_apply (hfan : FAN x V E) (d : V3 × V3) :
    @Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d
      = @Hypermap.edgeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan)
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan)).symm d) := by
  have h := @yk2_gen_interleave_bw (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan) (yk2_edgeMap_involutive hfan)
  rw [h]
  rfl

/-- 交错点式（边侧）：`edgeMap d = nodeMap (faceMap d)`。 -/
private theorem yk2_edge_apply_eq_node_face_apply (hfan : FAN x V E) (d : V3 × V3) :
    @Hypermap.edgeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d
      = @Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan)
        (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan) d) := by
  have h := @yk2_gen_interleave_fw (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan) (yk2_edgeMap_involutive hfan)
  rw [h]
  rfl

/-- **轨道交错件（face-reversal 真形式）**：面轨道的 nodeMap 像 = edgeMap 像。
即轨道 f 上 `(v,w) ↦ (w,v)` 的像 = n(f)——轨道级 reversal 的正确形状。 -/
private theorem yk2_face_node_image_eq_edge_image (hfan : FAN x V E) (b : V3 × V3) :
    (fun d => @Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d) '' yk2_faceOrbit x V E hfan b
      = (fun d => @Hypermap.edgeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d) '' yk2_faceOrbit x V E hfan b := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun d hd => ?_)
    (Set.image_subset_iff.2 fun d hd => ?_)
  · exact ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d, yk2_faceOrbit_symm_closure hfan hd,
      (yk2_node_apply_eq_edge_faceInv_apply hfan d).symm⟩
  · exact ⟨@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d, yk2_faceOrbit_closure hfan hd,
      (yk2_edge_apply_eq_node_face_apply hfan d).symm⟩

/-! ### 探针 2c：vPrime/ePrime 两端簿记 + FAN 继承 + setOfEdge 刻画 -/

/-- dart 两端 ∈ V（FAN_in_setOfEdge 折算）。 -/
private theorem yk2_dart_fst_snd_mem_V (hfan : FAN x V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge x V E d.1 d.2 hfan hd).1,
    (FAN_in_setOfEdge x V E d.1 d.2 hfan hd).2.1⟩

/-- 面轨道 dart 的第一端 ∈ vPrime（w 侧见证 = dart 本身）。 -/
private theorem yk2_face_fst_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.1 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) := by
  refine ⟨(yk2_dart_fst_snd_mem_V hfan
    (yk2_faceOrbit_subset_dart1 hfan b hb hd)).1, ⟨d.2, hd⟩⟩

/-- 面轨道 dart 的第二端 ∈ vPrime（w 侧见证 = faceMap 的像；
这就是 AA 所指"w 侧成员"簿记：内容 = faceMap 轨道闭包，非 reversal）。 -/
private theorem yk2_face_snd_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.2 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) := by
  have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
  refine ⟨(yk2_dart_fst_snd_mem_V hfan hd1).2, ?_⟩
  refine ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan) d).2, ?_⟩
  have hfc : @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d = (d.2, inverseSigmaFan x V E d.2 d.1) := by
    rw [yk2_apply_faceMap hfan d, if_pos hd1]
    rfl
  rw [hfc]
  show (d.2, inverseSigmaFan x V E d.2 d.1) ∈ yk2_faceOrbit x V E hfan b
  exact hfc ▸ yk2_faceOrbit_closure hfan hd

/-- 面轨道 dart 的底边 ∈ ePrime。 -/
private theorem yk2_face_dart_mem_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    ({d.1, d.2} : Set V3) ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b) := by
  refine ⟨d.1, d.2, rfl, ?_, hd⟩
  exact yk2_faceOrbit_subset_dart1 hfan b hb hd

/-- fan7 大集成员转移（并集形）：ePrime ∪ singletons(vPrime) ⊆ E ∪ singletons(V)。 -/
private theorem yk2_mem_E_singletons_transfer (hfan : FAN x V E) {f : Set (V3 × V3)}
    {e : Set V3} (he : e ∈ ePrime_p2 E f ∪ {s | ∃ v ∈ vPrime_p2 V f, s = {v}}) :
    e ∈ E ∪ {s | ∃ v ∈ V, s = {v}} := by
  rcases (Set.mem_union _ _ _).mp he with h | h
  · rcases Set.mem_setOf_eq.mp h with ⟨v, w, heq, hEe, -⟩
    exact Set.mem_union_left _ (by rw [heq]; exact hEe)
  · obtain ⟨v, hv, rfl⟩ := h
    exact Set.mem_union_right _ (Set.mem_setOf_eq.mpr ⟨v, hv.1, rfl⟩)

/-- **FAN x (vPrime, ePrime) 继承**（HOL IMP_FAN_V_PRIME_E_PRIME 的 Lean 折算，
checkpoint 1 capstone）。 -/
private theorem yk2_FAN_vPrime_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    FAN x (vPrime_p2 V f) (ePrime_p2 E f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ⋃₀ ePrime ⊆ vPrime：每条 ePrime 边 = {v,w}，(v,w) ∈ f，两端经轨道簿记入 vPrime
    rw [hf]
    intro e he
    rcases Set.mem_sUnion.mp he with ⟨t, ht, het⟩
    rcases Set.mem_setOf_eq.mp ht with ⟨v, w, heq, hEe, hvwf⟩
    have hd1 : (v, w) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hvwf
    have hV := yk2_dart_fst_snd_mem_V hfan hd1
    have hfc : @Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
        (hypermapOfFan x V E hfan) (v, w)
        = (w, inverseSigmaFan x V E w v) := by
      rw [yk2_apply_faceMap hfan (v, w), if_pos hd1]
      rfl
    rw [heq] at het
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at het
    rcases het with hev | hew
    · rw [hev]
      exact ⟨hV.1, ⟨w, hvwf⟩⟩
    · rw [hew]
      refine ⟨hV.2, ⟨(@Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
        (hypermapOfFan x V E hfan) (v, w)).2, ?_⟩⟩
      rw [hfc]
      exact hfc ▸ yk2_faceOrbit_closure hfan hvwf
  · -- Graph ePrime：边作为集合从 Graph E 直传
    intro e he
    rcases Set.mem_setOf_eq.mp he with ⟨v, w, heq, hEe, -⟩
    subst heq
    obtain ⟨hfin, hcard⟩ := hfan.2.1 {v, w} hEe
    exact ⟨hfin, hcard⟩
  · -- fan1：有限（vPrime ⊆ V）非空（b.1 ∈ vPrime）
    refine ⟨Set.Finite.subset hfan.2.2.1.1 (fun v hv => hv.1), ?_⟩
    rw [hf]
    refine Set.nonempty_iff_ne_empty.mp ?_
    refine ⟨b.1, ?_⟩
    have hb_orb : b ∈ yk2_faceOrbit x V E hfan b := mem_orbitMap_self _ _
    refine ⟨(yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb hb_orb)).1, ⟨b.2, ?_⟩⟩
    show b ∈ yk2_faceOrbit x V E hfan b
    exact hb_orb
  · -- fan2：vPrime ⊆ V 且 x ∉ V
    intro h0
    exact hfan.2.2.2.1 h0.1
  · -- fan6：边从 E 直传
    intro e he
    rcases Set.mem_setOf_eq.mp he with ⟨v, w, heq, hEe, -⟩
    rw [heq]
    exact hfan.2.2.2.2.1 {v, w} hEe
  · -- fan7：大集含入后从原 fan7 直传（结论不含 V/E）
    intro e1 he1 e2 he2
    exact hfan.2.2.2.2.2 e1 (yk2_mem_E_singletons_transfer hfan he1)
      e2 (yk2_mem_E_singletons_transfer hfan he2)


/-! #### 9h.1 setOfEdge 刻画 + 抽象轨道外延 + 受限 dartset 分解
（checkpoint 2 的无几何骨架；σ′ 一致的几何残差见下方 NEEDS 施工图）。 -/

/-- **受限扇 setOfEdge 刻画**：vPrime/ePrime 的邻居集 = {u | u ∈ V ∧
((v,u) ∈ f ∨ (u,v) ∈ f)}。⊆ 侧零轨道假设；⊇ 用 faceMap 轨道闭包
（AA "w 侧成员"的真内容）。 -/
private theorem yk2_setOfEdge_ePrime_eq (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (v : V3) :
    setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      = {u | u ∈ V ∧ ((v, u) ∈ f ∨ (u, v) ∈ f)} := by
  rw [hf]
  ext u
  simp only [setOfEdge, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hep, hvp⟩
    rcases Set.mem_setOf_eq.mp hep with ⟨a, c, heq, hEe, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨hvp.1, Or.inl ?_⟩
      rw [h1, h2]
      exact hac
    · refine ⟨hvp.1, Or.inr ?_⟩
      rw [h1, h2]
      exact hac
  · rintro ⟨huV, hd | hd⟩
    · have hd1 : (v, u) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
      exact ⟨Set.mem_setOf_eq.mpr ⟨v, u, rfl, hd1, hd⟩,
        yk2_face_snd_mem_vPrime hfan b hb hd⟩
    · have hd1 : (u, v) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
      refine ⟨Set.mem_setOf_eq.mpr ⟨u, v, ?_, hd1, hd⟩,
        yk2_face_fst_mem_vPrime hfan b hb hd⟩
      ext a; simp; tauto

/-- 抽象轨道入闭：fc′ 把 f 映入 f 且 b ∈ f 时，fc′-幂轨道留在 f。 -/
private theorem yk2_orbit_subset_of_closed {α : Type*} [DecidableEq α]
    {fc' : Equiv.Perm α} {f : Set α} {b : α} (hb : b ∈ f)
    (hclosed : ∀ d ∈ f, fc' d ∈ f) : ∀ n : ℕ, (fc' ^ n) b ∈ f := by
  intro n
  induction n with
  | zero => simpa using hb
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hclosed _ ih

/-- 抽象幂一致：fc-轨道 f 上逐点一致则幂迭代逐点一致。 -/
private theorem yk2_pow_agree {α : Type*} [DecidableEq α] {fc fc' : Equiv.Perm α}
    {f : Set α} {b : α} (hbf : orbitMap fc b = f)
    (hagree : ∀ d ∈ f, fc' d = fc d) : ∀ n : ℕ, (fc' ^ n) b = (fc ^ n) b := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have hmem : (fc ^ m) b ∈ f := by rw [← hbf]; exact pow_apply_mem_orbitMap fc m b
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    exact hagree _ hmem

/-- 抽象轨道外延：fc-轨道 f 上 fc′ 与 fc 逐点一致且把 f 映入 f 时，
基点 b 的 fc′-轨道 = f（LOCALIZE_PRESERVE_FACE 的无几何骨架）。 -/
private theorem yk2_orbit_ext_of_agree {α : Type*} [DecidableEq α] {fc fc' : Equiv.Perm α}
    {f : Set α} {b : α} (hbf : orbitMap fc b = f) (hb : b ∈ f)
    (hagree : ∀ d ∈ f, fc' d = fc d) (hclosed : ∀ d ∈ f, fc' d ∈ f) :
    orbitMap fc' b = f := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨n, hn⟩ := hy
    rw [← hn]
    exact yk2_orbit_subset_of_closed hb hclosed n
  · intro y hy
    rw [← hbf] at hy
    obtain ⟨n, hn⟩ := hy
    rw [← hn, ← yk2_pow_agree hbf hagree n]
    exact pow_apply_mem_orbitMap fc' n b

/-- **受限 dartset 分解**：dart1OfFan (vPrime, ePrime) = f ∪ reverse f
（Dih2k 的 card = 2·K 内容的集合层前置；分解本身零单射性/相异性假设）。 -/
private theorem yk2_dart1_ePrime_eq_union_swap (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      = f ∪ (fun d => (d.2, d.1)) '' f := by
  rw [hf]
  ext d
  simp only [dart1OfFan, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  constructor
  · intro hd
    obtain ⟨a, c, heq, hEe, hac⟩ := Set.mem_setOf_eq.mp hd
    rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hda : d = (a, c) := by
        apply Prod.ext
        · exact h1
        · exact h2
      rw [hda]
      exact Or.inl hac
    · have hda : d = (c, a) := by
        apply Prod.ext
        · exact h1
        · exact h2
      refine Or.inr ⟨(a, c), hac, ?_⟩
      rw [hda]
  · rintro (hd | ⟨d', hd', hd_eq⟩)
    · have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
      exact Set.mem_setOf_eq.mpr ⟨d.1, d.2, rfl, hd1, hd⟩
    · obtain ⟨a, c, heq, hEe, hac⟩ := Set.mem_setOf_eq.mp
        (yk2_face_dart_mem_ePrime hfan b hb hd' : ({d'.1, d'.2} : Set V3)
          ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b))
      refine Set.mem_setOf_eq.mpr ⟨a, c, ?_, hEe, hac⟩
      rw [← hd_eq]
      rw [show ({(d'.2, d'.1).1, (d'.2, d'.1).2} : Set V3)
          = ({d'.1, d'.2} : Set V3) from by ext a; simp; tauto]
      exact heq

/-! **NEEDS（checkpoint 2 几何残差，W6 施工图，2026-10-24 Lane AD 勘察）**：
`FF = orbitMap (hypermapOfFan 0 vPrime ePrime hfan′).faceMap b`（= f，
HOL LOCALIZE_PRESERVE_FACE，LVDUCXU.hl:460）在本框架下已归约为
`yk2_orbit_ext_of_agree`（本块已证）的三个前提：
① `hbf : orbitMap H.faceMap b = f`——定义性（f 即该轨道）；
② `hagree : ∀ d ∈ f, H′.faceMap d = H.faceMap d`——唯一几何残差。d = (v,w) ∈ f
   时两侧 = (w, σ′_w⁻¹ v) vs (w, σ_w⁻¹ v)，经 `yk2_setOfEdge_ePrime_eq`（已证）
   + `permutes_sigma_fan`（Fan.lean:654）+ 2 元集 σ′ 交换性归约为
   **|setOfEdge w vPrime ePrime| = 2**，即 f 在 w 处恰两条面边
   （面圈顶点两两相异，W2a 内容；HOL 经 simple_hypermap 消解：
   RNSYJXM-compiled.hl 的 fully_surrounded_simple_hypermap =
   Hypermap_iso.fan_hypermaps_iso + Conforming.SRPRNPL，全树未移植）；
③ `hclosed : ∀ d ∈ f, H′.faceMap d ∈ f`——随 ②（σ′ 一致 + H.faceMap 轨道闭包）。
Dih2k checkpoint 3 前置另见 `yk2_dart1_ePrime_eq_union_swap`（已证；
card = 2·K 还需 f ∩ reverse f = ∅ 与 HasOrders，同依赖 ② 的单圈性）。 -/

-- §9h.1 NEEDS 处置（Lane AG 2026-10-23，ykit7）：下方 §9h.2 已消除 ②（σ′ 一致）。
-- 路线勘误：② 不走 simple_hypermap（|N′(w)| = 2 / 面圈顶点两两相异不必先行），
-- 直接复刻 HOL IN_FF_FACE_MAP_IDE（LVDUCXU.hl:191-459）核心：H.faceMap d = (c,t)
-- ∈ f（轨道闭包）把 t 压进受限邻集，SIGMA_FAN 极小性嵌套互夹 + azim 唯一性
-- 给 σ′_c t = σ_c t。simple_hypermap 路线在 HOL 原文也只服务其后的
-- 2 < CARD FF（local_fan/Dih2k）合取，属 checkpoint 3。

/-! #### 9h.2 checkpoint 2 残差消除（Lane AG 2026-10-24）：σ′ 一致 + 受限面轨道

§9h.1 抽象骨架（`yk2_orbit_ext_of_agree`）的几何前提在此闭合：
`yk7_hagree`（H′.faceMap 与 H.faceMap 在面轨道 f 上逐点一致）与
`yk7_FF_eq_faceOrbit`（受限扇超图的 faceMap-轨道 = 全扇面轨道，
HOL LOCALIZE_PRESERVE_FACE，LVDUCXU.hl:460 第一合取）。

新件全 private、yk7_* 前缀、零消费者（除块内）。禁词自查：
本块不含任何被禁构造（全部定理自身完全证明）。 -/

/-! ### 抽屉原理（Fan.lean private finite_surjOf_inj 的 TameLp 副本，V3 具体化） -/

private theorem yk7_finite_surjOf_inj {f : V3 → V3} {S : Set V3} (hfin : S.Finite)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    ∀ b ∈ S, ∃ a ∈ S, f a = b := by
  have hinj' : Set.InjOn f S := fun a ha b hb hab => hinj a ha b hb hab
  have hcard : (f '' S).ncard = S.ncard := hinj'.ncard_image
  have hle : f '' S ⊆ S := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := hy
    exact hmaps a ha
  intro b hb
  by_contra hnb
  have hsub2 : f '' S ⊆ S \ {b} := by
    intro y hy
    refine ⟨hle hy, ?_⟩
    intro hyb
    rw [Set.mem_singleton_iff] at hyb
    obtain ⟨a, haS, hay⟩ := (Set.mem_image f S y).mp hy
    rw [hyb] at hay
    exact hnb ⟨a, haS, hay⟩
  have hpsub : S \ {b} ⊂ S := by
    refine ⟨fun y hy => hy.1, ?_⟩
    intro heq
    have hmem : b ∈ S \ {b} := heq hb
    exact absurd hmem.2 (by simp)
  have h2 : (S \ {b}).ncard < S.ncard := Set.ncard_lt_ncard hpsub hfin
  have hfin2 : (S \ {b}).Finite := hfin.subset (fun y hy => hy.1)
  have h3 : (f '' S).ncard ≤ (S \ {b}).ncard := Set.ncard_le_ncard hsub2 hfin2
  omega

/-! ### invFun 刻画（extensionSigmaFan 型置换：S 内单射、S 外恒等） -/

/-- f 把 S 映入 S、S 上单射、S 外恒等，且 x ∈ S、y ∈ S、f x = y 时
`Function.invFun f y = x`（y 的唯一 S 内前驱就是 invFun 的值）。 -/
private theorem yk7_invFun_eq_of_apply {f : V3 → V3} {S : Set V3}
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hout : ∀ a ∉ S, f a = a) {x y : V3} (hx : x ∈ S) (hy : y ∈ S)
    (hfx : f x = y) : Function.invFun f y = x := by
  have hfx' : f (Function.invFun f y) = y := Function.invFun_eq ⟨x, hfx⟩
  have hmem : Function.invFun f y ∈ S := by
    by_contra hcon
    rw [hout (Function.invFun f y) hcon] at hfx'
    apply hcon
    rw [hfx']
    exact hy
  exact hinj _ hmem x hx (hfx'.trans hfx.symm)

/-! ### 嵌套邻集 σ 一致（HOL IN_FF_FACE_MAP_IDE 尾段 IDENTIFY_AZIM_CYCLE 步） -/

/-- 嵌套邻集的 σ 一致：受限扇 w-邻集 ⊆ 全扇 w-邻集，u 在受限邻集中，
且全扇 σ_full(w) u 也落在受限邻集中，则两 σ 在 u 处取值相同。
（两邻集皆非单点时 SIGMA_FAN 极小性互夹 + `unique_azim_point_fan`；
单点情形按 sigmaFan 定义直接折叠。） -/
private theorem yk7_sigma_agree {V' : Set V3} {E' : Set (Set V3)} {w u : V3}
    (hfan : FAN x V E) (hfan' : FAN x V' E')
    (hsub : ∀ p : V3, p ∈ setOfEdge w V' E' → p ∈ setOfEdge w V E)
    (hu : u ∈ setOfEdge w V' E')
    (hσ : sigmaFan x V E w u ∈ setOfEdge w V' E') :
    sigmaFan x V E w u = sigmaFan x V' E' w u := by
  by_cases hSfull : setOfEdge w V E = {u}
  · -- 全扇邻集单点：两 σ 皆 = u
    have hσu : sigmaFan x V E w u = u := by rw [sigmaFan, if_pos hSfull]
    have huin : u ∈ setOfEdge w V' E' := by rw [← hσu]; exact hσ
    have hSrst : setOfEdge w V' E' = {u} := by
      apply Set.ext
      intro a
      constructor
      · intro ha
        have ha' : a ∈ setOfEdge w V E := hsub a ha
        rw [hSfull] at ha'
        simpa using ha'
      · intro ha
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
        exact huin
    rw [hσu, sigmaFan, if_pos hSrst]
  · -- 全扇邻集非单点：极小性互夹 + azim 唯一性
    obtain ⟨hσS, hσne, hσmin⟩ := SIGMA_FAN hSfull hfan (hsub u hu)
    by_cases hSrst : setOfEdge w V' E' = {u}
    · -- 受限邻集单点：σ_full u ∈ S_rst = {u} 与 σ_full ≠ u 矛盾
      exfalso
      have hmem : sigmaFan x V E w u = u := by
        have h1 : sigmaFan x V E w u ∈ ({u} : Set V3) := hSrst ▸ hσ
        simpa using h1
      exact hσne hmem
    · obtain ⟨hσS', hσne', hσmin'⟩ := SIGMA_FAN hSrst hfan' hu
      have hwu : {w, u} ∈ E :=
        (properties_of_setOfEdge_fan x V E w u hfan).mpr (hsub u hu)
      have hfullE : {w, sigmaFan x V E w u} ∈ E :=
        (properties_of_setOfEdge_fan x V E w _ hfan).mpr hσS
      have hrstfull : sigmaFan x V' E' w u ∈ setOfEdge w V E := hsub _ hσS'
      have hrstE : {w, sigmaFan x V' E' w u} ∈ E :=
        (properties_of_setOfEdge_fan x V E w _ hfan).mpr hrstfull
      have hle1 : azim x w u (sigmaFan x V E w u)
          ≤ azim x w u (sigmaFan x V' E' w u) := hσmin _ hrstfull hσne'
      have hle2 : azim x w u (sigmaFan x V' E' w u)
          ≤ azim x w u (sigmaFan x V E w u) := hσmin' _ hσ hσne
      exact unique_azim_point_fan hfan hwu hfullE hrstE (le_antisymm hle1 hle2)

/-! ### 受限邻集 ⊆ 全邻集 -/

/-- 受限扇（vPrime, ePrime）的 c-邻集 ⊆ 全扇 c-邻集
（yk2_setOfEdge_ePrime_eq + 面轨道 ⊆ dart1）。 -/
private theorem yk7_setOfEdge_rst_subset (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (c : V3) :
    setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) ⊆ setOfEdge c V E := by
  intro u hu
  rw [yk2_setOfEdge_ePrime_eq hfan b hb f hf c] at hu
  obtain ⟨_huV, hd | hd⟩ := Set.mem_setOf_eq.mp hu
  · have hd1 : (c, u) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
    exact (properties_of_setOfEdge_fan x V E c u hfan).mp hd1
  · have hd1 : (u, c) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
    have hucE : ({u, c} : Set V3) ∈ E := hd1
    have hce : ({u, c} : Set V3) = ({c, u} : Set V3) := by
      ext p; simp; tauto
    rw [hce] at hucE
    exact (properties_of_setOfEdge_fan x V E c u hfan).mp hucE

/-! ### checkpoint 2 残差主件：σ′ 逐点一致 -/

/-- **σ′ 逐点一致（HOL IN_FF_FACE_MAP_IDE 的 TameLp/y-kit 形式，
LOCALIZE_PRESERVE_FACE 的 ②）**：受限扇超图 H′ 的 faceMap 与全扇超图 H 的
faceMap 在面轨道 f 上逐点一致。核心：d = (a,c) ∈ f 时 H.faceMap d = (c,t)
（t = σ_c⁻¹ a）且 (c,t) ∈ f（轨道闭包），由此 t ∈ 受限 c-邻集
（yk2_setOfEdge_ePrime_eq）；σ_full c t = a ∈ 受限集，经 `yk7_sigma_agree`
得 σ_rst c t = a，再由受限侧 invFun 唯一前驱刻画收口。 -/
private theorem yk7_hagree (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f)) (d : V3 × V3)
    (hd : d ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      = (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)) d := by
  obtain ⟨a, c⟩ := d
  -- 全扇侧 faceMap 显式值
  have hd1 : (a, c) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
  have hH : (@Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
      (hypermapOfFan x V E hfan)) (a, c) = (c, inverseSigmaFan x V E c a) := by
    rw [yk2_apply_faceMap hfan (a, c), if_pos hd1]
    rfl
  -- (c, t) ∈ f（t := inverseSigmaFan x V E c a）：轨道闭包
  have hct : (c, inverseSigmaFan x V E c a) ∈ f := by
    rw [← hH, hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd)
  have hct1 : (c, inverseSigmaFan x V E c a) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hct)
  -- t ∈ V、t ∈ 全扇 c-邻集、t ∈ 受限 c-邻集
  have htinV : inverseSigmaFan x V E c a ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan hct1).2
  have hctE : {c, inverseSigmaFan x V E c a} ∈ E := hct1
  have htSfull : inverseSigmaFan x V E c a ∈ setOfEdge c V E :=
    (properties_of_setOfEdge_fan x V E c _ hfan).mp hctE
  have htSrst : inverseSigmaFan x V E c a
      ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) := by
    rw [yk2_setOfEdge_ePrime_eq hfan b hb f hf c]
    exact Set.mem_setOf_eq.mpr ⟨htinV, Or.inl hct⟩
  -- 全扇 σ_c t = a（invFun 谱：permutes_sigma_fan + 抽屉给存在性）
  have hainV : a ∈ V := (yk2_dart_fst_snd_mem_V hfan hd1).1
  have hacE : ({c, a} : Set V3) = ({a, c} : Set V3) := by
    ext p; simp; tauto
  have hcaE : ({c, a} : Set V3) ∈ E := by
    rw [hacE]
    exact hd1
  have haSfull : a ∈ setOfEdge c V E :=
    (properties_of_setOfEdge_fan x V E c a hfan).mp hcaE
  have hpermF := permutes_sigma_fan hfan htSfull
  obtain ⟨s, _hsS, hsf⟩ := yk7_finite_surjOf_inj
    (remark_finite_fan1 c V E hfan.2.2.1.1) hpermF.1 hpermF.2.1 a haSfull
  have hFt : extensionSigmaFan x V E c (inverseSigmaFan x V E c a) = a :=
    Function.invFun_eq ⟨s, hsf⟩
  -- a ∈ 受限 c-邻集（(a,c) ∈ f 本身给）
  have haSrst : a ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) := by
    rw [yk2_setOfEdge_ePrime_eq hfan b hb f hf c]
    exact Set.mem_setOf_eq.mpr ⟨hainV, Or.inr hd⟩
  -- σ′ 一致于 t（yk7_sigma_agree：σ_full c t = a 落在受限集）
  have hσext : sigmaFan x V E c (inverseSigmaFan x V E c a)
      = extensionSigmaFan x V E c (inverseSigmaFan x V E c a) := by
    rw [extensionSigmaFan, if_neg (by simpa using htSfull)]
  have hσagree : sigmaFan x V E c (inverseSigmaFan x V E c a)
      = sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c
        (inverseSigmaFan x V E c a) := by
    refine yk7_sigma_agree hfan hfan'
      (yk7_setOfEdge_rst_subset hfan b hb f hf c) htSrst ?_
    rw [hσext, hFt, yk2_setOfEdge_ePrime_eq hfan b hb f hf c]
    exact Set.mem_setOf_eq.mpr ⟨hainV, Or.inr hd⟩
  -- 受限侧：σ_rst c t = a ⟹ invFun（受限 extension）a = t
  have ht' : inverseSigmaFan x V E c a
      = inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a := by
    refine (yk7_invFun_eq_of_apply
      ((permutes_sigma_fan hfan' htSrst).1)
      ((permutes_sigma_fan hfan' htSrst).2.1)
      ((permutes_sigma_fan hfan' htSrst).2.2) htSrst haSrst ?_).symm
    rw [extensionSigmaFan, if_neg (by simpa using htSrst), ← hσagree, hσext, hFt]
  -- 装配：H′.faceMap (a,c) = (c, t) = H.faceMap (a,c)
  have hd1' : (a, c) ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have hmemE : ({a, c} : Set V3) ∈ ePrime_p2 E f := by
      have h0 := yk2_face_dart_mem_ePrime hfan b hb (hf ▸ hd)
      rw [← hf] at h0
      exact h0
    exact hmemE
  have hfinal : (@Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')) (a, c)
      = (c, inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a) := by
    rw [yk2_apply_faceMap hfan' (a, c), if_pos hd1']
    rfl
  rw [hfinal, hH, ht']

/-! ### checkpoint 2 capstone：受限面轨道 = 全扇面轨道 -/

/-- **受限面轨道 = 全扇面轨道（HOL LOCALIZE_PRESERVE_FACE，LVDUCXU.hl:460
第一合取）**：受限扇超图 H′ 的 faceMap-基轨道 = 全扇 faceMap-轨道 f。
装配 = `yk2_orbit_ext_of_agree`（hbf 定义性 + hagree = `yk7_hagree` +
hclosed 随之）。checkpoint 2 闭环。 -/
private theorem yk7_FF_eq_faceOrbit (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f)
          (yk2_FAN_vPrime_ePrime hfan b hb f hf))) b = f := by
  refine @yk2_orbit_ext_of_agree (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan))
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f)
        (yk2_FAN_vPrime_ePrime hfan b hb f hf))) f b ?_ ?_ ?_ ?_
  · rw [hf]
    rfl
  · rw [hf]
    exact mem_orbitMap_self _ _
  · intro d hd
    rw [yk7_hagree hfan b hb f hf (yk2_FAN_vPrime_ePrime hfan b hb f hf) d hd]
  · intro d hd
    rw [yk7_hagree hfan b hb f hf (yk2_FAN_vPrime_ePrime hfan b hb f hf) d hd, hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd)

/-! ### 9i. y-kit W6（Lane AE 2026-10-23）：装配波不受阻子件（全 private、零消费者）。

对应 lp_main_estimate-compiled.hl Face4/5/6 Std 装配波的五子项：
① `packing_v_prime`（:119，packing 的子集遗传）；③ `local_std` 绕行（:598，
Std 节边前提 = ESTD 定义性）+ 非边前提的 ¬E 情形（LpFan.3）；④ azim 桥
（tau_fun_local :201 的绕行；核心 = Lvducxu.AZIM_IN_FAN_EQ_IZIM_E_PRIME 的
V 线替代——LocalAuto10:579 sorried 巨件不再被消费）；⑤ tauFun↔tauVEF 帽石
（W2 `wk_f_surr_tauFun_eq_tauVEF` 对任意 E 成立，此处接 ④ 成套）。
②（4 ≤ ncard vPrime ≤ 6）上半 `ncard vPrime ≤ ncard f` 已落；下半
4 ≤ ncard vPrime 依赖面圈顶点两两相异（单圈性，checkpoint 2/3 族）——
不落，注记见块尾 NEEDS。

④ 的证法（新路线，本波主件）：σ 往返 `yk_invFunFFanPairExt_apply` 给
faceMap⁻¹ e = (σ_v w, v)，即 dart 的面前驱恰是 σ_v w（azim-后继）；
FullySurrounded 排 1 价分支（azimDart < π ⟹ 邻数 ≥ 2 ⟹ σ ≠ 自身）⟹
面前驱 ≠ e.2 且是 e'-邻域的合法候选；全扇侧 `SIGMA_FAN`（azim-min）与
受限侧 ε-min 性质互夹出等值。零单圈性假设、零面圈计数假设。 -/

variable {V : Set V3} {E : Set (Set V3)}

/-- ① `v_prime` ⊆ V（localization.hl:97 定义自带；lp_main_estimate:126
`v_prime_subset` 的内容）。 -/
private theorem yk6_vPrime_subset (f : Set (V3 × V3)) : vPrime_p2 V f ⊆ V := by
  intro v hv
  exact (Set.mem_setOf_eq.mp hv).1

/-- ① `packing_v_prime`（lp_main_estimate:119）：packing 对子集遗传
（Rdwkarc.PACKING_SUBSET 的内容；`Packing` 是逐点距离条件，子集平凡继承）。 -/
private theorem yk6_packing_vPrime (f : Set (V3 × V3)) (hpack : Packing V) :
    Packing (vPrime_p2 V f) := fun u hu v2 hv2 hlt =>
  hpack u (yk6_vPrime_subset f hu) v2 (yk6_vPrime_subset f hv2) hlt

/-- 装配前提 3 的 vPrime 侧：`v_prime` ⊆ ballAnnulus（v_prime_subset +
LpFan.4 的内容；`v_prime V f ⊆ V ⊆ ballAnnulus`）。 -/
private theorem yk6_vPrime_sub_ballAnnulus (f : Set (V3 × V3)) (hsub : V ⊆ ballAnnulus) :
    vPrime_p2 V f ⊆ ballAnnulus := fun v hv => hsub (yk6_vPrime_subset f hv)

/-- `in_e_prime`（lp_main_estimate:133）：e_prime 的无向刻画（纯集合簿记，
PER_SET2 路线）。 -/
private theorem yk6_in_ePrime (f : Set (V3 × V3)) (v w : V3) :
    {v, w} ∈ ePrime_p2 E f ↔ {v, w} ∈ E ∧ ((v, w) ∈ f ∨ (w, v) ∈ f) := by
  constructor
  · rintro ⟨a, c, heq, hEe, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by rw [h1, h2]; exact hEe, Or.inl ?_⟩
      rw [h1, h2]
      exact hac
    · refine ⟨by rw [h1, h2, Set.pair_comm c a]; exact hEe, Or.inr ?_⟩
      rw [h1, h2]
      exact hac
  · rintro ⟨hEe, hd | hd⟩
    · exact ⟨v, w, rfl, hEe, hd⟩
    · refine ⟨w, v, (Set.pair_comm w v).symm, ?_, hd⟩
      rw [Set.pair_comm w v]
      exact hEe

/-- e_prime ⊆ E（定义自带；local_diag/std 绕行的公共引道）。 -/
private theorem yk6_ePrime_subset (f : Set (V3 × V3)) : ePrime_p2 E f ⊆ E := by
  intro e he
  obtain ⟨a, c, heq, hEe, -⟩ := Set.mem_setOf_eq.mp he
  rw [heq]
  exact hEe

/-- ③ `local_std` 绕行（lp_main_estimate:598 的 Std 节内容）：e_prime 的边
两端 `2 ≤ dist ≤ 2h0`（≥2 由 Packing + 两端 ∈ V，≤2h0 由 E = ESTD V 定义性）。
HOL 一般形是轨道迭代 IFF（f_surr_in_e_prime + 逐 k 枚举），Std 节只需本形。
~40 行内闭合，零阻塞。 -/
private theorem yk6_local_std (hfan : FAN 0 V (ESTD V)) (hpack : Packing V)
    (f : Set (V3 × V3)) {v w : V3} (he : {v, w} ∈ ePrime_p2 (ESTD V) f) :
    2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
  obtain ⟨a, c, heq, hEe, hac⟩ := Set.mem_setOf_eq.mp he
  have hd1 : (a, c) ∈ dart1OfFan V (ESTD V) := hEe
  have hmemV := yk_in_dart_inV hfan hd1
  have hne : a ≠ c := edge_ne_of_fan hfan hd1
  have hge : 2 ≤ dist a c := Packing.dist_ge_two hpack hmemV.1 hmemV.2 hne
  have hle := (wk_estd_dist_le hEe).2
  rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [h1, h2]; exact hge, by rw [h1, h2]; exact hle⟩
  · exact ⟨by rw [h1, h2, dist_comm]; exact hge,
      by rw [h1, h2, dist_comm]; exact hle⟩

/-- ③ 非边前提的 ¬E 情形（LpFan.3 路线）。{a,b} ∈ E 的 chord 情形 = 真
blocked（HOL diag_not_in_dart:415 → fan_hypermaps_iso 链未移植），见块尾
NEEDS 注记；本件是 local_diag 绕行可闭合的一半。 -/
private theorem yk6_local_diag_notE (hlpfan : LpFan V E) (f : Set (V3 × V3))
    {a b : V3} (ha : a ∈ vPrime_p2 V f) (hb2 : b ∈ vPrime_p2 V f) (hab : a ≠ b)
    (hE : {a, b} ∉ E) : 2 * h0 ≤ dist a b := by
  have h2 : (2:ℝ) * h0 = 2.52 := by norm_num [h0]
  rw [h2]
  exact hlpfan.2.2.1 a b (yk6_vPrime_subset f ha) (yk6_vPrime_subset f hb2) hab hE

/-- FullySurrounded ⟹ dart 首∈点 ≥ 2 邻居（HOL
fully_surrounded_card_set_of_edge1 的折算；azimDart < π 排除 1 价 2π 分支）。 -/
theorem yk6_fs_ncard_gt1 (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : 1 < (setOfEdge d.1 V E).ncard := by
  have hπ : azimDart V E d < Real.pi := hfs d (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge d.1 V E).ncard > 1
  · exact hnc
  · have h2pi : azimDart V E d = (2 : ℝ) * Real.pi := by
      show (if d.1 = d.2 then (2 : ℝ) * Real.pi
        else if (setOfEdge d.1 V E).ncard > 1
          then azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) else 2 * Real.pi)
        = (2 : ℝ) * Real.pi
      rw [if_neg (edge_ne_of_fan hfan hd), if_neg hnc]
    rw [h2pi] at hπ
    linarith [Real.pi_pos]

/-- σ 的 ε-witness 三条件（ee-邻域版，无 FAN 假设；有限性外给）。
镜像 Fan.exists_sigmaFan + Fan.SIGMA_FAN（有限性来源不同：受限邻域 ⊆
全扇邻域，不经 fan1）。 -/
private theorem yk6_sigmaFan_min_ee {E' : Set (Set V3)} {v u : V3}
    (hfin : (ee v E').Finite) (hu : u ∈ ee v E') (hne : ee v E' ≠ {u}) :
    sigmaFan 0 Set.univ E' v u ∈ ee v E' ∧ sigmaFan 0 Set.univ E' v u ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u (sigmaFan 0 Set.univ E' v u) ≤ azim 0 v u w1 := by
  have hsoe : setOfEdge v Set.univ E' = ee v E' := by
    ext z
    simp only [setOfEdge, ee, Set.mem_setOf_eq, Set.mem_univ, and_true]
  have hne2 : (ee v E' \ {u}).Nonempty := by
    by_contra hempty
    apply hne
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨hu, fun z hz => ?_⟩
    by_contra hzu
    exact hempty ⟨z, ⟨hz, by simp [hzu]⟩⟩
  have hfin2 : (ee v E' \ {u}).Finite := hfin.subset fun w hw => hw.1
  obtain ⟨p, hpmem, hpmin⟩ :=
    Set.exists_min_image (ee v E' \ {u}) (fun z => azim 0 v u z) hfin2 hne2
  rw [Set.mem_sdiff, Set.mem_singleton_iff] at hpmem
  have hwit : ∃ w : V3, w ∈ ee v E' ∧ w ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u w ≤ azim 0 v u w1 :=
    ⟨p, hpmem.1, hpmem.2, fun w1 hw1 hw1u => hpmin w1 ⟨hw1, by simp [hw1u]⟩⟩
  unfold sigmaFan
  rw [hsoe, if_neg hne]
  exact Classical.epsilon_spec hwit

/-- ② 上半：`ncard vPrime ≤ ncard f`（fst-像包含 + ncard 单调；零单圈性
假设）。下半 `4 ≤ ncard vPrime` 依赖面圈顶点两两相异（单圈性，checkpoint
2/3 族），不落——见块尾 NEEDS。 -/
private theorem yk6_ncard_vPrime_le (hfan : FAN 0 V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) : (vPrime_p2 V f).ncard ≤ f.ncard := by
  have hfin : f.Finite := by
    rw [hf]
    exact orbitMap_finite
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan)) b
  have hsub : vPrime_p2 V f ⊆ (fun d : V3 × V3 => d.1) '' f := by
    intro v hv
    obtain ⟨-, w, hw⟩ := Set.mem_setOf_eq.mp hv
    exact ⟨(v, w), hw, rfl⟩
  have h1 : (vPrime_p2 V f).ncard ≤ ((fun d : V3 × V3 => d.1) '' f).ncard :=
    Set.ncard_le_ncard hsub (Set.Finite.image (fun d : V3 × V3 => d.1) hfin)
  have h2 : ((fun d : V3 × V3 => d.1) '' f).ncard ≤ f.ncard :=
    Set.ncard_image_le hfin
  exact h1.trans h2

/-- ④ azim 桥（点态核心）：面轨道上 `azimInFan` 在 e' = ePrime E f 限制下
不变。V 线替代 HOL `AZIM_IN_FAN_EQ_IZIM_E_PRIME`（Lvducxu，LocalAuto10:579
sorried 巨件）——本波主件；零单圈性假设，唯一几何输入 = FullySurrounded
排 1 价分支。 -/
private theorem yk6_azimInFan_ePrime_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) {e : V3 × V3} (he : e ∈ f) :
    azimInFan e (ePrime_p2 E f) = azimInFan e E := by
  have he' : e ∈ yk2_faceOrbit 0 V E hfan b := by rw [← hf]; exact he
  have hd1 : e ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb he'
  -- σ 往返：faceMap⁻¹ e = (σ_v w, v)（yk_invFunFFanPairExt_apply 的显式形）
  have hco : (⇑(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan))) = fFanPairExt 0 V E :=
    funext fun z => yk2_apply_faceMap hfan z
  have hsymm_mem' : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e ∈ yk2_faceOrbit 0 V E hfan b :=
    yk2_faceOrbit_symm_closure hfan he'
  have hsymm_mem : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e ∈ f := by rw [hf]; exact hsymm_mem'
  have hinv : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e = Function.invFun (fFanPairExt 0 V E) e := by
    have h0 : (⇑(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan)))
        (Function.invFun (⇑(@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan))) e) = e :=
      Function.invFun_eq ⟨(@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan)).symm e,
        Equiv.apply_symm_apply _ _⟩
    have h1 := (Equiv.apply_eq_iff_eq_symm_apply
      (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan))).mp h0
    rw [hco] at h1
    exact h1.symm
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, if_pos hd1] at hsymm_mem
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, if_pos hd1] at hsymm_mem'
  -- hsymm_mem : (sigmaFan 0 V E e.1 e.2, e.1) ∈ f
  have hsig_dart : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb hsymm_mem'
  have hsigE : ({sigmaFan 0 V E e.1 e.2, e.1} : Set V3) ∈ E := hsig_dart
  -- 受限邻域的两个相异元
  have hN'e : e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 e.2).mpr ⟨hd1, Or.inl he⟩
  have hN'σ : sigmaFan 0 V E e.1 e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 (sigmaFan 0 V E e.1 e.2)).mpr
      ⟨by rw [Set.pair_comm e.1 (sigmaFan 0 V E e.1 e.2)]; exact hsigE,
        Or.inr hsymm_mem⟩
  -- σ ≠ e.2：全扇邻域 ≥ 2 排唯一邻居分支（FullySurrounded 的内容）
  have hsoe_ne : setOfEdge e.1 V E ≠ {e.2} := by
    intro hc
    exact absurd (yk6_fs_ncard_gt1 hfan hfs hd1) (by rw [hc]; simp)
  have hsigne : sigmaFan 0 V E e.1 e.2 ≠ e.2 := by
    by_cases hsoe1 : setOfEdge e.1 V E = {e.2}
    · exact absurd hsoe1 hsoe_ne
    · exact (SIGMA_FAN hsoe1 hfan
        (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.1
  -- 分支条件
  have hfinN' : (ee e.1 (ePrime_p2 E f)).Finite := by
    have hfin0 : (setOfEdge e.1 V E).Finite := remark_finite_fan1 e.1 V E hfan.2.2.1.1
    have hsub : ee e.1 (ePrime_p2 E f) ⊆ setOfEdge e.1 V E := by
      intro z hz
      have hz2 : {e.1, z} ∈ E := yk6_ePrime_subset f hz
      exact ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
    exact hfin0.subset hsub
  have hpair2 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3) ⊆ ee e.1 (ePrime_p2 E f) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hN'e
    · rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hN'σ
  have hn'E : 1 < (ee e.1 (ePrime_p2 E f)).ncard := by
    have hc1 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3).ncard
        ≤ (ee e.1 (ePrime_p2 E f)).ncard := Set.ncard_le_ncard hpair2 hfinN'
    have hc2 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3).ncard = 2 :=
      Set.ncard_pair hsigne.symm
    omega
  have hfullE : 1 < (ee e.1 E).ncard := by
    rw [wk_ee_eq_setOfEdge hfan e.1]
    exact yk6_fs_ncard_gt1 hfan hfs hd1
  -- 值的计算：两侧分支进 azim 形，min 性质互夹
  unfold azimInFan
  rw [if_pos hn'E, if_pos hfullE, wk_sigmaFan_congr hfan]
  have hsoe' : setOfEdge e.1 Set.univ (ePrime_p2 E f) = ee e.1 (ePrime_p2 E f) := by
    ext z
    simp only [setOfEdge, ee, Set.mem_setOf_eq, Set.mem_univ, and_true]
  obtain ⟨hσ'1, hσ'2, hσ'3⟩ :=
    yk6_sigmaFan_min_ee (E' := ePrime_p2 E f) (v := e.1) (u := e.2) hfinN' hN'e
      (fun hc => by rw [hc] at hn'E; simp at hn'E)
  have hle1 : azim 0 e.1 e.2 (sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2)
      ≤ azim 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2) := hσ'3 _ hN'σ hsigne
  have hσ'insoe : sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2 ∈ setOfEdge e.1 V E := by
    have hz2 : {e.1, sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2} ∈ E :=
      yk6_ePrime_subset f hσ'1
    exact ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
  have hle2 : azim 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2)
      ≤ azim 0 e.1 e.2 (sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2) :=
    (SIGMA_FAN hsoe_ne hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.2 _
      hσ'insoe hσ'2
  exact le_antisymm hle1 hle2

/-- ④ 装配形：`tauFun (vPrime, ePrime) f = tauFun V E f`（点态桥 + setSum
congr；tauFun 的 V 槽不进 body，差只在逐 dart 的 azimInFan）。 -/
private theorem yk6_tauFun_ePrime_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) :
    tauFun (vPrime_p2 V f) (ePrime_p2 E f) f = tauFun V E f := by
  unfold tauFun
  congr 1
  exact wk_setSum_congr (fun d hd => by
    rw [yk6_azimInFan_ePrime_eq hfan hfs b hb f hf hd])

/-- ⑤ 帽石：`tauVEF V (ESTD V) f = tauFun (vPrime, ePrime) f`（④ + W2 ⑤ 桥
`wk_f_surr_tauFun_eq_tauVEF`（对任意 E 成立）成套；FaceK Std 装配的回写形）。 -/
private theorem yk6_tauVEF_eq_tauFun_ePrime (hlpfan : LpFan V (ESTD V))
    (b : V3 × V3) (hb : b ∈ dart1OfFan V (ESTD V)) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) :
    tauVEF_p2 V (ESTD V) f = tauFun (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f := by
  have hfsin : f ∈ (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet := by
    rw [hf, Hypermap.faceSet, setOfOrbits]
    refine ⟨b, Finset.mem_coe.mpr (?_ : b ∈
      (↑(hypermapOfFanTl V (ESTD V) hlpfan.1).darts : Set (V3 × V3))), rfl⟩
    rw [dartsTl_coe]
    exact hb
  rw [yk6_tauFun_ePrime_eq hlpfan.1 hlpfan.2.1 b hb f hf]
  exact (wk_f_surr_tauFun_eq_tauVEF hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfsin).symm

/-! **NEEDS（W6 不受阻子件之外的残差，Lane AE 2026-10-23 勘察）**：
1. ② 下半 `4 ≤ ncard vPrime`（LOFA_IMP_CARD_FF_V_EQ）：面圈顶点两两相异
   = 单圈性（W2a，checkpoint 2/3 族）——本波不落，随 W6 残差波收。
2. ③ 非边前提的 chord 情形（{a,b} ∈ E、两向 dart 均不在 f）= 真 blocked：
   HOL local_diag:581 第二支消费 `diag_not_in_dart`（lp_main_estimate:415），
   后者走 `fan_hypermaps_iso_explicit2`（= Hypermap_iso.fan_hypermaps_iso +
   Conforming.SRPRNPL，与 checkpoint 2 同源）+ PROPERTIES_TRIANGLE_FAN
   （planarity 章）。**"local_diag 绕行 ~20 行"的原估漏了这一支**——装配波
   供给 JEJTVGB_std_concl 前提 6 时，除 LpFan.3 外还需面无弦引理；两条路：
   (a) planarity 章移植专项（PROPERTIES_TRIANGLE_FAN 组），(b) checkpoint 2
   的 fan_hypermaps_iso 落地后抄 HOL 的 card_orbit 论证。
3. 装配波的其余前置（ConvexLocalFan 合取支的 wedge 面 + LocalFan/Dih2k 面）
   状态与 §9h.1 的施工图一致，本块未动。 -/

/-! ### 9j. y-kit 收官波（Lane AJ 2026-10-23）：checkpoint 3 Dih2k + ncard vPrime 下半
（全 private yk8_*、零外部消费者、纯追加）。

两件定案：
1. **ncard vPrime 下半（真单圈性）**：`4 ≤ ncard vPrime`。链：σ-轨道单循环覆盖
   （yk8_sigmaOrbitCovers，LpSemantics.lpSigmaOrbitCovers 的 TameLp 本地孪生——
   LpSemantics import 本模块，方向相反不可引，逐字镜像重证）+
   ConformingAuto1.SRPRNPL（:737，public、本模块可见）的 Simple ⟹ 面圈顶点
   两两相异（fst/snd 单射）⟹ ncard f = ncard fst″f ≤ ncard vPrime，与 AE 上半
   `yk6_ncard_vPrime_le` 拼接成等式，再由 `4 ≤ ncard f`（tau4/5/6 章 dartsK
   k ∈ {4,5,6} 供给）得 `4 ≤ ncard vPrime`。
2. **checkpoint 3·Dih2k**：受限超图 Dih2k 构造（HOL DIH_K_HYP_E_PRIME，
   LVDUCXU.hl:2086 的 Lean 折算）：单圈性 + 2 < ncard f ⟹ f ∩ swap″f = ∅、
   每面顶点 |N′| = 2、σ′ 对合 ⟹ darts′ 基数 2k、faceMap-轨道二分解、
   HasOrders face k / edge 2 / node 2，capstone `Dih2k H′ f.ncard`。
孪生与去重路径：yk8_sigma* 五件与 LpSemantics.lpSigma*（A1/A2/A3/A5-pre/A5）
同陈述孪生；若未来 σ-循环理论下沉 Fan.lean，两侧同步收敛删除。 -/

/-! ### 9j.0 σ-循环理论五件（LpSemantics A1/A2/A3/A5-pre/A5 的 TameLp 孪生，
单循环性原料；LP 模块 import 本模块，import 方向相反不可直接引）。 -/

set_option maxHeartbeats 1000000 in
/-- A1 孪生：HOL MONO_AZIM_SIGMA_FAN（topology.hl:29）；LpSemantics.lpMonoAzimSigma
同陈述。 -/
private theorem yk8_monoAzimSigma {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hu : {v, u} ∈ E) (hw : {v, w} ∈ E)
    (hne : sigmaFan x V E v w ≠ u) :
    azim x v u w ≤ azim x v u (sigmaFan x V E v w) := by
  have huS : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hwS : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  rcases eq_or_ne u w with huw | huw
  · rw [huw, azim_self]
    exact azim_nonneg x v w (sigmaFan x V E v w)
  by_cases hsw : setOfEdge v V E = {w}
  · exfalso
    have huw2 : u = w := by
      have hmem : u ∈ ({w} : Set V3) := hsw ▸ huS
      simpa using hmem
    exact huw huw2
  obtain ⟨hσS, hσne, hmin⟩ := SIGMA_FAN hsw hfan hwS
  have hσE : {v, sigmaFan x V E v w} ∈ E :=
    (properties_of_setOfEdge_fan x V E v _ hfan).mpr hσS
  by_contra hcon
  have hgt : azim x v u (sigmaFan x V E v w) < azim x v u w := not_le.mp hcon
  have hsum : azim x v u w =
      azim x v u (sigmaFan x V E v w) + azim x v (sigmaFan x V E v w) w :=
    sum2_azim_fan hfan hu hσE hw hgt.le
  have hne0 : azim x v w (sigmaFan x V E v w) ≠ 0 := by
    intro h0
    exact hσne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := w)
      (w := sigmaFan x V E v w) hfan hw hσE h0).symm
  have hC1 : azim x v (sigmaFan x V E v w) w
      = if azim x v w (sigmaFan x V E v w) = 0 then 0
        else 2 * Real.pi - azim x v w (sigmaFan x V E v w) :=
    azim_compl (z := x) (w := v) (w1 := w) (w2 := sigmaFan x V E v w)
      (fan_not_collinear hfan hw) (fan_not_collinear hfan hσE)
  rw [if_neg hne0] at hC1
  have hwu0 : azim x v u w ≠ 0 := by
    intro h0
    exact huw (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := u)
      (w := w) hfan hu hw h0)
  have hC2 : azim x v w u
      = if azim x v u w = 0 then 0 else 2 * Real.pi - azim x v u w :=
    azim_compl (z := x) (w := v) (w1 := u) (w2 := w)
      (fan_not_collinear hfan hu) (fan_not_collinear hfan hw)
  rw [if_neg hwu0] at hC2
  have hminw : azim x v w (sigmaFan x V E v w) ≤ azim x v w u := hmin u huS huw
  have hnn : 0 ≤ azim x v u (sigmaFan x V E v w) :=
    azim_nonneg x v u (sigmaFan x V E v w)
  have hkey : azim x v u w = azim x v u (sigmaFan x V E v w) + azim x v u w := by
    rw [hsum, hC1]
    linarith [hminw, hC2]
  have hzero : azim x v u (sigmaFan x V E v w) = 0 := by linarith
  exact hne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := u)
    (w := sigmaFan x V E v w) hfan hu hσE hzero).symm

/-- A2 孪生：σ 的迭代在邻集上单射；LpSemantics.lpSigmaIterInject 同陈述。 -/
private theorem yk8_sigmaIterInject {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v : V3} {a b : V3}
    (ha : a ∈ setOfEdge v V E) (hb : b ∈ setOfEdge v V E) :
    ∀ i : ℕ, (sigmaFan x V E v)^[i] a = (sigmaFan x V E v)^[i] b → a = b := by
  intro i
  induction i with
  | zero => exact fun heq => heq
  | succ i ih =>
    intro heq
    refine ih ?_
    have haE : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha
    have hbE : {v, b} ∈ E := (properties_of_setOfEdge_fan x V E v b hfan).mpr hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    exact mono_sigma_fan hfan (image_power_map_points hfan haE i)
      (image_power_map_points hfan hbE i) heq

/-- A3 孪生：σ-轨道首回存在且可取极小（鸽笼 + 迭代单射 + Nat.find）；
LpSemantics.lpSigmaFirstReturn 同陈述。 -/
private theorem yk8_sigmaFirstReturn {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hV : V.Finite) {v u : V3} (hu : {v, u} ∈ E) :
    ∃ k : ℕ, 1 ≤ k ∧ (sigmaFan x V E v)^[k] u = u ∧
      ∀ t : ℕ, 0 < t → t < k → (sigmaFan x V E v)^[t] u ≠ u := by
  have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hV
  have hnotinj : ¬ Function.Injective (fun n : ℕ => (sigmaFan x V E v)^[n] u) := by
    intro hinj
    have h1 : (Set.range fun n : ℕ => (sigmaFan x V E v)^[n] u).Infinite :=
      Set.infinite_range_of_injective hinj
    have h2 : (Set.range fun n : ℕ => (sigmaFan x V E v)^[n] u).Finite :=
      hfin.subset (fun y hy => by
        obtain ⟨n, hn2⟩ := hy
        exact hn2 ▸ image_power_map_points hfan hu n)
    exact h2.not_infinite h1
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hnotinj
  have hshift : ∃ k : ℕ, 1 ≤ k ∧ (sigmaFan x V E v)^[k] u = u := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      have hidx : i + (j - i) = j := by omega
      have hstep : (sigmaFan x V E v)^[i] ((sigmaFan x V E v)^[j - i] u)
          = (sigmaFan x V E v)^[i] u := by
        rw [← Function.iterate_add_apply, hidx, heq]
      have huS : u ∈ setOfEdge v V E :=
        (properties_of_setOfEdge_fan x V E v u hfan).mp hu
      have hm1 : (sigmaFan x V E v)^[j - i] u ∈ setOfEdge v V E :=
        image_power_map_points hfan hu (j - i)
      exact yk8_sigmaIterInject hfan hm1 huS i hstep
    · refine ⟨i - j, by omega, ?_⟩
      have hjd : j + (i - j) = i := by omega
      have hstep : (sigmaFan x V E v)^[j] ((sigmaFan x V E v)^[i - j] u)
          = (sigmaFan x V E v)^[j] u := by
        rw [← Function.iterate_add_apply, hjd, ← heq]
      have huS : u ∈ setOfEdge v V E :=
        (properties_of_setOfEdge_fan x V E v u hfan).mp hu
      have hm1 : (sigmaFan x V E v)^[i - j] u ∈ setOfEdge v V E :=
        image_power_map_points hfan hu (i - j)
      exact yk8_sigmaIterInject hfan hm1 huS j hstep
  obtain ⟨k0, hk01, hk0⟩ := hshift
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (sigmaFan x V E v)^[n] u = u := ⟨k0, hk01, hk0⟩
  refine ⟨Nat.find hex, Nat.find_spec hex |>.1, Nat.find_spec hex |>.2, ?_⟩
  intro t ht0 htk hcon
  exact Nat.find_min hex htk ⟨ht0, hcon⟩

/-- A5 前置孪生：轨道点互异（首回极小性直接推论）；
LpSemantics.lpSigmaCycleDistinct 同陈述。 -/
private theorem yk8_sigmaCycleDistinct {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : {v, u} ∈ E) {k : ℕ}
    (hmin : ∀ t : ℕ, 0 < t → t < k → (sigmaFan x V E v)^[t] u ≠ u)
    (t1 t2 : ℕ) (h12 : t1 < t2) (h2k : t2 < k) :
    (sigmaFan x V E v)^[t1] u ≠ (sigmaFan x V E v)^[t2] u := by
  intro heq
  have huS : u ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hshift : (sigmaFan x V E v)^[t1] ((sigmaFan x V E v)^[t2 - t1] u)
      = (sigmaFan x V E v)^[t1] u := by
    rw [← Function.iterate_add_apply]
    have : t1 + (t2 - t1) = t2 := by omega
    rw [this, heq]
  have huS2 : (sigmaFan x V E v)^[t2 - t1] u ∈ setOfEdge v V E :=
    image_power_map_points hfan hu (t2 - t1)
  exact hmin (t2 - t1) (by omega) (by omega)
    (yk8_sigmaIterInject hfan huS2 huS t1 hshift)

set_option maxHeartbeats 1000000 in
/-- A5 孪生：σ-轨道覆盖整个邻集（单循环性核心；HOL key_lemma_cyclic_fan +
ORBITS_EQ_SET_EDGE_FAN 合并重构，两案例矛盾）；
LpSemantics.lpSigmaOrbitCovers 同陈述。 -/
private theorem yk8_sigmaOrbitCovers {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hV : V.Finite) {v w : V3} (hw : {v, w} ∈ E) :
    ∀ a ∈ setOfEdge v V E, ∃ n : ℕ, (sigmaFan x V E v)^[n] w = a := by
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  by_cases hSing : setOfEdge v V E = {w}
  · intro a ha
    have : a = w := by
      have : a ∈ ({w} : Set V3) := hSing ▸ ha
      simpa using this
    exact ⟨0, this.symm⟩
  intro a ha
  by_contra haO
  have haE : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha
  have haw : a ≠ w := fun he => haO ⟨0, he.symm⟩
  obtain ⟨k, hk1, hkw, hmin⟩ := yk8_sigmaFirstReturn hfan hV hw
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hk1' : k = 1 := by omega
    have hσw : (sigmaFan x V E v)^[1] w = w := by
      rw [← hk1']; exact hkw
    exact (SIGMA_FAN hSing hfan hwS).2.1 (by simpa using hσw)
  have hdist : ∀ (t1 t2 : ℕ), t1 < t2 → t2 < k →
      (sigmaFan x V E v)^[t1] w ≠ (sigmaFan x V E v)^[t2] w :=
    yk8_sigmaCycleDistinct (x := x) (V := V) (E := E) hfan hw hmin
  have hEof : ∀ p : V3, p ∈ setOfEdge v V E → {v, p} ∈ E :=
    fun p hp => (properties_of_setOfEdge_fan x V E v p hfan).mpr hp
  have hinjθ : ∀ p q : V3, p ∈ setOfEdge v V E → q ∈ setOfEdge v V E → p ≠ q →
      azim x v w p ≠ azim x v w q := by
    intro p q hpS hqS hpq heq
    exact hpq (unique_azim_point_fan (x := x) (V := V) (E := E) (v := v)
      (u := w) (w := p) (w1 := q) hfan hw (hEof p hpS) (hEof q hqS) heq)
  have hacyc : ∀ j : ℕ, j < k → (sigmaFan x V E v)^[j] w ≠ a := by
    intro j hj heqj
    exact haO ⟨j, heqj⟩
  have hpowS : ∀ j : ℕ, (sigmaFan x V E v)^[j] w ∈ setOfEdge v V E :=
    image_power_map_points hfan hw
  have h1lt : azim x v w ((sigmaFan x V E v)^[1] w) < azim x v w a := by
    have hmin1 : azim x v w (sigmaFan x V E v w)
        ≤ azim x v w a := (SIGMA_FAN hSing hfan hwS).2.2 a ha haw
    have hpq : sigmaFan x V E v w ≠ a := by
      intro he
      exact hacyc 1 (by omega) he
    have hσwS : sigmaFan x V E v w ∈ setOfEdge v V E :=
      sigma_fan_in_setOfEdge hfan hwS
    have hneq : azim x v w (sigmaFan x V E v w) ≠ azim x v w a :=
      fun he => hinjθ (sigmaFan x V E v w) a hσwS ha hpq he
    have hσ1 : (sigmaFan x V E v)^[1] w = sigmaFan x V E v w := rfl
    rw [hσ1]
    exact lt_of_le_of_ne hmin1 hneq
  by_cases hA : azim x v w ((sigmaFan x V E v)^[k - 1] w) < azim x v w a
  · exfalso
    set uk1 := (sigmaFan x V E v)^[k - 1] w with huk1
    have huk1S : uk1 ∈ setOfEdge v V E := hpowS (k - 1)
    have hwuk1 : w ≠ uk1 := hdist 0 (k - 1) (by omega) (by omega)
    have hauk1 : a ≠ uk1 := by
      intro he
      exact hacyc (k - 1) (by omega) he.symm
    have hσk : (sigmaFan x V E v)^[k] w = sigmaFan x V E v uk1 := by
      have hkeq : k = k - 1 + 1 := by omega
      rw [hkeq, Function.iterate_succ_apply', huk1]
    have hσkw : sigmaFan x V E v uk1 = w := by
      have h1 := hkw
      rw [hσk] at h1
      exact h1
    have hSne : setOfEdge v V E ≠ {uk1} := by
      intro he
      have hac : a ∈ ({uk1} : Set V3) := by rw [← he]; exact ha
      exact hauk1 (by simpa using hac)
    have hminU := (SIGMA_FAN hSne hfan huk1S).2.2 a ha hauk1
    rw [hσkw] at hminU
    have hθk1 : azim x v w uk1 ≠ 0 := by
      intro h0
      exact hwuk1 (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v)
        (u := w) (w := uk1) hfan hw (hEof uk1 huk1S) h0)
    have hC1 : azim x v uk1 w
        = if azim x v w uk1 = 0 then 0
          else 2 * Real.pi - azim x v w uk1 :=
      azim_compl (z := x) (w := v) (w1 := w) (w2 := uk1)
        (fan_not_collinear hfan hw) (fan_not_collinear hfan (hEof uk1 huk1S))
    rw [if_neg hθk1] at hC1
    have hsumA : azim x v w a = azim x v w uk1 + azim x v uk1 a :=
      sum2_azim_fan hfan hw (hEof uk1 huk1S) (hEof a ha) hA.le
    have hlt2 : azim x v w a < 2 * Real.pi := azim_lt_two_pi x v w a
    linarith
  · exfalso
    have hBle : azim x v w a ≤ azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      le_of_not_gt hA
    have hauk1 : a ≠ (sigmaFan x V E v)^[k - 1] w := by
      intro he
      exact hacyc (k - 1) (by omega) he.symm
    have hBne : azim x v w a ≠ azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      fun he => hinjθ a ((sigmaFan x V E v)^[k - 1] w) ha
        (hpowS (k - 1)) hauk1 he
    have hB : azim x v w a < azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      lt_of_le_of_ne hBle hBne
    set T : Finset ℕ :=
      (Finset.Icc 1 (k - 1)).filter
        (fun j => decide (azim x v w ((sigmaFan x V E v)^[j] w) < azim x v w a))
      with hT
    have h1T : 1 ∈ T := by
      rw [hT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
      have hσ1 : (sigmaFan x V E v)^[1] w = sigmaFan x V E v w := rfl
      exact decide_eq_true (by rw [hσ1]; exact h1lt)
    have hTne : T.Nonempty := ⟨1, h1T⟩
    set jmax := T.max' hTne with hj
    have hjmem := T.max'_mem hTne
    obtain ⟨hjI, hjlt⟩ := Finset.mem_filter.mp hjmem
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hjI
    have hjltP : azim x v w ((sigmaFan x V E v)^[jmax] w) < azim x v w a :=
      decide_eq_true_iff.mp hjlt
    have hjk1 : jmax < k - 1 := by
      by_contra hcon
      have hjE : jmax = k - 1 := by omega
      rw [hjE] at hjltP
      exact absurd hjltP (not_lt.mpr hB.le)
    have hjmax : jmax + 1 ∉ T := by
      intro hcon
      have h2 := Finset.le_max' T (jmax + 1) hcon
      omega
    have hj1I : jmax + 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr (by omega)
    have hnotlt : ¬ (azim x v w ((sigmaFan x V E v)^[jmax + 1] w) < azim x v w a) := by
      intro hcon
      exact hjmax (Finset.mem_filter.mpr ⟨hj1I, decide_eq_true hcon⟩)
    have hauj1 : a ≠ (sigmaFan x V E v)^[jmax + 1] w := by
      intro he
      exact hacyc (jmax + 1) (by omega) he.symm
    have hge : azim x v w a ≤ azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      le_of_not_gt hnotlt
    have hgt : azim x v w a ≠ azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      fun he => hinjθ a ((sigmaFan x V E v)^[jmax + 1] w) ha
        (hpowS (jmax + 1)) hauj1 he
    have hlt2 : azim x v w a < azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      lt_of_le_of_ne hge hgt
    have hujS : (sigmaFan x V E v)^[jmax] w ∈ setOfEdge v V E := hpowS jmax
    have hauj : a ≠ (sigmaFan x V E v)^[jmax] w := by
      intro he
      exact hacyc jmax (by omega) he.symm
    have hSnej : setOfEdge v V E ≠ {(sigmaFan x V E v)^[jmax] w} := by
      intro he
      have hac : a ∈ ({(sigmaFan x V E v)^[jmax] w} : Set V3) := by rw [← he]; exact ha
      exact hauj (by simpa using hac)
    have hminJ := (SIGMA_FAN hSnej hfan hujS).2.2 a ha hauj
    have hσJ : sigmaFan x V E v ((sigmaFan x V E v)^[jmax] w)
        = (sigmaFan x V E v)^[jmax + 1] w := by
      rw [Function.iterate_succ_apply']
    rw [hσJ] at hminJ
    have huju0 : (sigmaFan x V E v)^[jmax + 1] w ≠ w := by
      intro he
      exact hdist 0 (jmax + 1) (by omega) (by omega) he.symm
    have hmono := yk8_monoAzimSigma (x := x) (V := V) (E := E) hfan hw
      (hEof _ hujS)
      (show sigmaFan x V E v ((sigmaFan x V E v)^[jmax] w) ≠ w by
        rw [hσJ]; exact huju0)
    rw [hσJ] at hmono
    have hsumJ1 : azim x v w ((sigmaFan x V E v)^[jmax + 1] w)
        = azim x v w ((sigmaFan x V E v)^[jmax] w)
          + azim x v ((sigmaFan x V E v)^[jmax] w)
            ((sigmaFan x V E v)^[jmax + 1] w) :=
      sum2_azim_fan hfan hw (hEof _ hujS) (hEof _ (hpowS (jmax + 1))) hmono
    have hsumJa : azim x v w a = azim x v w ((sigmaFan x V E v)^[jmax] w)
        + azim x v ((sigmaFan x V E v)^[jmax] w) a :=
      sum2_azim_fan hfan hw (hEof _ hujS) (hEof a ha) hjltP.le
    linarith

/-! ### 9j.1 单圈性（面圈顶点两两相异）+ ncard vPrime 下半。
单圈性 = SRPRNPL（conformingFan，ConformingAuto1:737，public 可见）的 Simple
+ σ-轨道单循环覆盖（9j.0）联立：Simple 说 f ∩ node-轨道(d) = {d}，覆盖说
node-轨道(d) 含一切首分量为 d.1 的 dart。 -/

/-- nodeMap 迭代显式形：dart1 上保持首分量、沿 σ 递推
（ConformingAuto1 `hypermapOfFan_nodeMap_iterate_ca1` 的 private 墙外副本）。 -/
private theorem yk8_node_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (n : ℕ) :
    ((@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) : V3 × V3 → V3 × V3))^[n] d
      = (d.1, (sigmaFan x V E d.1)^[n] d.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hE : ({d.1, (sigmaFan x V E d.1)^[n] d.2} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr
        (image_power_map_points hfan hd n)
    have hmem : ((d.1, (sigmaFan x V E d.1)^[n] d.2) ∈ dart1OfFan V E) := hE
    have hstep : ((@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan) : V3 × V3 → V3 × V3))^[n + 1] d
        = (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
          (hypermapOfFan x V E hfan)
          (((@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
            (hypermapOfFan x V E hfan) : V3 × V3 → V3 × V3))^[n] d)) :=
      Function.iterate_succ_apply'
        (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
          (hypermapOfFan x V E hfan)) n d
    rw [hstep, ih, yk2_apply_nodeMap hfan _, if_pos hmem, Function.iterate_succ_apply']
    rfl

/-- 单循环覆盖的 node-轨道形态：同首分量的 dart1 dart 必在 node-轨道里。 -/
private theorem yk8_mem_node_of_fst {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hV : V.Finite) {d p : V3 × V3}
    (hd : d ∈ dart1OfFan V E) (hp : p ∈ dart1OfFan V E) (h1 : p.1 = d.1) :
    ∃ n : ℕ, (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan))^[n] d = p := by
  have hdE : ({d.1, d.2} : Set V3) ∈ E := hd
  have hpE : ({p.1, p.2} : Set V3) ∈ E := hp
  have hw2 : p.2 ∈ setOfEdge d.1 V E := by
    refine (properties_of_setOfEdge_fan x V E d.1 p.2 hfan).mp ?_
    rw [h1] at hpE
    exact hpE
  have hns : ∃ n : ℕ, (sigmaFan x V E d.1)^[n] d.2 = p.2 :=
    yk8_sigmaOrbitCovers hfan hV hdE p.2 hw2
  obtain ⟨n, hn⟩ := hns
  refine ⟨n, ?_⟩
  rw [yk8_node_iterate hfan hd n, hn]
  exact Prod.ext (by rw [h1]) rfl

/-- **单圈性（fst 侧）**：面轨道上首分量单射——同一顶点至多一条面 dart。
= SRPRNPL 的 Simple（f ∩ node-轨道(d) = {d}）+ 覆盖件。 -/
private theorem yk8_face_fst_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.1 = d₂.1 → d₁ = d₂ := by
  intro d₁ hd₁ d₂ hd₂ heq
  have hd₁' : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hdarts : d₁ ∈ @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) := (yk2_mem_darts_iff hfan d₁).mpr hd₁'
  have hP : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  have hface : @Hypermap.face (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d₁ = f := by
    have h1 : d₁ ∈ yk2_faceOrbit x V E hfan b := hf ▸ hd₁
    show orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₁ = f
    rw [hf]
    exact orbitMap_eq_of_mem hP h1
  obtain ⟨n, hn⟩ := yk8_mem_node_of_fst hfan hV hd₁'
    (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)) heq.symm
  have hmem : d₂ ∈ @Hypermap.node (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d₁ := ⟨n, hn⟩
  have hsimp := SRPRNPL (x := x) (V := V) (E := E) hfan hconf d₁ hdarts
  rw [hface] at hsimp
  have h2 : d₂ ∈ (@Hypermap.node (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d₁ ∩ f) := ⟨hmem, hd₂⟩
  rw [hsimp, Set.mem_singleton_iff] at h2
  exact h2.symm

/-- **单圈性（snd 侧）**：面轨道上第二分量单射（fst 侧 + faceMap 保持 snd +
σ_w⁻¹ 在邻集上的右逆）。 -/
private theorem yk8_face_snd_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.2 = d₂.2 → d₁ = d₂ := by
  intro d₁ hd₁ d₂ hd₂ hsnd
  have hd₁1 : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hd₂1 : d₂ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)
  -- faceMap 像：同 snd = w，同入 f
  have hfd : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₁
      = (d₁.2, inverseSigmaFan x V E d₁.2 d₁.1) := by
    rw [yk2_apply_faceMap hfan d₁, if_pos hd₁1]
    rfl
  have hfd2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₂
      = (d₂.2, inverseSigmaFan x V E d₂.2 d₂.1) := by
    rw [yk2_apply_faceMap hfan d₂, if_pos hd₂1]
    rfl
  have hcl1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₁ ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd₁)
  have hcl2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₂ ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd₂)
  have hfeq := yk8_face_fst_inj hfan hconf hV b hb f hf _ hcl1 _ hcl2
    (by rw [hfd, hfd2]; simpa using hsnd)
  -- σ_w⁻¹ 相等 ⟹ 原 fst 相等（邻集上 ext σ 的右逆性）
  have hw : d₁.2 = d₂.2 := hsnd
  have hfeq' : (d₁.2, inverseSigmaFan x V E d₁.2 d₁.1)
      = (d₂.2, inverseSigmaFan x V E d₂.2 d₂.1) := by
    rw [← hfd, ← hfd2]
    exact hfeq
  have hinv : inverseSigmaFan x V E d₁.2 d₁.1 = inverseSigmaFan x V E d₁.2 d₂.1 := by
    have h0 := congrArg Prod.snd hfeq'
    rw [← hw] at h0
    exact h0
  -- v_i ∈ setOfEdge w（w := d₁.2）
  have hwE1 : ({d₁.2, d₁.1} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    exact hd₁1
  have hwE2 : ({d₁.2, d₂.1} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    have h2' : ({d₂.1, d₂.2} : Set V3) ∈ E := hd₂1
    rw [← hw] at h2'
    exact h2'
  have hv1S : d₁.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₁.1 hfan).mp hwE1
  have hv2S : d₂.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₂.1 hfan).mp hwE2
  have hperm := permutes_sigma_fan hfan hv1S
  obtain ⟨s, _, hsf⟩ := yk7_finite_surjOf_inj
    (remark_finite_fan1 d₁.2 V E hfan.2.2.1.1) hperm.1 hperm.2.1 d₁.1 hv1S
  have hF1 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₁.1) = d₁.1 :=
    Function.invFun_eq ⟨s, hsf⟩
  obtain ⟨s2, _, hsf2⟩ := yk7_finite_surjOf_inj
    (remark_finite_fan1 d₁.2 V E hfan.2.2.1.1) hperm.1 hperm.2.1 d₂.1 hv2S
  have hF2 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₂.1) = d₂.1 :=
    Function.invFun_eq ⟨s2, hsf2⟩
  have hkey : d₁.1 = d₂.1 := by
    have h0 := congrArg (extensionSigmaFan x V E d₁.2) hinv
    exact hF1.symm.trans (h0.trans hF2)
  exact Prod.ext hkey hsnd

/-- 面 dart 非对角（fst 单射 + 2 < ncard f 下轨道无 (v,v) dart）。 -/
private theorem yk8_fst_ne_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    ∀ d ∈ f, d.1 ≠ d.2 := by
  intro d hd hcon
  have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
  have hfd : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d = (d.1, inverseSigmaFan x V E d.1 d.1) := by
    rw [yk2_apply_faceMap hfan d, if_pos hd1]
    show (d.2, inverseSigmaFan x V E d.2 d.1) = (d.1, inverseSigmaFan x V E d.1 d.1)
    rw [← hcon]
  have hcl : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd)
  have hfix : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d = d :=
    yk8_face_fst_inj hfan hconf hV b hb f hf
      (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d) hcl d hd (by rw [hfd])
  have hP : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  have hfaceD : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d = f := by
    have h1 : d ∈ yk2_faceOrbit x V E hfan b := hf ▸ hd
    rw [hf]
    exact orbitMap_eq_of_mem hP h1
  rw [orbitMap_eq_singleton hfix] at hfaceD
  have h1c : f.ncard = 1 := by rw [← hfaceD, Set.ncard_singleton]
  omega

/-- faceMap 值形状（dart1 上）：`faceMap e = (e.2, σ⁻¹_{e.2} e.1)`，
故第二分量 = e.1、第一分量 = e.2。 -/
private theorem yk8_faceMap_val {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {e : V3 × V3} (he : e ∈ dart1OfFan V E) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) e
      = (e.2, inverseSigmaFan x V E e.2 e.1) := by
  rw [yk2_apply_faceMap hfan e, if_pos he]
  rfl

/-- 面轨道内 dart 的 faceMap-逆：仍在面轨道，且第二分量 = 原 dart 的第一分量。 -/
private theorem yk8_symm_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) {d : V3 × V3} (hd : d ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d ∈ f
      ∧ ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d).2 = d.1 := by
  have hs1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_symm_closure hfan (hf ▸ hd)
  have he1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hs1)
  refine ⟨hs1, ?_⟩
  have happ : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) ((@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)).symm d) = d :=
    Equiv.apply_symm_apply _ _
  rw [yk8_faceMap_val hfan he1] at happ
  exact (congrArg Prod.fst happ.symm).symm

/-- **f 与 reverse f 不交**（checkpoint 3 前置①；单圈性两侧 + 2 < ncard f）。 -/
private theorem yk8_face_inter_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    f ∩ (fun d : V3 × V3 => (d.2, d.1)) '' f = ∅ := by
  by_contra hcon
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hcon
  have hz2 : z ∈ (fun d : V3 × V3 => (d.2, d.1)) '' f := hz.2
  simp only [Set.mem_image] at hz2
  obtain ⟨y, hy, hd⟩ := hz2
  have hdF : (y.2, y.1) ∈ f := by
    rw [hd]
    exact hz.1
  by_cases hdiag : y.1 = y.2
  · exact yk8_fst_ne_snd hfan hconf hV b hb f hf hk y hy hdiag
  -- 前驱 dart 的第二分量 = (y.2,y.1).1 = y.2 = y 的第二分量 ⟹ 前驱 = y
  have hsy := yk8_symm_snd hfan b hb f hf hdF
  have hinv : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (y.2, y.1) = y := by
    refine yk8_face_snd_inj hfan hconf hV b hb f hf _ hsy.1 y hy ?_
    rw [hsy.2]
  have hstep : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) y = (y.2, y.1) := by
    have h0 := congrArg (@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) hinv
    rw [Equiv.apply_symm_apply] at h0
    exact h0.symm
  -- faceMap (y.2,y.1) 与 y 同首分量 y.1 ⟹ faceMap² y = y
  have hP : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  have hcl2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (y.2, y.1) ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hdF)
  have hfix2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (y.2, y.1) = y :=
    yk8_face_fst_inj hfan hconf hV b hb f hf _ hcl2 y hy (by
      have hdF1 : (y.2, y.1) ∈ dart1OfFan V E :=
        yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hdF)
      rw [yk8_faceMap_val hfan hdF1])
  have hfix : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) ((@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) y) = y := by
    rw [hstep]
    exact hfix2
  have hpow2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) ^ 2) y = y := by
    rw [pow_two, Equiv.Perm.mul_apply]
    exact hfix
  have hyc : y ∈ f := hy
  have horb : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) y = f := by
    have h1 : y ∈ yk2_faceOrbit x V E hfan b := hf ▸ hyc
    rw [hf]
    exact orbitMap_eq_of_mem hP h1
  have h2orb : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) y = {y, (y.2, y.1)} := by
    rw [orbit_cyclic (f := @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (x := y) (m := 2) (by decide) hpow2]
    ext w
    simp only [Set.mem_image, Set.mem_singleton_iff, Set.mem_insert_iff,
      Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hke⟩
      rcases Nat.lt_or_ge k 2 with h2k | h2k
      · rcases Nat.lt_or_ge k 1 with h1k | h1k
        · have hk0 : k = 0 := by omega
          rw [hk0] at hke
          simp only [pow_zero, Equiv.Perm.one_apply] at hke
          left
          exact hke.symm
        · have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hke
          right
          exact hke.symm.trans hstep
      · exact absurd hk (by omega)
    · rintro (rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, by rw [pow_one]; exact hstep⟩
  have hyd : y ≠ (y.2, y.1) := by
    intro he
    exact hdiag (congrArg Prod.snd he).symm
  have hcard2 : f.ncard = 2 := by
    rw [← horb, h2orb, Set.ncard_insert_of_notMem
      (by intro hme; exact hyd (Set.mem_singleton_iff.mp hme)),
      Set.ncard_singleton]
  omega

/-- **ncard vPrime 下半**：`ncard f ≤ ncard vPrime`（fst 单射下 f = fst″f ⊆
vPrime）。与 AE 上半 `yk6_ncard_vPrime_le` 拼接成等式。 -/
private theorem yk8_ncard_f_le_vPrime {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) : f.ncard ≤ (vPrime_p2 V f).ncard := by
  have hfin : f.Finite := by
    rw [hf]
    exact orbitMap_finite
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)) b
  have hsub1 : Set.InjOn (fun d : V3 × V3 => d.1) f :=
    fun c hc e he heq => yk8_face_fst_inj hfan hconf hV b hb f hf c hc e he heq
  have hcard : ((fun d : V3 × V3 => d.1) '' f).ncard = f.ncard :=
    Set.InjOn.ncard_image hsub1
  have hsub2 : (fun d : V3 × V3 => d.1) '' f ⊆ vPrime_p2 V f := by
    rintro v ⟨w, hw, hwv⟩
    rw [← hwv]
    exact ⟨(yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hw))).1, ⟨w.2, hf ▸ hw⟩⟩
  have h2 : ((fun d : V3 × V3 => d.1) '' f).ncard ≤ (vPrime_p2 V f).ncard :=
    Set.ncard_le_ncard hsub2
      (Set.Finite.subset hV (yk6_vPrime_subset (V := V) f))
  rw [hcard] at h2
  exact h2

/-- ncard vPrime = ncard f（单圈性下的 LOFA_IMP_CARD_FF_V_EQ 内容：
AE 上半 + 本波下半）。 -/
private theorem yk8_ncard_vPrime_eq {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) :
    (vPrime_p2 V f).ncard = f.ncard :=
  le_antisymm (yk6_ncard_vPrime_le hfan b hb f hf)
    (yk8_ncard_f_le_vPrime hfan hconf hV b hb f hf)

/-- **ncard vPrime 下半（装配形）**：`4 ≤ ncard f`（tau4/5/6 章 dartsK 供给）
时 `4 ≤ ncard vPrime`。 -/
private theorem yk8_four_le_ncard_vPrime {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 4 ≤ f.ncard) :
    4 ≤ (vPrime_p2 V f).ncard := by
  rw [yk8_ncard_vPrime_eq hfan hconf hV b hb f hf]
  exact hk

/-! ### 9j.2 checkpoint 3 前置：受限邻域恰二元素、σ′ 对合、darts′ 基数 2k。
（HOL DIH_K_HYP_E_PRIME / FF_DISJOINT_ITS_IMAGE_CARD_EQ 的 Lean 折算原料：
单圈性 + 2 < ncard f 之后全部为轨道簿记。） -/

/-- 受限邻域恰两元素：每个面顶点 v 的 N′(v) = {succ_v, pred_v}，succ ≠ pred
（单圈性两侧 + 2 < ncard f）。 -/
private theorem yk8_setOfEdge_ePrime_two {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (v : V3) (hv : v ∈ vPrime_p2 V f) :
    ∃ p s : V3, p ≠ s ∧ p ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ s ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ ∀ u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f), u = p ∨ u = s := by
  obtain ⟨-, w, hw⟩ := Set.mem_setOf_eq.mp hv
  have hd : (v, w) ∈ f := hw
  have hsy := yk8_symm_snd hfan b hb f hf hd
  have hwV : w ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd))).2
  have hsV : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (v, w)).1 ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb
        (by exact yk2_faceOrbit_symm_closure hfan (hf ▸ hd)))).1
  -- 前驱 dart 的显式形：(s, v) ∈ f，其中 s := (faceMap⁻¹ (v,w)).1
  have hsdart : (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (v, w)).1, v) ∈ f := by
    have hpair : (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm (v, w)).1, v)
        = (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan)).symm (v, w) := by
      apply Prod.ext
      · rfl
      · exact hsy.2.symm
    rw [hpair]
    exact hsy.1
  -- succ ≠ pred：相等时 (v,w) 与 (w,v) 同在 f，落入 f ∩ swap″f
  have hpne : w ≠ ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (v, w)).1 := by
    intro heq
    have hsw' : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm (v, w)).1 = w := heq.symm
    have hwv : (w, v) ∈ f := by
      rw [← hsw']
      exact hsdart
    have hdis := yk8_face_inter_swap hfan hconf hV b hb f hf hk
    have hmem : (v, w) ∈ f ∩ ((fun d : V3 × V3 => (d.2, d.1)) '' f) :=
      Set.mem_inter hd (show (v, w) ∈ (fun d : V3 × V3 => (d.2, d.1)) '' f from
        ⟨(w, v), hwv, rfl⟩)
    rw [hdis] at hmem
    exact (Set.mem_empty_iff_false _).mp hmem
  have hch := yk2_setOfEdge_ePrime_eq hfan b hb f hf v
  refine ⟨w, ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan)).symm (v, w)).1, hpne, ?_, ?_, ?_⟩
  · rw [hch]
    exact ⟨hwV, Or.inl hd⟩
  · rw [hch]
    exact ⟨hsV, Or.inr hsdart⟩
  · intro u hu
    obtain ⟨-, hd'⟩ := Set.mem_setOf_eq.mp (hch ▸ hu)
    rcases hd' with hd' | hd'
    · have h2 := yk8_face_fst_inj hfan hconf hV b hb f hf (v, u) hd' (v, w) hd rfl
      exact Or.inl (congrArg Prod.snd h2)
    · have h2 := yk8_face_snd_inj hfan hconf hV b hb f hf (u, v) hd'
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan)).symm (v, w)) hsy.1 (by rw [hsy.2])
      exact Or.inr (congrArg Prod.fst h2)

/-- σ′ 在面顶点的受限邻域上为二元交换：σ′ u ≠ u 且 σ′(σ′ u) = u
（SIGMA_FAN + 二元素集）。 -/
private theorem yk8_sigmaPrime_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u ≠ u
      ∧ sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v
          (sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
  obtain ⟨p, s, hps, hpS, hsS, htwo⟩ :=
    yk8_setOfEdge_ePrime_two hfan hconf hV b hb f hf hk v hv
  have hneP : setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {p} := by
    intro hcon
    have h1 : s ∈ ({p} : Set V3) := hcon ▸ hsS
    exact hps (Set.mem_singleton_iff.mp h1).symm
  have hneS : setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {s} := by
    intro hcon
    have h1 : p ∈ ({s} : Set V3) := hcon ▸ hpS
    exact hps.symm (Set.mem_singleton_iff.mp h1).symm
  -- σ′ p = s、σ′ s = p
  have hσp : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v p = s := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN hneP hfan' hpS
    rcases htwo _ hσS with h | h
    · exact absurd h hσne
    · exact h
  have hσs : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v s = p := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN hneS hfan' hsS
    rcases htwo _ hσS with h | h
    · exact h
    · exact absurd h hσne
  rcases htwo u hu with hu' | hu'
  · refine ⟨by rw [hu', hσp]; exact Ne.symm hps, ?_⟩
    rw [hu', hσp, hσs]
  · refine ⟨by rw [hu', hσs]; exact hps, ?_⟩
    rw [hu', hσs, hσp]

/-- swap 像的基数 = f 的基数。 -/
private theorem yk8_swap_image_ncard {f : Set (V3 × V3)} :
    ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard = f.ncard :=
  Set.InjOn.ncard_image
    (fun a _ b _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))

/-- **受限 dartset 基数**：dart1(vPrime, ePrime) 的 ncard = 2 · ncard f
（f ⊔ swap″f 不交分解，checkpoint 3 的 card = 2k 合取）。 -/
private theorem yk8_dart1_ePrime_ncard {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    (dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)).ncard = 2 * f.ncard := by
  have hU : dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      = f ∪ (fun d : V3 × V3 => (d.2, d.1)) '' f :=
    yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  have hdisj : f ∩ (fun d : V3 × V3 => (d.2, d.1)) '' f = ∅ :=
    yk8_face_inter_swap hfan hconf hV b hb f hf hk
  have hfin : f.Finite := by
    rw [hf]
    exact orbitMap_finite
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)) b
  have hfin2 : ((fun d : V3 × V3 => (d.2, d.1)) '' f).Finite :=
    Set.Finite.image (fun d : V3 × V3 => (d.2, d.1)) hfin
  have hdisj' : Disjoint f ((fun d : V3 × V3 => (d.2, d.1)) '' f) := by
    rw [Set.disjoint_left]
    intro a ha hab
    have h2 : a ∈ f ∩ ((fun d : V3 × V3 => (d.2, d.1)) '' f) := Set.mem_inter ha hab
    rw [hdisj] at h2
    exact (Set.mem_empty_iff_false a).mp h2
  have hkey : ((f ∪ (fun d : V3 × V3 => (d.2, d.1)) '' f)).encard
      = f.encard + ((fun d : V3 × V3 => (d.2, d.1)) '' f).encard := by
    rw [Set.encard_union_eq hdisj']
  calc (dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)).ncard
      = ENat.toNat (f ∪ (fun d : V3 × V3 => (d.2, d.1)) '' f).encard := by
        rw [hU, Set.ncard_def]
    _ = ENat.toNat (f.encard + ((fun d : V3 × V3 => (d.2, d.1)) '' f).encard) := by
        rw [hkey]
    _ = ENat.toNat f.encard + ENat.toNat ((fun d : V3 × V3 => (d.2, d.1)) '' f).encard := by
        refine ENat.toNat_add ?_ ?_
        · exact ne_of_eq_of_ne (Set.Finite.cast_ncard_eq hfin).symm
            (ENat.coe_ne_top f.ncard)
        · exact ne_of_eq_of_ne (Set.Finite.cast_ncard_eq hfin2).symm
            (ENat.coe_ne_top ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard)
    _ = f.ncard + ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard := by
        rw [Set.ncard_def, Set.ncard_def]
    _ = f.ncard + f.ncard := by rw [yk8_swap_image_ncard]
    _ = 2 * f.ncard := by ring

/-- 受限超图的 dart 集基数（Finset 层）。 -/
private theorem yk8_Hdarts_card {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')).card
      = 2 * f.ncard := by
  have hcoe : (↑(@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')) : Set (V3 × V3))
      = dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := yk2_darts_coe hfan'
  rw [← Set.ncard_coe_finset, hcoe, yk8_dart1_ePrime_ncard hfan hconf hV b hb f hf hk]

/-! ### 9j.3 checkpoint 3 · Dih2k 帽石波（受限超图 H′ 的轨道结构与 HasOrders）。
本波钉定 x := 0（装配上下文 LocalFan 的 apex）。 -/

variable {V : Set V3} {E : Set (Set V3)}

/-- N′ 上 invFun(ext σ′) 的显式值 = σ′（σ′ 二元交换 + ext-on-N +
yk7_invFun_eq_of_apply 值形式）。 -/
private theorem yk8_invFun_eq_sigmaPrime (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u
      = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u := by
  obtain ⟨hσne, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' v hv u hu
  have hperm := permutes_sigma_fan hfan' hu
  have hmem : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u
      ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) := sigma_fan_in_setOfEdge hfan' hu
  have hext : extensionSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v
      (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
    rw [extensionSigmaFan, if_neg (not_not.mpr hmem)]
    exact hσσ
  exact yk7_invFun_eq_of_apply hperm.1 hperm.2.1 hperm.2.2 hmem hu hext

/-- 受限 dart 的面 Map 值（dart1′ 上）。 -/
private theorem yk8_HfaceMap_val (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      = (d.2, inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.2 d.1) := by
  rw [yk2_apply_faceMap hfan' d, if_pos hd]
  rfl

/-- 受限 dart 的 node Map 值（dart1′ 上）。 -/
private theorem yk8_HnodeMap_val (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      = (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2) := by
  rw [yk2_apply_nodeMap hfan' d, if_pos hd]
  rfl

/-- **checkpoint 3 前置②**：受限 node Map 在面轨道上的像 = swap 像
（nodeMap(f d) = swap(f′⁻¹ d) 双向；单圈性 + 2 < ncard f）。 -/
private theorem yk8_nodePrime_image_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    (fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) '' f
      = (fun d : V3 × V3 => (d.2, d.1)) '' f := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have hbE : ({b.1, b.2} : Set V3) ∈ E := hb
    have hbf : (b.1, b.2) ∈ f := by
      have h0 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
      exact hf ▸ h0
    exact Set.mem_setOf_eq.mpr ⟨b.1, b.2, rfl, hbE, hbf⟩
  have hf' : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hf' ▸ hz, fun hz => hf'.symm ▸ hz⟩
  -- 面轨道 dart 落在 dart1′
  have hsub1 : ∀ d ∈ f, d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := fun d hd =>
    yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff' d).mp hd)
  have hfclosure : ∀ d ∈ f, (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d ∈ f := by
    intro d hd
    exact (hiff' _).mpr (yk2_faceOrbit_closure hfan' ((hiff' d).mp hd))
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun d hd => ?_)
    (Set.image_subset_iff.2 fun y hy => ?_)
  · -- ⊆：nodeMap d = swap(faceMap⁻¹ d)（前驱第一分量 = σ′ 后继）
    have hd1 := hsub1 d hd
    have hvN : d.2 ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) :=
      (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2 hfan').mp hd1
    have hvV : d.1 ∈ vPrime_p2 V f := ⟨(yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd))).1, ⟨d.2, hf ▸ hd⟩⟩
    have hsym := yk8_symm_snd hfan' b hbb f hf' hd
    have hsym1 := hsub1 _ hsym.1
    have hfaceEq : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d) = d :=
      Equiv.apply_symm_apply _ _
    rw [yk8_HfaceMap_val hfan' (hsub1 _ hsym.1), hsym.2] at hfaceEq
    -- hfaceEq : (d.1, invFun-ext(σ′_{d.1}) (symm d).1) = d
    have hprod := congrArg Prod.snd hfaceEq
    -- invFun-ext(σ′_{d.1}) (symm d).1 = d.2
    have hzN : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1
        ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
      refine (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1 hfan').mp ?_
      have h2 : ({((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
            (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1,
            ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
              (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).2} : Set V3)
          ∈ ePrime_p2 E f := hsub1 _ hsym.1
      rw [Set.pair_comm, hsym.2] at h2
      exact h2
    have hvalZ := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' d.1 hvV
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1 hzN
    -- hprod 经右逆值化：σFan d.1 ((symm d).1) = d.2；与 σ′ 对合夹出 (symm d).1 = σFan d.1 d.2
    have hprod2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
        (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1) = d.2 := by
      rw [← hvalZ]; exact hprod
    have hswapd2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
        (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2) = d.2 :=
      (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvV d.2 hvN).2
    have hN1 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2
        ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := sigma_fan_in_setOfEdge hfan' hvN
    have hkey : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2
        = (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1) :=
      mono_sigma_fan hfan' hN1 hzN (hswapd2.trans hprod2.symm)
    refine ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d, hsym.1, ?_⟩
    show (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).2,
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1)
        = (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
    rw [hsym.2, ← hkey, yk8_HnodeMap_val hfan' hd1]
  · -- ⊇：swap y = nodeMap(faceMap y)（σ′∘invFun-ext 右逆于 N′）
    have hy1 := hsub1 y hy
    have hyV : y.2 ∈ vPrime_p2 V f := by
      rw [hf]
      exact yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)
    have hyN : y.1 ∈ setOfEdge y.2 (vPrime_p2 V f) (ePrime_p2 E f) := by
      refine (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1 hfan').mp ?_
      rw [Set.pair_comm]
      exact hy1
    have hinv := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN
    have hσσ : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2
        (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1) = y.1 :=
      (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN).2
    have hcl := hfclosure y hy
    have hcl1 := hsub1 _ hcl
    have h2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y
        = (y.2, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1) := by
      rw [yk8_HfaceMap_val hfan' hy1, hinv]
    refine ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y, hcl, ?_⟩
    show (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y) = (y.2, y.1)
    rw [yk8_HnodeMap_val hfan' hcl1, h2, hσσ]

/-! ### 9j.4 checkpoint 3 · Dih2k 收口：前驱值、交换关系、HasOrders×3、合取二、帽石。 -/

/-- 受限面轨道 dart 的前驱第一分量 = σ′ 后继（单圈性 + 2 < ncard f）。 -/
private theorem yk8_symm_fst_eq (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1
      = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have hbE : ({b.1, b.2} : Set V3) ∈ E := hb
    have hbf : (b.1, b.2) ∈ f := by
      have h0 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
      exact hf ▸ h0
    exact Set.mem_setOf_eq.mpr ⟨b.1, b.2, rfl, hbE, hbf⟩
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hfe ▸ hz, fun hz => hfe.symm ▸ hz⟩
  have hy1 : y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff' y).mp hy)
  have hyV : y.2 ∈ vPrime_p2 V f := by
    rw [hf]
    exact yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)
  have hyN1 : y.2 ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) :=
    (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hvY : y.1 ∈ vPrime_p2 V f :=
    ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hy))).1,
      ⟨y.2, hf ▸ hy⟩⟩
  have hsym1 : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y)
      ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_faceOrbit_subset_dart1 hfan' b hbb
      (yk2_faceOrbit_symm_closure hfan' ((hiff' y).mp hy))
  have hsy2 : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2 = y.1 :=
    (yk8_symm_snd hfan' b hbb f hfe hy).2
  have hzN : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1
      ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
    refine (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1 hfan').mp ?_
    have h2 : ({((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1,
          ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
            (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2} : Set V3)
        ∈ ePrime_p2 E f := hsym1
    rw [hsy2, Set.pair_comm] at h2
    exact h2
  have hvalY := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1 hvY
    ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1 hzN
  have hfaceEq : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y) = y :=
    Equiv.apply_symm_apply _ _
  rw [yk8_HfaceMap_val hfan' hsym1, hsy2, hvalY] at hfaceEq
  -- hfaceEq : (y.1, σFan y.1 ((symm y).1)) = y
  have hsnd : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
      (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1) = y.2 :=
    congrArg Prod.snd hfaceEq
  have hswap2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
      (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2) = y.2 :=
    (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.1 hvY y.2 hyN1).2
  have hN1 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2
      ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) := sigma_fan_in_setOfEdge hfan' hyN1
  exact mono_sigma_fan hfan' hzN hN1 (hsnd.trans hswap2.symm)

/-- 交换关系（面轨道上）：faceMap′(swap y) = swap(faceMap′⁻¹ y)。 -/
private theorem yk8_comm_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((fun z : V3 × V3 => (z.2, z.1)) y)
      = (fun z : V3 × V3 => (z.2, z.1))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y) := by
  have hy1 : y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have h0 : y ∈ yk2_faceOrbit 0 V E hfan b := hf ▸ hy
    have h1 := yk2_face_dart_mem_ePrime hfan b hb h0
    rw [← hf] at h1
    exact h1
  have hswapd : ((fun z : V3 × V3 => (z.2, z.1)) y)
      ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := yk2_mem_dart1_pair_comm hy1
  have hyN1 : y.2 ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) :=
    (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hval := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1
    (by
      rw [hf]
      exact yk2_face_fst_mem_vPrime hfan b hb (hf ▸ hy)) y.2 hyN1
  have hsfst := yk8_symm_fst_eq hfan hconf hV b hb f hf hk hfan' hy
  show (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((fun z : V3 × V3 => (z.2, z.1)) y)
      = (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2,
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1)
  rw [yk8_HfaceMap_val hfan' hswapd,
    show ((fun z : V3 × V3 => (z.2, z.1)) y).2 = y.1 from rfl, hval,
    show ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2 = y.1 from
      (yk8_symm_snd hfan' b
        (by
          have h1 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
          have h0 := yk2_face_dart_mem_ePrime hfan b hb h1
          exact hf ▸ h0) f
        (yk7_FF_eq_faceOrbit hfan b hb f hf).symm hy).2,
    hsfst]

/-! **NEEDS（9j.4 残差，Lane AJ 2026-10-23 诚实止步记账）**：Dih2k 帽石
`Dih2k (hypermapOfFan 0 vPrime ePrime hfan') f.ncard` 尚差四件簿记：
①HasOrders edge 2：e′² = 1（yk2_edgeMap_involutive hfan' 直接给）+ e′ ≠ 1
（b ∈ 受限 dart1 非对角——b.1 ≠ b.2 由 yk8_face_fst_inj + 2 < ncard f 的
对角-排除论证：b 对角 ⟹ faceMap b = b（fst 单射）⟹ orbit(b) = {b} ⟹
ncard f = 1 矛盾）；②HasOrders node 2：n′² = 1（d ∈ dart1′ 处
yk8_HnodeMap_val 两次 + yk8_sigmaPrime_swap.2；d ∉ 处 if_neg 两次）+
n′ ≠ 1（nodeMap b = (b.1, σFan b.1 b.2) ≠ b ⟸ sigmaPrime_swap.1）；
③orbit′(swap b) = swap″f（⊆：swap″f 的 f′-不变性 f′(swap y) =
swap(faceMap′⁻¹ y)（faceMap′⁻¹ y = symm y 由 preimage 唯一性）+
⊇：swap(f′^m b) = (f′⁻¹)^m(swap b) 归纳）；④HasOrders face k：
f′^k = 1（d ∈ f 轨道平移 + d ∈ swap″f 经 ③；f′^i ≠ 1 经
orbitMap_pow_inj 于 ncard(orbit′ b) = k）与 union-合取二
（d ∈ f 支已由 yk7_FF_eq_faceOrbit + yk8_nodePrime_image_swap +
yk2_dart1_ePrime_eq_union_swap 就绪；d ∈ swap″f 支经 ③）。
全部为 9j.0-9j.3 已证件的纯簿记拼装，无新几何。 -/

/-! ### 9k. ykit9 波（Lane AQ 2026-10-23）：9j.4 四件簿记残差收官。

AJ 记账的四件（上方 9j.4 块尾 NEEDS ①-④）逐条闭合：
①HasOrders edge 2（yk9_edge_hasOrders）；
②HasOrders node 2（yk9_node_sq_apply + yk9_node_hasOrders）；
③orbit′(swap y) = swap″f（yk9_iterate_swap_abstract + yk9_face_swap_iterate +
yk9_orbit_swap_image）；
④HasOrders face k + 合取二 + 帽石（yk9_face_hasOrders +
yk9_nodePrime_image_swapImage + yk9_dih2k_union + yk9_Dih2k）。
全部为 §9j.0-9j.4 已证件的纯簿记拼装，无新几何。记号：V′ := vPrime_p2 V f、
E′ := ePrime_p2 E f、H′ := hypermapOfFan 0 V′ E′ hfan′、fc := H′.faceMap、
n′ := H′.nodeMap、e′ := H′.edgeMap、swap d = (d.2, d.1)。

关键簿记路线（沉淀）：
- n′² = 1 的中间 dart 留域由 nodeMap_permutes（PermutesOn.apply_mem）白给；
- ③⊇ 走 swap∘fc = fc⁻¹∘swap（yk8_comm_swap 在 fc z 处的换位形）的望远镜
  + PermutesOn.orbitMap_symm（逆生成同轨道）；
- ④ f′^k = 1 逐点走 PermutesOn.pow_ncard_orbitMap_apply_self 于
  orbit(fc·) = f / = swap″f（后者经 ③ + yk8_swap_image_ncard）；
  f′^i ≠ 1 走 orbitMap_pow_inj 于 orbit′ b = f（yk7_FF_eq_faceOrbit）；
- 合取二 swap 侧 n′″swap″f = f 经 yk8_nodePrime_image_swap +
  Set.image_image + n′² = 1 的像-回卷。
装配注意（对齐 AJ §4）：SRPRNPL 消费 conformingFan，LpFan 只有
FullySurrounded——fully_surrounded_imp_conforming 桥移植仍是装配前置
（不在本波范围）。 -/

/-- 基 dart b 的落位簿记：b ∈ 受限 dart1、(b.1, b.2) ∈ f、b.1 ∈ vPrime、
b.2 ∈ 受限邻集（①② 的共同前置）。 -/
private theorem yk9_base_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ (b.1, b.2) ∈ f
      ∧ b.1 ∈ vPrime_p2 V f
      ∧ b.2 ∈ setOfEdge b.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbE : ({b.1, b.2} : Set V3) ∈ E := hb
  have hbf : (b.1, b.2) ∈ f := by
    have h0 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
    exact hf ▸ h0
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    Set.mem_setOf_eq.mpr ⟨b.1, b.2, rfl, hbE, hbf⟩
  have hbV := yk2_dart_fst_snd_mem_V hfan hb
  refine ⟨hbb, hbf, ⟨hbV.1, ⟨b.2, hbf⟩⟩, ?_⟩
  exact (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2 hfan').mp hbb

/-- 受限 dart 的两端落位：d ∈ dart1′ → d.1 ∈ vPrime ∧ d.2 ∈ setOfEdge d.1 V′ E′
（② 的 σ′-前提；第一支经面轨道两端簿记，第二支经 swap-分支）。 -/
private theorem yk9_dart1_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    d.1 ∈ vPrime_p2 V f ∧ d.2 ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk9_base_ctx hfan b hb f hf hfan').1
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  refine ⟨?_, (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2
    hfan').mp hd⟩
  have hd2 : d ∈ f ∪ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
    rw [← hU]
    exact hd
  rcases hd2 with hdm | ⟨y, hy, hdy⟩
  · exact (yk2_dart_fst_snd_mem_V hfan' hd).1
  · rw [hf, ← hdy]
    exact yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)

/-- 件① HasOrders edge 2：e′² = 1（edgeMap 对合）且 e′ ≠ 1（基 dart 非对角：
e′ b = (b.2, b.1) ≠ b 由单圈性对角-排除 yk8_fst_ne_snd）。 -/
private theorem yk9_edge_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (@Hypermap.edgeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) 2 := by
  obtain ⟨hbb, hbf, -, -⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨?_, ?_⟩
  · intro i h0i hik
    have hi : i = 1 := by omega
    rw [hi, pow_one]
    intro hcon
    have hap : (@Hypermap.edgeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = (b.2, b.1) := by
      rw [yk2_apply_edgeMap hfan' b, if_pos hbb]
      rfl
    have h1 : b = (b.2, b.1) := by
      rw [← hap, hcon]
      exact (Equiv.Perm.one_apply b).symm
    exact (yk8_fst_ne_snd hfan hconf hV b hb f hf hk b hbf)
      (congrArg Prod.snd h1.symm)
  · rw [pow_two]
    exact yk2_edgeMap_involutive hfan'

/-- 件② 主步：n′(n′ d) = d（d ∈ 受限 dart1；中间 dart 留域经
nodeMap_permutes 白给，两次 HnodeMap_val + σ′ 对合）。 -/
private theorem yk9_node_sq_apply (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = d := by
  have hN' := @Hypermap.nodeMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  have hdarts : d ∈ @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') :=
    (yk2_mem_darts_iff hfan' d).mpr hd
  have hdn : (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk2_mem_darts_iff hfan' _).mp (PermutesOn.apply_mem hN' hdarts)
  obtain ⟨hvN, hdN⟩ := yk9_dart1_ctx hfan b hb f hf hfan' hd
  obtain ⟨-, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvN d.2 hdN
  rw [yk8_HnodeMap_val hfan' hdn, yk8_HnodeMap_val hfan' hd]
  show (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
    (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2)) = d
  rw [hσσ]

/-- 件② HasOrders node 2：n′² = 1（平方件）且 n′ ≠ 1（n′ b =
(b.1, σ′ b.1 b.2) ≠ b ⟸ σ′ 非平凡）。 -/
private theorem yk9_node_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) 2 := by
  obtain ⟨hbb, -, hb1v, hb2N⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨?_, Equiv.Perm.ext fun d => ?_⟩
  · intro i h0i hik
    have hi : i = 1 := by omega
    rw [hi, pow_one]
    intro hcon
    have hap := yk8_HnodeMap_val hfan' hbb
    have h1 : b = (b.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2) := by
      rw [← hap, hcon]
      exact (Equiv.Perm.one_apply b).symm
    exact (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' b.1 hb1v b.2 hb2N).1
      (congrArg Prod.snd h1.symm)
  · show (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · exact yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan' hd
    · rw [yk2_apply_nodeMap hfan' d, if_neg hd]
      rw [yk2_apply_nodeMap hfan' d, if_neg hd]

/-- 抽象望远镜：sw∘fc = fc⁻¹∘sw 于 fc-封闭集 f 上时
sw(fc^j y) = fc⁻ʲ(sw y)（任意置换 fc 与映射 sw）。 -/
private theorem yk9_iterate_swap_abstract {α : Type*} [DecidableEq α]
    {fc : Equiv.Perm α} {f : Set α} {sw : α → α} {y : α}
    (hy : y ∈ f) (hcl : ∀ z ∈ f, fc z ∈ f)
    (hcomm : ∀ z ∈ f, sw (fc z) = fc.symm (sw z)) (j : ℕ) :
    sw ((fc ^ j) y) = (fc.symm ^ j) (sw y) := by
  have hmem : ∀ m : ℕ, (fc ^ m) y ∈ f := by
    intro m
    induction m with
    | zero => exact hy
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hcl _ ih
  induction j with
  | zero => simp
  | succ m ih =>
    calc sw ((fc ^ (m + 1)) y) = sw (fc ((fc ^ m) y)) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
      _ = fc.symm (sw ((fc ^ m) y)) := hcomm _ (hmem m)
      _ = (fc.symm ^ (m + 1)) (sw y) := by
          rw [pow_succ', Equiv.Perm.mul_apply, ih]

/-- ③ 主步（望远镜）：swap(fc^j y) = fc⁻ʲ(swap y)（y ∈ f；交换关系
yk8_comm_swap 在 fc z 处的换位形）。 -/
private theorem yk9_face_swap_iterate (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) (j : ℕ) :
    ((fun z : V3 × V3 => (z.2, z.1))
        (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) ^ j) y)
      = (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm ^ j)
        ((fun z : V3 × V3 => (z.2, z.1)) y))) := by
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f)
      (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hfe ▸ hz, fun hz => hfe.symm ▸ hz⟩
  have hcl : ∀ z ∈ f, (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z ∈ f := fun z hz =>
    (hiff' _).mpr (yk2_faceOrbit_closure hfan' ((hiff' z).mp hz))
  have hcomm : ∀ z ∈ f, ((fun t : V3 × V3 => (t.2, t.1))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z))
      = (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm
        ((fun t : V3 × V3 => (t.2, t.1)) z) := by
    intro z hz
    have h1 := yk8_comm_swap hfan hconf hV b hb f hf hk hfan'
      (hcl z hz)
    apply Equiv.injective
    rw [h1, Equiv.apply_symm_apply]
    rw [show (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z) = z from
      Equiv.apply_symm_apply _ z]
  exact yk9_iterate_swap_abstract (fc := @Hypermap.faceMap (V3 × V3)
    (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) (f := f)
    (sw := fun z : V3 × V3 => (z.2, z.1)) hy hcl hcomm j

/-- 件③ 受限面轨道的 swap 像 = 反向轨道：orbit′(swap y) = swap″f（y ∈ f）。
⊆ 走 swap″f 的 fc-封闭性（交换关系 + yk8_symm_snd 前驱回 f）；
⊇ 走望远镜 + PermutesOn.orbitMap_symm。 -/
private theorem yk9_orbit_swap_image (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((fun z : V3 × V3 => (z.2, z.1)) y)
      = (fun z : V3 × V3 => (z.2, z.1)) '' f := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hP := @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  refine Set.Subset.antisymm ?_ ?_
  · -- ⊆：swap″f fc-封闭 + swap y ∈ swap″f
    have hmem0 : ((fun z : V3 × V3 => (z.2, z.1)) y)
        ∈ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := ⟨y, hy, rfl⟩
    have hcl' : ∀ d ∈ ((fun z : V3 × V3 => (z.2, z.1)) '' f),
        (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
          ∈ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
      rintro d ⟨w, hw, rfl⟩
      have hs := yk8_symm_snd hfan' b hbb f hfe hw
      exact ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm w, hs.1,
        (yk8_comm_swap hfan hconf hV b hb f hf hk hfan' hw).symm⟩
    intro z hz
    obtain ⟨n, hn⟩ := hz
    rw [← hn]
    exact yk2_orbit_subset_of_closed hmem0 hcl' n
  · -- ⊇：swap(fc^m y) = fc⁻ᵐ(swap y) ∈ orbit fc⁻¹ = orbit fc
    have h2 : y ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
      hfe ▸ hy
    have horbY : orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y = f := by
      have h3 : orbitMap (@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y
          = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
        orbitMap_eq_of_mem hP h2
      rw [← hfe] at h3
      exact h3
    have hsymm := PermutesOn.orbitMap_symm hP
      ((fun z : V3 × V3 => (z.2, z.1)) y)
    intro w hw
    obtain ⟨y', hy', hdy'⟩ := hw
    obtain ⟨m, hm⟩ : y' ∈ orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y := by
      rw [horbY]
      exact hy'
    rw [← hdy', ← hm, yk9_face_swap_iterate hfan hconf hV b hb f hf hk hfan' hy m]
    rw [← hsymm]
    exact pow_apply_mem_orbitMap
      (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm m
      ((fun z : V3 × V3 => (z.2, z.1)) y)

/-- 件④ HasOrders face k：f′^k = 1（d ∈ f 走 pow_ncard 于 orbit = f；
d ∈ swap″f 走 ③ + yk8_swap_image_ncard；d ∉ dart1′ 走恒等）且
f′^i ≠ 1（0 < i < k；orbitMap_pow_inj 于 orbit′ b = f）。 -/
private theorem yk9_face_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) f.ncard := by
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hP := @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  have horbb : orbitMap (@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = f := hfe.symm
  refine ⟨?_, Equiv.Perm.ext fun d => ?_⟩
  · intro i h0i hik hcon
    have hnc : i < (orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b).ncard := by
      rw [horbb]
      exact hik
    exact orbitMap_pow_inj hP (x := b) (a := 0) (b := i) h0i hnc
      (by rw [hcon]; simp)
  · show (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) ^ f.ncard) d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
      have hdU : d ∈ f ∪ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
        rw [← hU]
        exact hd
      rcases hdU with hdm | ⟨y, hy, hdy⟩
      · have hdb : d ∈ orbitMap (@Hypermap.faceMap (V3 × V3)
            (fun a b' => instDecidableEqProd a b')
            (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b := by
          rw [horbb]
          exact hdm
        have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP d
        rwa [orbitMap_eq_of_mem hP hdb, horbb] at hpow
      · have hnc : (orbitMap (@Hypermap.faceMap (V3 × V3)
              (fun a b' => instDecidableEqProd a b')
              (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
              ((fun z : V3 × V3 => (z.2, z.1)) y)).ncard = f.ncard := by
          rw [yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy,
            yk8_swap_image_ncard]
        have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP
          ((fun z : V3 × V3 => (z.2, z.1)) y)
        rwa [hnc, hdy] at hpow
    · have h1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d = d := by
        rw [yk2_apply_faceMap hfan' d, if_neg hd]
      have hrec : ∀ n : ℕ, ((@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) ^ n) d = d := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, h1, ih]
      exact hrec _

/-- 合取二 swap 侧：n′″swap″f = f（n′″f = swap″f 平方回卷经 n′² = 1）。 -/
private theorem yk9_nodePrime_image_swapImage (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)
      '' ((fun z : V3 × V3 => (z.2, z.1)) '' f)) = f := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f)
      (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hfe ▸ hz, fun hz => hfe.symm ▸ hz⟩
  have hsq : ∀ d ∈ f, (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = d := by
    intro d hd
    exact yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan'
      (yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff' d).mp hd))
  have himg : ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)
      '' ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) '' f))
      = ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)) '' f) :=
    Set.image_image _ _ _
  rw [← yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', himg]
  ext z
  constructor
  · rintro ⟨d, hd, hrfl⟩
    have hrfl' : (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = z := hrfl
    rw [← hrfl', hsq d hd]
    exact hd
  · intro hz
    exact ⟨z, hz, hsq z hz⟩

/-- 合取二：受限 dart 的 face-轨道 ∪ 其 node-像 = 全 dart 集（Dih2k 第二合取；
d ∈ f 支 yk8_nodePrime_image_swap + dart1 分解；d ∈ swap″f 支 ③ +
yk9_nodePrime_image_swapImage）。 -/
private theorem yk9_dih2k_union (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (d : V3 × V3) (hd : d ∈ @Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      ∪ ((fun z : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z)
        '' orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)
      = (↑(@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) : Set (V3 × V3)) := by
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hP := @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  have horbb : orbitMap (@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = f := hfe.symm
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  have hdarts : (↑(@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) : Set (V3 × V3))
      = dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := yk2_darts_coe hfan'
  have hd1 : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk2_mem_darts_iff hfan' d).mp hd
  by_cases hdm : d ∈ f
  · have hdb : d ∈ orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b := by
      rw [horbb]
      exact hdm
    have horb : orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d = f := by
      rw [orbitMap_eq_of_mem hP hdb, horbb]
    rw [horb, yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', hdarts, ← hU]
  · have hdU : d ∈ f ∪ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
      rw [← hU]
      exact hd1
    rcases hdU with h2 | ⟨y, hy, hdy⟩
    · exact absurd h2 hdm
    · have horb : orbitMap (@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
          = ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
        rw [← hdy]
        exact yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy
      rw [horb, yk9_nodePrime_image_swapImage hfan hconf hV b hb f hf hk hfan',
        Set.union_comm _ f, hdarts, ← hU]

/-- 帽石：checkpoint 3 · Dih2k（HOL DIH_K_HYP_E_PRIME；9j.4 NEEDS ①-④ 消账）。
card = 2k（yk8_Hdarts_card）+ 合取二（yk9_dih2k_union）+ HasOrders
face k（yk9_face_hasOrders）/ edge 2（yk9_edge_hasOrders）/
node 2（yk9_node_hasOrders）。 -/
private theorem yk9_Dih2k (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard := by
  refine ⟨yk8_Hdarts_card hfan hconf hV b hb f hf hk hfan', ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact yk9_dih2k_union hfan hconf hV b hb f hf hk hfan' d hd
  · exact yk9_face_hasOrders hfan hconf hV b hb f hf hk hfan'
  · exact yk9_edge_hasOrders hfan hconf hV b hb f hf hk hfan'
  · exact yk9_node_hasOrders hfan hconf hV b hb f hf hk hfan'
/-! ### 9l. ykit10 波（Lane AT 2026-10-23）：解析装配波——tau4/5/6 三枚
e2e 直源闭合 + perimeter 接线图刷新。全 private（yk10_*），纯追加。

前置桥盘点（AJ/AQ 两波记账的"装配前置"）：`fully_surrounded_imp_conforming`
在本文件内**早已真证**——§4 `p6g_fullySurrounded_conforming`（FullySurrounded
直接输入，证明体 = PIIJBJK 消费），本波直接消费，无缺口。

消费链（三枚 tau 同构，一枚共享 aux）：
  目标 `tauVEF f` ⟸ `yk6_tauVEF_eq_tauFun_ePrime`（AE 波已备）；
  `dTame k ≤ tauFun (vPrime, ePrime) f` ⟸ `hineq : JEJTVGB_std_concl` 在
  `(vPrime_p2 V f, ePrime_p2 (ESTD V) f, f)` 上的实例，七前提：
  ① ConvexLocalFan = 本波 `yk10_convexLocalFan`——LocalFan 面 = §9k
    `yk9_Dih2k`（实例转移件 yk10_Dih2k_congr）+ `yk7_FF_eq_faceOrbit` +
    `yk2_FAN_vPrime_ePrime`；azim≤π 面 = `yk6_azimInFan_ePrime_eq` +
    `wk_azimInFan_eq_azimDart` + FullySurrounded；wedge 面 = 本波
    `yk10_vPrime_subset_wedgeInFanGe`：§9g 锚3（AFF_GT_SUBSET_…_tl）+
    PlanarityAuto13 POINT_IN_CLOSURE_AFF_GT_1_2 + ConformingAuto1 锚2
    （DARTSET_LEADS_INTO_SUBSET_WDART_FAN，conformingHalfSpace 支）+
    w_dart = 开 wedge（FullySurrounded 给 CARD>1）+ 闭扇收口
    `yk10_closure_wedge_subset_wedgeGe`（HOL CLOSED_WEDGE_LT_PI 的 Lean
    折算；PackingAuto18:5631-5644 同名件为未证桩，本波自证——路线：
    wedge ⊆ aff_ge 2+2（wedge_eq_affGt + affGt⊆affGe）+ aff_ge 2+2 闭
    （= aff_ge 1+3 两片之并，各片 = 平移闭锥 yk10_cone3）+ aff_ge 2+2 ⊆
    wedge_ge（azim_eq_azim_iff 逐射线等值 + wedge_eq_affGt 严格内侧；
    = LocalAuto5 WEDGE_GE_EQ_AFF_GE ←方向的轻量重组——LA5 与 PackingAuto18
    声明重名（AFF_GE_MONO_TRANS）不可 import，故不引）；
  ② Packing vPrime / ③ vPrime ⊆ ballAnnulus = yk6（AE 波）；
  ④ 4 ≤ ncard vPrime = yk8（AJ 波，消费 p6g 桥的 conformingFan + V.Finite
    ——V 有限由 Packing + annulus 有界，本波 yk10_packingFinite；
    Assembly 同名件 private 且本模块不 import Assembly，机械复制）；
  ⑤ ncard vPrime ≤ 6 = yk6_ncard_vPrime_le + ncard f = k ≤ 6；
  ⑥ 非边前提 = 本波 `yk10_diag`：{a,b} ∉ E 支 = LpFan.3（yk6 路线）；
    chord 支 = conforming_diagonal 合取支消费（hconf.2.2.2.2.2；上游
    GGZWYRM 已在 ConformingAuto20 真证）——f1Fan 两分支出 (a,b)/(b,a) ∈ f
    与 {a,b} ∉ ePrime 矛盾；第三支 affGt {0} {a,b} ⊆ dartsetLeadsIntoFan f
    与 (a,b) ∈ dart1 给出的 affGt ⊆ affGe ⊆ xfan（PlanarityAuto13
    AFF_GE_SUBSET_XFAN）、dartsetLeadsInto ⊆ yfan（PlanarityComponent
    dartset_leads_into_subset_yfan）夹逼出 affGt ∋ 中点 ∈ xfan ∩ yfan = ∅
    矛盾（= HOL diag_not_in_dart lp_main_estimate:415 的 pair-dart 重装，
    超图同构步消失）；
  ⑦ 边前提 = yk6_local_std。
import 变更：本波在文件头追加 `import Kepler.Geom.AzimLemmas`
（azim_eq_azim_iff / azim_eq_zero_iff_alt 所在；只依赖 Geom.Azim/Aff，
与本模块无环）。 -/

/-! #### 9l.0 杂件 -/

/-- V 有限（Packing + annulus 有界）。Assembly.packingFiniteOfBallAnnulus
（:3643，private）的 TameLp 本地副本——本模块不 import Assembly（会环），
11 行机械复制。 -/
private theorem yk10_packingFinite (hV : Packing V) (hsub : V ⊆ ballAnnulus) :
    V.Finite := by
  have hVb : V ⊆ Metric.ball 0 3 := by
    intro v hv
    have hmem : ‖v‖ ≤ 2 * h0 := by
      have hp := hsub hv
      simp only [ballAnnulus, Set.mem_sdiff] at hp
      have h'd := Metric.mem_closedBall.mp hp.1
      rw [dist_zero_right] at h'd
      exact h'd
    have hh0 : (2 : ℝ) * h0 < 3 := by
      show (2 : ℝ) * 1.26 < 3
      norm_num
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hmem]
  have hveq : V = V ∩ Metric.ball 0 3 := (Set.inter_eq_left.mpr hVb).symm
  rw [hveq]
  exact hV.finite_inter_ball 3

/-- affGt ⊆ affGe（Affsign 见证 0 < ⟹ 0 ≤ 的两行提升）。 -/
private theorem yk10_affGt_subset_affGe {s t : Set V3} :
    affGt s t ⊆ affGe s t := by
  intro y hy
  obtain ⟨g, hfin, hsum, hpos, hone⟩ := hy
  exact ⟨g, hfin, hsum, fun w hw => le_of_lt (hpos w hw), hone⟩

/-! #### 9l.1 闭扇 kit（HOL CLOSED_WEDGE_LT_PI，leaf_cell.hl:3659 的 Lean 折算；
PackingAuto18:5631-5644 的同名件为未证桩，本波自证）。

路线：closure(开 wedge) ⊆ aff_ge 2+2（wedge = affGt 2+2，wedge_eq_affGt）
⊇ 闭（aff_ge 2+2 = aff_ge 1+3 两片之并，每片 = 平移 yk10_cone3 闭锥——
PlanarityAuto12 coneF 机器的 yk10 本地副本）⊆ wedge_ge（yk10 轻量 ← 方向）。
`wedge_ge` 的 0 ≤ 侧由 `azim_nonneg` 无条件白给。 -/

private def yk10_cone1 (a : V3) : Set V3 :=
  {z : V3 | ∃ s : ℝ, 0 ≤ s ∧ z = s • a}

private def yk10_cone2 (a b : V3) : Set V3 :=
  {z : V3 | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • a + t • b}

private def yk10_cone3 (a b c : V3) : Set V3 :=
  {z : V3 | ∃ s t r : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ r ∧ z = s • a + t • b + r • c}

private def yk10_coneF {n : ℕ} (v : Fin n → V3) : Set V3 :=
  {z : V3 | ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ z = ∑ j, c j • v j}

/-- 有限生成非负锥闭（线性独立情形 = 闭嵌入像；PlanarityAuto12
isClosed_coneF 的本地副本）。 -/
private theorem yk10_isClosed_coneF {n : ℕ} {v : Fin n → V3}
    (hli : LinearIndependent ℝ v) : IsClosed (yk10_coneF v) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] V3 :=
    { toFun := fun c => ∑ j, c j • v j
      map_add' := by
        intro c d
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro c d hcd
    funext j
    have h0 : ∑ k, (c k - d k) • v k = 0 := by
      have h1 : L (c - d) = 0 := by rw [map_sub, hcd, sub_self]
      change (∑ k, (c - d) k • v k) = 0 at h1
      simpa only [Pi.sub_apply] using h1
    have := Fintype.linearIndependent_iff.mp hli (fun k => c k - d k) h0 j
    linarith
  have hemb : Topology.IsClosedEmbedding L := L.isClosedEmbedding_of_injective hker
  set O : Set (Fin n → ℝ) := {c : Fin n → ℝ | ∀ j, 0 ≤ c j} with hOdef
  have hO : IsClosed O := by
    rw [show O = ⋂ j, {c : Fin n → ℝ | 0 ≤ c j} by
      ext c; simp [hOdef]]
    exact isClosed_iInter (fun j => isClosed_Ici.preimage (continuous_apply j))
  have hset : yk10_coneF v = L '' O := by
    ext z; constructor
    · rintro ⟨c, hc, hz⟩; exact ⟨c, hc, by rw [hz]; rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  rw [hset]
  exact hemb.isClosedMap O hO

private theorem yk10_cone2_eq_coneF (a b : V3) : yk10_cone2 a b = yk10_coneF ![a, b] := by
  ext z; constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨![s, t], fun j => by fin_cases j <;> simp [hs, ht], ?_⟩
    simp [Fin.sum_univ_two]
  · rintro ⟨f, hf, hz⟩
    exact ⟨f 0, f 1, hf 0, hf 1, by rw [hz]; simp [Fin.sum_univ_two]⟩

private theorem yk10_cone3_eq_coneF (a b c : V3) :
    yk10_cone3 a b c = yk10_coneF ![a, b, c] := by
  ext z; constructor
  · rintro ⟨s, t, r, hs, ht, hr, rfl⟩
    refine ⟨![s, t, r], fun j => by fin_cases j <;> simp [hs, ht, hr], ?_⟩
    simp [Fin.sum_univ_three]
  · rintro ⟨f, hf, hz⟩
    exact ⟨f 0, f 1, f 2, hf 0, hf 1, hf 2, by rw [hz]; simp [Fin.sum_univ_three]⟩

private theorem yk10_isClosed_cone1 (a : V3) : IsClosed (yk10_cone1 a) := by
  by_cases ha : a = 0
  · have h0 : yk10_cone1 a = {0} := by
      ext z; constructor
      · rintro ⟨s, _, rfl⟩; rw [ha, smul_zero]; simp
      · intro hz; rw [hz]; exact ⟨0, le_refl 0, by rw [ha, smul_zero]⟩
    rw [h0]; exact isClosed_singleton
  · have hset : yk10_cone1 a = (fun t : ℝ => t • a) '' Set.Ici (0 : ℝ) := by
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    rw [hset]
    exact (isClosedEmbedding_smul_left ha).isClosedMap (Set.Ici (0 : ℝ)) isClosed_Ici

/-- 锥的 Carathéodory 降元（PlanarityAuto12 exists_nonneg_rep_with_zero
本地副本）。 -/
private theorem yk10_exists_nonneg_rep_with_zero {n : ℕ}
    {v : Fin n → V3} {coef : Fin n → ℝ}
    (hrel : ∃ g : Fin n → ℝ, (∑ j, g j • v j = 0) ∧ (∃ j, g j ≠ 0))
    (hcoef : ∀ j, 0 ≤ coef j) :
    ∃ coef' : Fin n → ℝ, (∀ j, 0 ≤ coef' j) ∧ (∃ j, coef' j = 0) ∧
      (∑ j, coef' j • v j = ∑ j, coef j • v j) := by
  obtain ⟨g, hgsum, j, hgj⟩ := hrel
  have hrel' : ∃ g' : Fin n → ℝ, (∑ k, g' k • v k = 0) ∧ (∃ k, 0 < g' k) := by
    by_cases h : ∃ k, 0 < g k
    · obtain ⟨k, hk⟩ := h; exact ⟨g, hgsum, k, hk⟩
    · push Not at h
      refine ⟨-g, ?_, j, ?_⟩
      · have : ∑ k, (-g) k • v k = -∑ k, g k • v k := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [Pi.neg_apply, neg_smul]
        rw [this, hgsum, neg_zero]
      · have : g j < 0 := lt_of_le_of_ne (h j) hgj
        simpa using neg_pos.mpr this
  obtain ⟨g', hg'sum, j, hg'j⟩ := hrel'
  set S : Finset (Fin n) := Finset.univ.filter (fun k => 0 < g' k) with hSdef
  have hSne : S.Nonempty := ⟨j, by simp [hSdef, hg'j]⟩
  obtain ⟨j0, hj0S, hj0min⟩ := Finset.exists_min_image S (fun k => coef k / g' k) hSne
  have hg'j0 : 0 < g' j0 := (Finset.mem_filter.mp hj0S).2
  set lam : ℝ := coef j0 / g' j0 with hlam
  have hlam_nonneg : 0 ≤ lam := by
    rw [hlam]; exact div_nonneg (hcoef j0) (le_of_lt hg'j0)
  refine ⟨fun k => coef k - lam * g' k, ?_, ⟨j0, ?_⟩, ?_⟩
  · intro k
    by_cases hk : k ∈ S
    · have hg'k : 0 < g' k := (Finset.mem_filter.mp hk).2
      have hle : lam ≤ coef k / g' k := by rw [hlam]; exact hj0min k hk
      have h1 : lam * g' k ≤ coef k := by
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hg'k)
        rwa [div_mul_cancel₀ _ (ne_of_gt hg'k)] at this
      linarith
    · have hg'k : g' k ≤ 0 := by
        have := Finset.mem_filter.not.mp hk
        simp only [Finset.mem_univ, true_and] at this
        exact not_lt.mp this
      have h2 : lam * g' k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_nonneg hg'k
      linarith [hcoef k]
  · simp only [hlam]
    rw [div_mul_cancel₀ _ (ne_of_gt hg'j0), sub_self]
  · have hsum_eq : ∑ k, (coef k - lam * g' k) • v k =
        ∑ k, coef k • v k - lam • ∑ k, g' k • v k := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [sub_smul, mul_smul]
    rw [hsum_eq, hg'sum, smul_zero, sub_zero]

private theorem yk10_cone2_eq_union_single (a b : V3)
    (hdep : ¬ LinearIndependent ℝ ![a, b]) :
    yk10_cone2 a b = yk10_cone1 a ∪ yk10_cone1 b := by
  ext z; constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    obtain ⟨coef', hcoef', hzero, hsum⟩ :=
      yk10_exists_nonneg_rep_with_zero (v := ![a, b]) (coef := ![s, t])
        (Fintype.not_linearIndependent_iff.mp hdep)
        (by intro j; fin_cases j <;> simp [hs, ht])
    obtain ⟨j0, hj0⟩ := hzero
    have hsum2 : s • a + t • b = coef' 0 • a + coef' 1 • b := by
      simpa [Fin.sum_univ_two] using hsum.symm
    rw [hsum2]
    have hj01 : j0 = 0 ∨ j0 = 1 := by fin_cases j0 <;> simp
    rcases hj01 with rfl | rfl
    · right
      refine ⟨coef' 1, hcoef' 1, ?_⟩
      rw [hj0, zero_smul, zero_add]
    · left
      refine ⟨coef' 0, hcoef' 0, ?_⟩
      rw [hj0, zero_smul, add_zero]
  · rintro (h | h)
    · obtain ⟨s, hs, rfl⟩ := h
      exact ⟨s, 0, hs, le_refl 0, by rw [zero_smul, add_zero]⟩
    · obtain ⟨t, ht, rfl⟩ := h
      exact ⟨0, t, le_refl 0, ht, by rw [zero_smul, zero_add]⟩

private theorem yk10_cone3_eq_union_pair (a b c : V3)
    (hdep : ¬ LinearIndependent ℝ ![a, b, c]) :
    yk10_cone3 a b c = yk10_cone2 a b ∪ yk10_cone2 a c ∪ yk10_cone2 b c := by
  ext z; constructor
  · rintro ⟨s, t, r, hs, ht, hr, rfl⟩
    obtain ⟨coef', hcoef', hzero, hsum⟩ :=
      yk10_exists_nonneg_rep_with_zero (v := ![a, b, c]) (coef := ![s, t, r])
        (Fintype.not_linearIndependent_iff.mp hdep)
        (by intro j; fin_cases j <;> simp [hs, ht, hr])
    obtain ⟨j0, hj0⟩ := hzero
    have hsum2 : s • a + t • b + r • c = coef' 0 • a + coef' 1 • b + coef' 2 • c := by
      simpa [Fin.sum_univ_three] using hsum.symm
    rw [hsum2]
    have hj01 : j0 = 0 ∨ j0 = 1 ∨ j0 = 2 := by fin_cases j0 <;> simp
    rcases hj01 with rfl | rfl | rfl
    · right
      refine ⟨coef' 1, coef' 2, hcoef' 1, hcoef' 2, ?_⟩
      rw [hj0, zero_smul, zero_add]
    · left; right
      refine ⟨coef' 0, coef' 2, hcoef' 0, hcoef' 2, ?_⟩
      rw [hj0, zero_smul, add_zero]
    · left; left
      refine ⟨coef' 0, coef' 1, hcoef' 0, hcoef' 1, ?_⟩
      rw [hj0, zero_smul, add_zero]
  · rintro ((h | h) | h)
    · obtain ⟨s, t, hs, ht, rfl⟩ := h
      exact ⟨s, t, 0, hs, ht, le_refl 0, by rw [zero_smul, add_zero]⟩
    · obtain ⟨s, r, hs, hr, rfl⟩ := h
      exact ⟨s, 0, r, hs, le_refl 0, hr, by simp⟩
    · obtain ⟨t, r, ht, hr, rfl⟩ := h
      exact ⟨0, t, r, le_refl 0, ht, hr, by simp⟩

private theorem yk10_isClosed_cone2 (a b : V3) : IsClosed (yk10_cone2 a b) := by
  by_cases hli : LinearIndependent ℝ ![a, b]
  · rw [yk10_cone2_eq_coneF]; exact yk10_isClosed_coneF hli
  · rw [yk10_cone2_eq_union_single a b hli]
    exact (yk10_isClosed_cone1 a).union (yk10_isClosed_cone1 b)

private theorem yk10_isClosed_cone3 (a b c : V3) : IsClosed (yk10_cone3 a b c) := by
  by_cases hli : LinearIndependent ℝ ![a, b, c]
  · rw [yk10_cone3_eq_coneF]; exact yk10_isClosed_coneF hli
  · rw [yk10_cone3_eq_union_pair a b c hli]
    exact ((yk10_isClosed_cone2 a b).union (yk10_isClosed_cone2 a c)).union
      (yk10_isClosed_cone2 b c)

/-- 四点并集的求和分裂（去重 toFinset = 显式四元；pairwise distinct 前提）。 -/
private theorem yk10_sum4 {g : V3 → ℝ} {a b c d : V3} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hfin : ({a, b} ∪ {c, d} : Set V3).Finite) :
    ∑ w ∈ hfin.toFinset, g w = g a + g b + g c + g d ∧
      ∑ w ∈ hfin.toFinset, g w • w = g a • a + g b • b + g c • c + g d • d := by
  have h4 : hfin.toFinset = ({a, b, c, d} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [h4]
  constructor
  · rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    ring
  · rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    abel

/-- aff_ge {u0,u1} {u2,u3} 的显式系数刻画（AFF_GE_1_3 的 2+2 伙伴）。 -/
private theorem yk10_mem_affGe22_iff {u0 u1 u2 u3 : V3} (h01 : u0 ≠ u1)
    (h02 : u2 ≠ u0) (h03 : u3 ≠ u0) (h12 : u2 ≠ u1) (h13 : u3 ≠ u1) (h23 : u2 ≠ u3)
    {y : V3} :
    y ∈ affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) ↔
      ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • u0 + t2 • u1 + t3 • u2 + t4 • u3 := by
  have hfin : ({u0, u1} ∪ {u2, u3} : Set V3).Finite :=
    ((Set.finite_singleton u1).insert u0).union ((Set.finite_singleton u3).insert u2)
  unfold affGe Affsign
  constructor
  · intro h
    obtain ⟨f, hfin, hp⟩ := Set.mem_setOf_eq.mp h
    have hsum : y = ∑ w ∈ hfin.toFinset, f w • w := hp.1
    have hpos : ∀ w ∈ ({u2, u3} : Set V3), 0 ≤ f w := hp.2.1
    have hone : ∑ w ∈ hfin.toFinset, f w = 1 := hp.2.2
    have hs := yk10_sum4 (g := f) (a := u0) (b := u1) (c := u2) (d := u3) h01
      h02.symm h03.symm h12.symm h13.symm h23 hfin
    refine ⟨f u0, f u1, f u2, f u3, hpos u2 (by simp), hpos u3 (by simp), ?_, ?_⟩
    · linarith [hone, hs.1]
    · exact hsum.trans hs.2
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, hsum4, hyeq⟩
    set g : V3 → ℝ := fun z => if z = u0 then t1 else if z = u1 then t2
      else if z = u2 then t3 else t4 with hgd
    have hs := yk10_sum4 (g := g) (a := u0) (b := u1) (c := u2) (d := u3) h01
      h02.symm h03.symm h12.symm h13.symm h23 hfin
    have hg0 : g u0 = t1 := by simp [hgd]
    have hg1 : g u1 = t2 := by simp [hgd, h01.symm, h12.symm]
    have hg2 : g u2 = t3 := by simp [hgd, h02, h12]
    have hg3 : g u3 = t4 := by simp [hgd, h03, h13, h23.symm]
    refine ⟨g, hfin, ?_, ?_, ?_⟩
    · -- y = ∑ g w • w（第一合取）
      rw [hs.2, hg0, hg1, hg2, hg3]
      exact hyeq
    · -- u2/u3 侧系数非负
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw | hw
      · rw [hw]
        have hgu2 : g u2 = t3 := hg2
        rw [hgu2]
        exact ht3
      · rw [hw]
        have hgu3 : g u3 = t4 := hg3
        rw [hgu3]
        exact ht4
    · -- ∑ g w = 1（第三合取）
      rw [hs.1, hg0, hg1, hg2, hg3]
      exact hsum4

/-- aff_ge 1+3 = 平移闭锥（PlanarityAuto12 affGe_triple_eq_cone 的本地副本）。 -/
private theorem yk10_affGe_triple_eq_cone (x v u w : V3)
    (hdis : Disjoint ({x} : Set V3) ({v, u, w} : Set V3)) :
    affGe ({x} : Set V3) ({v, u, w} : Set V3) =
      {y : V3 | (y - x) ∈ yk10_cone3 (v - x) (u - x) (w - x)} := by
  rw [AFF_GE_1_3 x v u w hdis]
  ext y; constructor
  · rintro ⟨t1, t2, t3, t4, ht2, ht3, ht4, hsum, hy⟩
    exact ⟨t2, t3, t4, ht2, ht3, ht4, by
      rw [hy, show t1 = 1 - t2 - t3 - t4 from by linarith]; module⟩
  · rintro ⟨t2, t3, t4, ht2, ht3, ht4, hy⟩
    refine ⟨1 - t2 - t3 - t4, t2, t3, t4, ht2, ht3, ht4, by ring, ?_⟩
    rw [show y = (y - x) + x from (sub_add_cancel y x).symm, hy]
    module

/-- aff_ge {u0,u1} {u2,u3} = 两个平移闭锥之并（u1-系数变号 → 沿 u1−u0
轴线的正/负两侧；cone3 = 有限生成闭锥）。 -/
private theorem yk10_affGe22_eq_union {u0 u1 u2 u3 : V3}
    (h01 : u0 ≠ u1) (h02 : u2 ≠ u0) (h03 : u3 ≠ u0) (h12 : u2 ≠ u1)
    (h13 : u3 ≠ u1) (h23 : u2 ≠ u3) :
    affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) =
      {y : V3 | y - u0 ∈ yk10_cone3 (u1 - u0) (u2 - u0) (u3 - u0)} ∪
        {y : V3 | y - u0 ∈ yk10_cone3 (u0 - u1) (u2 - u0) (u3 - u0)} := by
  ext y
  constructor
  · intro hy
    obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum4, hyeq⟩ :=
      (yk10_mem_affGe22_iff h01 h02 h03 h12 h13 h23 (y := y)).mp hy
    have ht1 : t1 = 1 - t2 - t3 - t4 := by linarith
    have hcombo : y - u0 = t2 • (u1 - u0) + t3 • (u2 - u0) + t4 • (u3 - u0) := by
      rw [hyeq, ht1]
      module
    by_cases hsign : 0 ≤ t2
    · left
      exact ⟨t2, t3, t4, hsign, ht3, ht4, hcombo⟩
    · right
      have ht2neg : t2 < 0 := by
        by_contra hc
        exact hsign (le_of_not_gt hc)
      have ht2n : 0 ≤ -t2 := by linarith
      exact ⟨-t2, t3, t4, ht2n, ht3, ht4, by rw [hcombo]; module⟩
  · intro hy
    rcases Set.mem_union _ _ _ |>.mp hy with h | h
    · obtain ⟨c1, c2, c3, hc1, hc2, hc3, hyeq⟩ := Set.mem_setOf_eq.mp h
      refine (yk10_mem_affGe22_iff h01 h02 h03 h12 h13 h23 (y := y)).mpr
        ⟨1 - c1 - c2 - c3, c1, c2, c3, hc2, hc3, by ring, ?_⟩
      conv_lhs => rw [show y = (y - u0) + u0 from (sub_add_cancel y u0).symm]
      rw [hyeq]
      module
    · obtain ⟨c1, c2, c3, hc1, hc2, hc3, hyeq⟩ := Set.mem_setOf_eq.mp h
      refine (yk10_mem_affGe22_iff h01 h02 h03 h12 h13 h23 (y := y)).mpr
        ⟨1 + c1 - c2 - c3, -c1, c2, c3, hc2, hc3, by ring, ?_⟩
      conv_lhs => rw [show y = (y - u0) + u0 from (sub_add_cancel y u0).symm]
      rw [hyeq]
      module

/-- aff_ge 2+2 闭（= CLOSED_AFF_GE 的 2+2 形；两平移闭锥之并）。 -/
theorem yk10_isClosed_affGe22 {u0 u1 u2 u3 : V3}
    (h01 : u0 ≠ u1) (h02 : u2 ≠ u0) (h03 : u3 ≠ u0) (h12 : u2 ≠ u1)
    (h13 : u3 ≠ u1) (h23 : u2 ≠ u3) :
    IsClosed (affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3)) := by
  have hcont1 : Continuous (fun y : V3 => y - u0) :=
    continuous_id.sub continuous_const
  rw [yk10_affGe22_eq_union h01 h02 h03 h12 h13 h23]
  refine IsClosed.union
    ((yk10_isClosed_cone3 (u1 - u0) (u2 - u0) (u3 - u0)).preimage hcont1) ?_
  exact ((yk10_isClosed_cone3 (u0 - u1) (u2 - u0) (u3 - u0)).preimage hcont1)

/-- HOL WEDGE_GE_EQ_AFF_GE 的 ← 方向（azim < π 时 aff_ge 2+2 ⊆ wedge_ge）
的轻量重组：轴上 azim = 0（退化支）；单射线侧 azim_eq_azim_iff 逐射线等值；
严格内侧 wedge_eq_affGt。 -/
private theorem yk10_affGe22_subset_wedgeGe {u0 u1 u2 u3 : V3}
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (h23 : u2 ≠ u3) (hπ : azim u0 u1 u2 u3 < Real.pi) :
    affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) ⊆ wedgeGe u0 u1 u2 u3 := by
  have h01 : u0 ≠ u1 := fun he => h2 (by rw [he]; exact collinear3_of_eq rfl)
  have hu2v0 : u2 ≠ u0 := fun he => h2 (collinear3_pair_left he)
  have hu2v1 : u2 ≠ u1 := fun he => h2 (collinear3_pair_right he)
  have hu3v0 : u3 ≠ u0 := fun he => h3 (collinear3_pair_left he)
  have hu3v1 : u3 ≠ u1 := fun he => h3 (collinear3_pair_right he)
  intro y hy
  obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum4, hyeq⟩ :=
    (yk10_mem_affGe22_iff h01 hu2v0 hu3v0 hu2v1 hu3v1 h23 (y := y)).mp hy
  have ht1 : t1 = 1 - t2 - t3 - t4 := by linarith
  have hcombo : y - u0 = t2 • (u1 - u0) + t3 • (u2 - u0) + t4 • (u3 - u0) := by
    rw [hyeq, ht1]
    module
  by_cases hcoly : Collinear3 u0 u1 y
  · -- 轴上：azim 退化支 = 0
    refine ⟨azim_nonneg u0 u1 u2 y, ?_⟩
    show (if Collinear3 u0 u1 u2 ∨ Collinear3 u0 u1 y then (0 : ℝ)
      else Classical.epsilon (AzimSpec u0 u1 u2 y)) ≤ azim u0 u1 u2 u3
    rw [if_pos (Or.inr hcoly)]
    exact azim_nonneg u0 u1 u2 u3
  · have hncz : ¬ Collinear3 u0 u1 y := hcoly
    by_cases ht3z : t3 = 0
    · rw [ht3z] at hcombo ht3
      simp only [zero_smul, add_zero, zero_add] at hcombo
      by_cases ht4z : t4 = 0
      · -- t3 = t4 = 0：y 在 u0u1 线上，与 hcoly 矛盾
        rw [ht4z] at hcombo
        simp only [zero_smul, add_zero] at hcombo
        exact absurd ((collinear3_iff_smul h01.symm).mpr ⟨t2, hcombo⟩) hcoly
      · -- 仅 u3：azim y = azim u3 = C
        have ht4p : 0 < t4 := lt_of_le_of_ne ht4 (Ne.symm ht4z)
        refine ⟨azim_nonneg u0 u1 u2 y, ?_⟩
        have hymem : y ∈ affGt ({u0, u1} : Set V3) ({u3} : Set V3) :=
          (affGt_pair_iff h01 hu3v0 hu3v1).mpr ⟨t4, ht4p, t2,
            show y - u0 = t4 • (u3 - u0) + t2 • (u1 - u0) from by rw [hcombo]; module⟩
        rw [(azim_eq_azim_iff h2 h3 hncz).mpr hymem]
    · have ht3p : 0 < t3 := lt_of_le_of_ne ht3 (Ne.symm ht3z)
      by_cases ht4z : t4 = 0
      · -- 仅 u2：azim y = 0
        rw [ht4z] at hcombo ht4
        simp only [zero_smul, add_zero, zero_add] at hcombo
        refine ⟨azim_nonneg u0 u1 u2 y, ?_⟩
        have hymem : y ∈ affGt ({u0, u1} : Set V3) ({u2} : Set V3) :=
          (affGt_pair_iff h01 hu2v0 hu2v1).mpr ⟨t3, ht3p, t2,
            show y - u0 = t3 • (u2 - u0) + t2 • (u1 - u0) from by rw [hcombo]; module⟩
        have hzero : azim u0 u1 u2 y = 0 := by
          have h1 := (azim_eq_azim_iff h2 h2 hncz).mpr hymem
          rw [azim_self u0 u1 u2] at h1
          exact h1.symm
        rw [hzero]
        exact azim_nonneg u0 u1 u2 u3
      · -- 双严格：t3, t4 > 0
        have ht4p : 0 < t4 := lt_of_le_of_ne ht4 (Ne.symm ht4z)
        by_cases hz0 : azim u0 u1 u2 u3 = 0
        · -- u3 退到 u2 射线上：y 折进 u2 射线，azim y = 0
          have hu3in : u3 ∈ affGt ({u0, u1} : Set V3) ({u2} : Set V3) :=
            (azim_eq_zero_iff_alt h2 h3).mp hz0
          obtain ⟨c, hc, h, hcombo3⟩ :=
            (affGt_pair_iff h01 hu2v0 hu2v1).mp hu3in
          have hcombo' : y - u0 = t2 • (u1 - u0) + t3 • (u2 - u0)
              + t4 • (c • (u2 - u0) + h • (u1 - u0)) := by
            rw [hcombo, ← hcombo3]
          have hy2 : y - u0 = (t3 + t4 * c) • (u2 - u0)
              + (t2 + t4 * h) • (u1 - u0) := by
            rw [hcombo']
            module
          have hcpos : 0 < t3 + t4 * c := by nlinarith
          have hymem : y ∈ affGt ({u0, u1} : Set V3) ({u2} : Set V3) :=
            (affGt_pair_iff h01 hu2v0 hu2v1).mpr ⟨t3 + t4 * c, hcpos, t2 + t4 * h,
              hy2⟩
          have heq := (azim_eq_azim_iff h2 h2 hncz).mpr hymem
          refine ⟨azim_nonneg u0 u1 u2 y, ?_⟩
          have hzero : azim u0 u1 u2 y = 0 := by
            have h1 := heq
            rw [azim_self u0 u1 u2] at h1
            exact h1.symm
          rw [hzero]
          exact azim_nonneg u0 u1 u2 u3
        · -- 0 < azim u3 < π：wedge_eq_affGt 严格内侧
          have h0w2 : 0 < azim u0 u1 u2 u3 :=
            lt_of_le_of_ne (azim_nonneg u0 u1 u2 u3) (Ne.symm hz0)
          have hdisj22 : Disjoint ({u0, u1} : Set V3) ({u2, u3} : Set V3) := by
            rw [Set.disjoint_left]
            intro a ha
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
            rcases ha with rfl | rfl
            · intro hb
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
              rcases hb with rfl | rfl
              · exact hu2v0 rfl
              · exact hu3v0 rfl
            · intro hb
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
              rcases hb with rfl | rfl
              · exact hu2v1 rfl
              · exact hu3v1 rfl
          have hyGt : y ∈ affGt ({u0, u1} : Set V3) ({u2, u3} : Set V3) := by
            rw [affGt2_2 hdisj22]
            simp only [Set.mem_setOf_eq]
            exact ⟨t1, t2, t3, t4, ht3p, ht4p, hsum4, hyeq⟩
          have hwEq := wedge_eq_affGt h2 h3 h0w2 hπ
          rw [← hwEq] at hyGt
          simp only [Kepler.Geom.wedge, Set.mem_setOf_eq] at hyGt
          exact ⟨le_of_lt hyGt.2.1, le_of_lt hyGt.2.2⟩

/-- HOL CLOSED_WEDGE_LT_PI（leaf_cell.hl:3659）的闭包-包含折算：
closure(开 wedge) ⊆ wedge_ge。路线 = wedge ⊆ aff_ge 2+2（wedge_eq_affGt +
affGt⊆affGe）+ aff_ge 2+2 闭（yk10_isClosed_affGe22）+ aff_ge ⊆ wedge_ge
（yk10_affGe22_subset_wedgeGe）。 -/
private theorem yk10_closure_wedge_subset_wedgeGe (u0 u1 u2 u3 : V3)
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (h23 : u2 ≠ u3) (hπ : azim u0 u1 u2 u3 < Real.pi) :
    closure (Kepler.Geom.wedge u0 u1 u2 u3) ⊆ wedgeGe u0 u1 u2 u3 := by
  have h01 : u0 ≠ u1 := fun he => h2 (by rw [he]; exact collinear3_of_eq rfl)
  have hu2v0 : u2 ≠ u0 := fun he => h2 (collinear3_pair_left he)
  have hu2v1 : u2 ≠ u1 := fun he => h2 (collinear3_pair_right he)
  have hu3v0 : u3 ≠ u0 := fun he => h3 (collinear3_pair_left he)
  have hu3v1 : u3 ≠ u1 := fun he => h3 (collinear3_pair_right he)
  have hclosed : IsClosed (affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3)) :=
    yk10_isClosed_affGe22 h01 hu2v0 hu3v0 hu2v1 hu3v1 h23
  have hsub1 : Kepler.Geom.wedge u0 u1 u2 u3
      ⊆ affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) := by
    intro y hy
    have hC0 : 0 < azim u0 u1 u2 u3 :=
      lt_of_le_of_lt (azim_nonneg u0 u1 u2 y) hy.2.2
    exact yk10_affGt_subset_affGe (wedge_eq_affGt h2 h3 hC0 hπ ▸ hy)
  have hsub2 : affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3)
      ⊆ wedgeGe u0 u1 u2 u3 := yk10_affGe22_subset_wedgeGe h2 h3 h23 hπ
  intro z hz
  have hz2 : z ∈ closure (affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3)) :=
    closure_mono hsub1 hz
  rw [hclosed.closure_eq] at hz2
  exact hsub2 hz2

/-! #### 9l.2 受限邻域基数下界（wedgeInFanGe 分支条件） -/

/-- `1 < ncard (ee e.1 (ePrime E f))`（yk6_azimInFan_ePrime_eq 证明内
hn'E 段的独立抽取：e.2 与全扇后继两个相异 e'-邻居；唯一几何输入 =
FullySurrounded 排 1 价分支）。 -/
private theorem yk10_one_lt_ee_ePrime {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {b : V3 × V3} (hb : b ∈ dart1OfFan V E) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V E hfan b) {e : V3 × V3} (he : e ∈ f) :
    1 < (ee e.1 (ePrime_p2 E f)).ncard := by
  have hd1 : e ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb (by rw [← hf]; exact he)
  have hco : (⇑(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan))) = fFanPairExt 0 V E :=
    funext fun z => yk2_apply_faceMap hfan z
  have hsymm_mem' : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e ∈ yk2_faceOrbit 0 V E hfan b :=
    yk2_faceOrbit_symm_closure hfan (by rw [← hf]; exact he)
  have hsymm_mem : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e ∈ f := by rw [hf]; exact hsymm_mem'
  have hinv : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e = Function.invFun (fFanPairExt 0 V E) e := by
    have h0 : (⇑(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan)))
        (Function.invFun (⇑(@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan))) e) = e :=
      Function.invFun_eq ⟨(@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan)).symm e,
        Equiv.apply_symm_apply _ _⟩
    have h1 := (Equiv.apply_eq_iff_eq_symm_apply
      (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan))).mp h0
    rw [hco] at h1
    exact h1.symm
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, if_pos hd1] at hsymm_mem
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, if_pos hd1] at hsymm_mem'
  have hsig_dart : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb hsymm_mem'
  have hsigE : ({sigmaFan 0 V E e.1 e.2, e.1} : Set V3) ∈ E := hsig_dart
  have hN'e : e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 e.2).mpr ⟨hd1, Or.inl he⟩
  have hN'σ : sigmaFan 0 V E e.1 e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 (sigmaFan 0 V E e.1 e.2)).mpr
      ⟨by rw [Set.pair_comm e.1 (sigmaFan 0 V E e.1 e.2)]; exact hsigE,
        Or.inr hsymm_mem⟩
  have hsigne : sigmaFan 0 V E e.1 e.2 ≠ e.2 := by
    by_cases hsoe1 : setOfEdge e.1 V E = {e.2}
    · exfalso
      exact absurd (yk6_fs_ncard_gt1 hfan hfs hd1) (by rw [hsoe1]; simp)
    · exact (SIGMA_FAN hsoe1 hfan
        (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.1
  have hfinN' : (ee e.1 (ePrime_p2 E f)).Finite := by
    have hfin0 : (setOfEdge e.1 V E).Finite := remark_finite_fan1 e.1 V E hfan.2.2.1.1
    have hsub : ee e.1 (ePrime_p2 E f) ⊆ setOfEdge e.1 V E := by
      intro z hz
      have hz2 : {e.1, z} ∈ E := yk6_ePrime_subset f hz
      exact ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
    exact hfin0.subset hsub
  have hpair2 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3) ⊆ ee e.1 (ePrime_p2 E f) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hN'e
    · rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hN'σ
  have hc1 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3).ncard
      ≤ (ee e.1 (ePrime_p2 E f)).ncard := Set.ncard_le_ncard hpair2 hfinN'
  have hc2 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3).ncard = 2 :=
    Set.ncard_pair hsigne.symm
  omega

/-! #### 9l.3 W1 wedge 主件（ConvexLocalFan 的 wedge 合取支） -/

/-- 面 f 的顶点集 vPrime 含于每条面 dart 的 wedge_in_fan_ge（e' 渲染）。
链：vPrime 元 z = 某 (z,w) ∈ f 的首端 ⟹ z ∈ closure(affGt {0} {z,w})
（POINT_IN_CLOSURE_AFF_GT_1_2）⟹ affGt ⊆ closure(dartsetLeadsIntoFan f)
（锚3）⟹ dartsetLeadsInto ⊆ w_dart_fan（锚2，conformingHalfSpace 支）
⟹ w_dart = 开 wedge（FullySurrounded 给 CARD>1）⟹ closure ⊆ wedge_ge
（9l.1 闭扇）⟹ σ 换回受限 σ（yk6 azim 桥）。 -/
private theorem yk10_vPrime_subset_wedgeInFanGe (V : Set V3) (hlpfan : LpFan V (ESTD V))
    {b : V3 × V3} (hb : b ∈ dart1OfFan V (ESTD V)) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) {x : V3 × V3} (hx : x ∈ f) :
    vPrime_p2 V f ⊆ wedgeInFanGe x (ePrime_p2 (ESTD V) f) := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hcard : ∀ v ∈ V, 1 < (setOfEdge v V (ESTD V)).ncard := hconf.1
  have hfan80 : fan80 0 V (ESTD V) := hconf.2.1
  have hx1 : x ∈ dart1OfFan V (ESTD V) :=
    yk2_faceOrbit_subset_dart1 hfan b hb (by rw [← hf]; exact hx)
  have hbr : 1 < (ee x.1 (ePrime_p2 (ESTD V) f)).ncard :=
    yk10_one_lt_ee_ePrime hfan hfs hb hf hx
  have hfullE : 1 < (ee x.1 (ESTD V)).ncard := by
    rw [wk_ee_eq_setOfEdge hfan x.1]
    exact yk6_fs_ncard_gt1 hfan hfs hx1
  have hncard1 : 1 < (setOfEdge x.1 V (ESTD V)).ncard := yk6_fs_ncard_gt1 hfan hfs hx1
  have hπ : azim 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) < Real.pi := by
    have h1 : azimDart V (ESTD V) x < Real.pi := hfs x (Set.mem_union_right _ hx1)
    have h2 : azimDart V (ESTD V) x = azim 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
      show (if x.1 = x.2 then (2 : ℝ) * Real.pi
        else if (setOfEdge x.1 V (ESTD V)).ncard > 1
          then azim 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) else 2 * Real.pi) = _
      rw [if_neg (edge_ne_of_fan hfan hx1), if_pos hncard1]
    rw [← h2]; exact h1
  have hvwE : ({x.1, x.2} : Set V3) ∈ ESTD V := hx1
  have hnc2 : ¬ Collinear3 0 x.1 x.2 := fan_not_collinear hfan hvwE
  have hσmem : sigmaFan 0 V (ESTD V) x.1 x.2 ∈ setOfEdge x.1 V (ESTD V) :=
    sigma_fan_in_setOfEdge hfan
      ((properties_of_setOfEdge_fan 0 V (ESTD V) x.1 x.2 hfan).mp hx1)
  have hσE : ({x.1, sigmaFan 0 V (ESTD V) x.1 x.2} : Set V3) ∈ ESTD V :=
    (properties_of_setOfEdge_fan 0 V (ESTD V) x.1
      (sigmaFan 0 V (ESTD V) x.1 x.2) hfan).mpr hσmem
  have hncσ : ¬ Collinear3 0 x.1 (sigmaFan 0 V (ESTD V) x.1 x.2) :=
    fan_not_collinear hfan hσE
  have hσb : sigmaFan 0 V (ESTD V) x.1 x.2 ≠ x.2 := by
    by_cases hsoe1 : setOfEdge x.1 V (ESTD V) = {x.2}
    · exact absurd hsoe1 (fun hc => absurd hncard1 (by rw [hc]; simp))
    · exact (SIGMA_FAN hsoe1 hfan
        (FAN_in_setOfEdge 0 V (ESTD V) x.1 x.2 hfan hx1).2.2.1).2.1
  -- σ 值桥：受限 σ 的方位角值 = 全扇 σ
  have hσeq : azim 0 x.1 x.2 (sigmaFan 0 Set.univ (ePrime_p2 (ESTD V) f) x.1 x.2)
      = azim 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
    have h := yk6_azimInFan_ePrime_eq hfan hfs b hb f hf hx
    unfold azimInFan at h
    rw [if_pos hbr, if_pos hfullE, wk_sigmaFan_congr hfan] at h
    exact h
  have hσ'trans : wedgeGe 0 x.1 x.2 (sigmaFan 0 Set.univ (ePrime_p2 (ESTD V) f) x.1 x.2)
      = wedgeGe 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
    unfold wedgeGe
    rw [hσeq]
  intro z hz
  unfold wedgeInFanGe
  rw [if_pos hbr, hσ'trans]
  obtain ⟨w, hwf⟩ := hz.2
  have hzw : (z, w) ∈ dart1OfFan V (ESTD V) :=
    yk2_faceOrbit_subset_dart1 hfan b hb (by rw [← hf]; exact hwf)
  have hne : z ≠ w := edge_ne_of_fan hfan hzw
  have h0V : (0 : V3) ∉ V := hfan.2.2.2.1
  have hz0 : (0 : V3) ≠ z := fun he => h0V (he ▸ hz.1)
  have hw0 : (0 : V3) ≠ w := fun he => h0V (he ▸ (yk2_dart_fst_snd_mem_V hfan hzw).2)
  have hface : ((hypermapOfFanTl V (ESTD V) hfan).face b) = f := by
    rw [hf]; rfl
  have hfs_face : f ∈ (hypermapOfFanTl V (ESTD V) hfan).faceSet := by
    rw [← hface]
    exact wk_face_mem_faceSet (mem_dartsTl hb)
  have hfsTl : (hypermapOfFanTl V (ESTD V) hfan).faceSet =
      @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V (ESTD V) hfan) := by
    unfold Hypermap.faceSet
    rw [dartsTl_eq, faceMapTl_eq]
  -- z ∈ closure(affGt {0} {z,w})
  have hpc : z ∈ closure (affGt ({0} : Set V3) ({z, w} : Set V3)) :=
    POINT_IN_CLOSURE_AFF_GT_1_2 0 z w hz0 hw0 hne
  -- 锚3
  have hA3 : affGt ({0} : Set V3) ({z, w} : Set V3)
      ⊆ closure (dartsetLeadsIntoFan 0 V (ESTD V) f) :=
    AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl V (ESTD V) f (z, w) hfan hcard
      hfan80 (hfsTl ▸ hfs_face) hwf
  -- 锚2
  have hA2 : dartsetLeadsIntoFan 0 V (ESTD V) f
      ⊆ wDartFan 0 V (ESTD V) (0, x.1, x.2, sigmaFan 0 V (ESTD V) x.1 x.2) :=
    DARTSET_LEADS_INTO_SUBSET_WDART_FAN hfan (hfsTl ▸ hfs_face) hx hconf
  -- w_dart = 开 wedge（CARD > 1 支）
  have hwd : wDartFan 0 V (ESTD V) (0, x.1, x.2, sigmaFan 0 V (ESTD V) x.1 x.2)
      = Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
    simp only [wDartFan, if_pos hncard1]
  -- 闭扇收口
  have hchain : dartsetLeadsIntoFan 0 V (ESTD V) f
      ⊆ Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
    intro y hy
    rw [← hwd]
    exact hA2 hy
  have hwedge_sub : affGt ({0} : Set V3) ({z, w} : Set V3)
      ⊆ closure (Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2)) :=
    fun u hu => closure_mono hchain (hA3 hu)
  have hz3 : z ∈ closure (Kepler.Geom.wedge 0 x.1 x.2
      (sigmaFan 0 V (ESTD V) x.1 x.2)) := by
    have h1 : z ∈ closure (closure (Kepler.Geom.wedge 0 x.1 x.2
        (sigmaFan 0 V (ESTD V) x.1 x.2))) := closure_mono hwedge_sub hpc
    rwa [closure_closure] at h1
  exact yk10_closure_wedge_subset_wedgeGe 0 x.1 x.2
    (sigmaFan 0 V (ESTD V) x.1 x.2) hnc2 hncσ
    (fun he => hσb he.symm) hπ hz3

/-! #### 9l.4 Dih2k 实例转移 + ConvexLocalFan 装配 -/

/-! #### 9l.4a 切片世界 2-正则（W4 槽件，Lane lf-alpha-w3 2026-10-28）

`yk10_convexLocalFan` 第 4 槽（lf-alpha-w1 的 LocalFan α2 合取支
`∀ u ∈ V, (ee u E).ncard = 2` 在切片世界 `(vPrime_p2 V f, ePrime_p2 (ESTD V) f)`
上的实例）的闭合。lf-alpha-w1 ProbeCore（w1TwoLe/w1SigmaBnd，HOL
`LOFA_IMP_EE_TWO_ELMS`）在切片词表的逐字镜像：
下界 = belt 计数（yk9_Dih2k 的 darts.card = 2·f.ncard + belt 恒等
darts = f ⊔ nn〝f + node 保首坐标——切片世界 nodeMap = nFanPair 定义性，
无 self-pair 分支）⟹ |ee| = 2·|Tv| ≥ 2（Tv 由 vPrime 的出边 dart 非空）；
上界 = hasOrders nodeMap 2 的 nn² = id + nodeMap = nFanPair（切片世界无
AZIM_CYCLE 桥，σ 即 sigmaFan）⟹ sigmaFan v (sigmaFan v u0) = u0，
SIGMA_FAN 极小性两次 + 三邻方位矛盾（w1_azim3 逐字副本）。
探测底稿 ProbeYk10.lean（import 旧 oleans，EXIT=0，axioms 标准三）。
词表翻译记录（_p3 HYP 世界 → _p2 切片世界）：EE_p3 u E ↦ ee u (ePrime_p2 …)
（LA1:90 同形定义）；nnOfHyp_p3/azimCycle_p3 桥 ↦ nFanPair/sigmaFan 直读
（AZIM_CYCLE_EQ_SIGMA_FAN 桥消失）；dartsOfHyp_p3 = ordPairs ⊔ selfPairs
的 self-pair 排除分支 ↦ dart1OfFan 直读（消失）；hypermapOfFan 投影一律
@instDecidableEqProd 标签（裸投影被 instance synthesis 重标 dartDecEq3
而失配——本块 yk10sdarts/yk10snn 缩写承载）。 -/

/-- 切片（或任意）扇超映射的 dart 集，instDec 标签（= yk9/yk10 逐字拼写）。 -/
private noncomputable def yk10sdarts (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    Finset (V3 × V3) :=
  @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 V E hfan)

/-- 切片（或任意）扇超映射的 nodeMap，instDec 标签。 -/
private noncomputable def yk10snn (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    Equiv.Perm (V3 × V3) :=
  @Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 V E hfan)

/-- dart 集 coe（COMPONENTS_HYPERMAP_OF_FAN 第一分量的同构重标不变式）。 -/
private theorem yk10sdarts_coe (hfan : FAN 0 V E) :
    (↑(yk10sdarts V E hfan) : Set (V3 × V3)) = dart1OfFan V E :=
  (Set.Finite.coe_toFinset (finite_dart1_fan hfan))

/-- `nodeMap` 在 dart1 上 = `nFanPair`（hypermapOfFan 的 `extendPerm` 构造
直接读出）。 -/
private theorem yk10snn_apply (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (yk10snn V E hfan) d = nFanPair 0 V E d := by
  have hmem : d ∈ (finite_dart1_fan hfan).toFinset :=
    (Set.Finite.mem_toFinset (finite_dart1_fan hfan)).mpr hd
  show @Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan) d = nFanPair 0 V E d
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply]
  exact if_pos hmem

/-- 三邻方位矛盾（lf-alpha-w1 `w1_azim3` 逐字副本，世界泛型）。 -/
private theorem yk10_azim3 {V : Set V3} {E : Set (Set V3)} (hfan : Fan.FAN 0 V E)
    {v u0 s q : V3}
    (hu0E : {v, u0} ∈ E) (hsE : {v, s} ∈ E) (hqE : {v, q} ∈ E)
    (hmin1 : azim 0 v u0 s ≤ azim 0 v u0 q)
    (hmin2 : azim 0 v s u0 ≤ azim 0 v s q)
    (hsne : s ≠ u0) : False := by
  have hadd := Fan.sum2_azim_fan hfan hu0E hsE hqE hmin1
  have hncU : ¬ Collinear3 0 v u0 := Fan.fan_not_collinear hfan hu0E
  have hncS : ¬ Collinear3 0 v s := Fan.fan_not_collinear hfan hsE
  have hzero : azim 0 v u0 s ≠ 0 := fun hzz =>
    hsne (Eq.symm (Fan.unique_azim0_point_fan hfan hu0E hsE hzz))
  have hcomp : azim 0 v s u0 = 2 * Real.pi - azim 0 v u0 s := by
    rw [azim_compl hncU hncS, if_neg hzero]
  have hlt := azim_lt_two_pi (v := 0) (w := v) (w1 := u0) (w2 := q)
  linarith

/-- 下界（lf-alpha-w1 `w1TwoLe` 切片镜像）：belt 计数给出
`|ee v E'| = 2·|{d ∈ f | d.1 = v}| ≥ 2`。 -/
private theorem yk10TwoLe {V : Set V3} {E : Set (Set V3)} {b : V3 × V3} {f : Set (V3 × V3)}
    (hfan : FAN 0 V E) (hb : b ∈ dart1OfFan V E)
    (hf : f = orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)) b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (hFF : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = f)
    (hD : @Dih2k (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard) :
    ∀ v ∈ vPrime_p2 V f, 2 ≤ (ee v (ePrime_p2 E f)).ncard := by
  intro v hv
  -- 面 f 的 dart 结构（大世界）：f ⊆ dart1OfFan V E
  have hbd : b ∈ yk10sdarts V E hfan :=
    (Set.Finite.mem_toFinset (finite_dart1_fan hfan)).mpr hb
  have hfdart1 : ∀ d ∈ f, d ∈ dart1OfFan V E := by
    intro d hd
    rw [hf] at hd
    have hsub : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan)) b ⊆ (↑(yk10sdarts V E hfan) : Set (V3 × V3)) :=
      @Hypermap.face_subset_darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan) (x := b) hbd
    rw [← yk10sdarts_coe hfan]
    exact hsub hd
  -- b ∈ 切片 darts
  have hbF : b ∈ f := by
    rw [← hFF]
    exact mem_orbitMap_self _ _
  have hbE : ({b.1, b.2} : Set V3) ∈ ePrime_p2 E f :=
    ⟨b.1, b.2, rfl, hb, hbF⟩
  have hb' : b ∈ yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan' := by
    refine Finset.mem_coe.mpr ?_
    show b ∈ (↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan') : Set (V3 × V3))
    rw [yk10sdarts_coe hfan']
    exact hbE
  -- belt：切片 darts = f ⊔ nn〝f
  have hbelt : (↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan') : Set (V3 × V3))
      = f ∪ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' f) := by
    have h2 := hD.2.1 b hb'
    rw [hFF] at h2
    exact h2.symm
  have hFFsub : f ⊆ (↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan') : Set (V3 × V3)) := by
    intro d hd
    rw [hbelt]
    exact Set.mem_union_left _ hd
  have hfinF : f.Finite := Set.Finite.subset
    (yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan').finite_toSet hFFsub
  have hninj : Function.Injective (yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') :=
    Equiv.injective _
  have hcardI : ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' f).ncard = f.ncard :=
    Set.InjOn.ncard_image fun a _ b' _ hnc => hninj hnc
  have hcard : (yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan').card = 2 * f.ncard := hD.1
  have hdisj : f ∩ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' f)
      = (∅ : Set (V3 × V3)) := by
    have hun := Set.ncard_union_add_ncard_inter f
      ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' f) hfinF
      (hfinF.image (yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
    have hcardU : (f ∪ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' f)).ncard
        = (yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan').card := by
      rw [← hbelt, Set.ncard_coe_finset]
    rw [hcardU, hcardI] at hun
    have h0 : (f ∩ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' f)).ncard = 0 := by
      omega
    rwa [Set.ncard_eq_zero (hfinF.subset Set.inter_subset_left)] at h0
  -- |Sv| = |ee v E'|（dart1 定义的直读，无 self-pair 分支）
  have hcardSv : {d : V3 × V3 |
      d ∈ (↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan') : Set (V3 × V3)) ∧ d.1 = v}.ncard
      = (ee v (ePrime_p2 E f)).ncard := by
    have hSvimg : {d : V3 × V3 |
        d ∈ (↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan') : Set (V3 × V3)) ∧ d.1 = v}
        = (fun w : V3 => (v, w)) '' (ee v (ePrime_p2 E f)) := by
      ext d
      obtain ⟨dv, dw⟩ := d
      constructor
      · rintro ⟨hd, hdv⟩
        have hdv' : dv = v := hdv
        refine ⟨dw, ?_, ?_⟩
        · rw [hdv'] at hd
          rw [yk10sdarts_coe hfan'] at hd
          exact hd
        · rw [hdv']
      · rintro ⟨w, hw, hwe⟩
        have hinj : v = dv ∧ w = dw := by simpa using hwe
        refine ⟨?_, ?_⟩
        · rw [← hinj.1, ← hinj.2, yk10sdarts_coe hfan']
          exact hw
        · rw [hinj.1]
    rw [hSvimg]
    exact Set.InjOn.ncard_image fun a _ b' _ hnc => by simpa using hnc
  -- node 保首坐标（切片世界 = nFanPair，定义性）
  have hnz1 : ∀ z ∈ f, ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') z).1 = z.1 := by
    intro z hz
    have hz1 : z ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
      rw [← yk10sdarts_coe hfan']
      exact hFFsub hz
    rw [yk10snn_apply hfan' hz1]
    rfl
  -- Sv = Tv ⊔ nn〝Tv
  have hsplit : {d : V3 × V3 |
      d ∈ (↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan') : Set (V3 × V3)) ∧ d.1 = v}
      = {d : V3 × V3 | d ∈ f ∧ d.1 = v}
        ∪ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' {d : V3 × V3 | d ∈ f ∧ d.1 = v}) := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hd, hd1⟩
      rcases Set.mem_union _ _ _ |>.mp (hbelt ▸ hd) with hF | hI
      · exact Or.inl ⟨hF, hd1⟩
      · obtain ⟨z, hzF, hzd⟩ := hI
        refine Or.inr ⟨z, ⟨hzF, ?_⟩, hzd⟩
        have h1 : ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') z).1 = d.1 := by
          rw [← hzd]
        rw [← hd1, ← h1, hnz1 z hzF]
    · rintro (⟨hF, hd1⟩ | ⟨z, ⟨hzF, hz1⟩, hzd⟩)
      · refine ⟨?_, hd1⟩
        rw [hbelt]
        exact Set.mem_union_left _ hF
      · refine ⟨?_, ?_⟩
        · rw [hbelt]
          exact Set.mem_union_right _ ⟨z, hzF, hzd⟩
        · rw [← hzd, hnz1 z hzF]
          exact hz1
  have hdisjT : ({d : V3 × V3 | d ∈ f ∧ d.1 = v}
      ∩ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' {d : V3 × V3 | d ∈ f ∧ d.1 = v}))
      = (∅ : Set (V3 × V3)) := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun d hd => ?_
    obtain ⟨hdT, hdI⟩ := hd
    obtain ⟨z, hzT, hzd⟩ := hdI
    have hmemFF : d ∈ (f ∩ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' f) :
        Set (V3 × V3)) :=
      ⟨hdT.1, z, hzT.1, hzd⟩
    rw [hdisj] at hmemFF
    exact hmemFF
  have hTvfin : ({d : V3 × V3 | d ∈ f ∧ d.1 = v}).Finite :=
    hfinF.subset fun d hd => hd.1
  have hTvI : ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') ''
      {d : V3 × V3 | d ∈ f ∧ d.1 = v}).ncard
      = ({d : V3 × V3 | d ∈ f ∧ d.1 = v}).ncard :=
    Set.InjOn.ncard_image fun a _ b' _ hnc => hninj hnc
  have hunT := Set.ncard_union_add_ncard_inter
    {d : V3 × V3 | d ∈ f ∧ d.1 = v}
    ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' {d : V3 × V3 | d ∈ f ∧ d.1 = v})
    hTvfin (hTvfin.image (yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
  rw [← hsplit, hcardSv, hdisjT, Set.ncard_empty, hTvI] at hunT
  -- Tv 非空：v ∈ vPrime 自带出边 dart
  obtain ⟨w0, hw0f⟩ := hv.2
  have hw0E : ({v, w0} : Set V3) ∈ ePrime_p2 E f :=
    ⟨v, w0, rfl, hfdart1 (v, w0) hw0f, hw0f⟩
  have hTvne : {d : V3 × V3 | d ∈ f ∧ d.1 = v}.Nonempty := by
    have hvd : (v, w0) ∈ {d : V3 × V3 |
        d ∈ (↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan') : Set (V3 × V3)) ∧ d.1 = v} := by
      refine ⟨?_, rfl⟩
      rw [yk10sdarts_coe hfan']
      exact hw0E
    have hin : (v, w0) ∈ {d : V3 × V3 | d ∈ f ∧ d.1 = v}
        ∪ ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') '' {d : V3 × V3 | d ∈ f ∧ d.1 = v}) := by
      rw [← hsplit]
      exact hvd
    rcases Set.mem_union _ _ _ |>.mp hin with hT | hI
    · exact ⟨(v, w0), hT⟩
    · obtain ⟨z, hzT, _⟩ := hI
      exact ⟨z, hzT⟩
  have hTv1 : 1 ≤ ({d : V3 × V3 | d ∈ f ∧ d.1 = v}).ncard :=
    (Set.ncard_pos hTvfin).mpr hTvne
  omega

/-- 上界（lf-alpha-w1 `w1SigmaBnd` 切片镜像）：nn² = id + nodeMap = nFanPair
强迫 `sigmaFan v (sigmaFan v u0) = u0`，SIGMA_FAN 极小性两次 + `yk10_azim3`
排除第三邻。 -/
private theorem yk10SigmaBnd {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (hD : @Dih2k (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard) :
    ∀ v ∈ vPrime_p2 V f, (ee v (ePrime_p2 E f)).ncard ≤ 2 := by
  intro v hv
  have hEEsoe : ee v (ePrime_p2 E f) = Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) := by
    ext w
    show ({v, w} : Set V3) ∈ ePrime_p2 E f ↔
      w ∈ Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
    exact properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) v w hfan'
  have hnnSq : ∀ d : V3 × V3,
      (yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan')
        ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') d) = d := by
    intro d
    have h := hD.2.2.2.2.2
    rw [pow_succ, pow_one] at h
    have h' : (yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan' *
        yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan' : Equiv.Perm (V3 × V3)) = 1 := h
    show ((yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan' *
        yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan' : Equiv.Perm (V3 × V3))) d = d
    rw [h']
    rfl
  by_cases hEu : ee v (ePrime_p2 E f) = ∅
  · rw [hEu, Set.ncard_empty]
    exact zero_le
  · obtain ⟨u0, hu0⟩ := Set.nonempty_iff_ne_empty.mpr hEu
    have hu0E : ({v, u0} : Set V3) ∈ ePrime_p2 E f := hu0
    have hu0soe : u0 ∈ Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) := by
      rw [← hEEsoe]; exact hu0
    by_cases hcA : ee v (ePrime_p2 E f) ⊆ {u0}
    · have h1 := Set.ncard_le_ncard hcA (Set.finite_singleton u0)
      have h2 : ({u0} : Set V3).ncard = 1 := Set.ncard_singleton u0
      omega
    · have hneU : Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {u0} := by
        intro he
        refine hcA ?_
        intro q hq
        have hqS : q ∈ Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) := by
          rw [← hEEsoe]; exact hq
        rw [he] at hqS
        simpa using hqS
      obtain ⟨hsm, hsne, hsmin⟩ := Fan.SIGMA_FAN hneU hfan' hu0soe
      set s : V3 := Fan.sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u0 with hsdef
      have hsmE : ({v, s} : Set V3) ∈ ePrime_p2 E f := hsm.1
      have hstep1 : (yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') (v, u0) = (v, s) := by
        rw [yk10snn_apply hfan' hu0E]
        rfl
      have key := hnnSq (v, u0)
      rw [hstep1] at key
      have hstep2 : (yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan') (v, s)
          = (v, Fan.sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v s) := by
        rw [yk10snn_apply hfan' hsmE]
        rfl
      rw [hstep2] at key
      have hz : Fan.sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v s = u0 :=
        congrArg Prod.snd key
      have hneS : Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {s} := by
        intro he
        have hu0s : u0 ∈ ({s} : Set V3) := by rw [← he]; exact hu0soe
        exact hsne (show u0 = s from by simpa using hu0s).symm
      have hsmsoe : s ∈ Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) :=
        (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) v s hfan').mp hsmE
      obtain ⟨-, -, hsmin2⟩ := Fan.SIGMA_FAN hneS hfan' hsmsoe
      rw [hz] at hsmin2
      have hsub2 : ee v (ePrime_p2 E f) ⊆ {u0, s} := by
        intro q hq
        by_cases hqu : q = u0
        · rw [hqu]
          exact Set.mem_insert u0 {s}
        · by_cases hqs : q = s
          · rw [hqs]
            exact Set.mem_insert_of_mem u0 rfl
          · exfalso
            have hqS : q ∈ Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) := by
              rw [← hEEsoe]; exact hq
            exact yk10_azim3 hfan' hu0E hsmE hq (hsmin q hqS hqu) (hsmin2 q hqS hqs) hsne
      have h2le : (ee v (ePrime_p2 E f)).ncard ≤ ({u0, s} : Set V3).ncard :=
        Set.ncard_le_ncard hsub2 (Set.finite_insert.mpr (Set.finite_singleton s))
      rw [Set.ncard_insert_of_notMem (a := u0) (s := {s})
          (fun hmem => hsne (show u0 = s from by simpa using hmem).symm)
          (Set.finite_singleton s),
        Set.ncard_singleton] at h2le
      exact h2le

/-- **lf-alpha-w3 槽引理（W4）**：切片世界 `LocalFan` 的 2-正则合取支。
`hFF` 由 `(yk7_FF_eq_faceOrbit …)` 逐字给出，`hD` 由 `(yk9_Dih2k …)` 逐字给出。 -/
private theorem yk10TwoReg {V : Set V3} {E : Set (Set V3)} {b : V3 × V3} {f : Set (V3 × V3)}
    (hfan : FAN 0 V E) (hb : b ∈ dart1OfFan V E)
    (hf : f = orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)) b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (hFF : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = f)
    (hD : @Dih2k (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard) :
    ∀ u ∈ vPrime_p2 V f, (ee u (ePrime_p2 E f)).ncard = 2 := by
  intro v hv
  exact le_antisymm (yk10SigmaBnd hfan' hD v hv) (yk10TwoLe hfan hb hf hfan' hFF hD v hv)

/-- **ConvexLocalFan (vPrime, ePrime, f) 装配**（JEJTVGB_std_concl 前提①）。
LocalFan 面 = §9k 三件（yk9_Dih2k / yk7_FF_eq_faceOrbit / yk2_FAN_vPrime_ePrime）；
azim≤π 面 = yk6 桥 + FullySurrounded；wedge 面 = 9l.3 主件。 -/
private theorem yk10_convexLocalFan (V : Set V3) (hlpfan : LpFan V (ESTD V))
    {b : V3 × V3} (hb : b ∈ dart1OfFan V (ESTD V)) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) (hk : 2 < f.ncard) :
    ConvexLocalFan (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hV : V.Finite := yk10_packingFinite hlpfan.2.2.2.2 hlpfan.2.2.2.1
  have hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) :=
    yk2_FAN_vPrime_ePrime hfan b hb f hf
  have hD4 := yk9_Dih2k hfan hconf hV b hb f hf hk hfan'
  refine ⟨⟨hfan', b, ?_, ?_, ?_⟩, ?_⟩
  · -- b ∈ 受限 darts
    exact Finset.mem_coe.mpr
      ((yk2_mem_darts_iff hfan' b).mpr (yk9_base_ctx hfan b hb f hf hfan').1)
  · -- f = orbitMap faceMap' b
    exact (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  · -- Dih2k + 切片世界 2-正则（W4 槽）：LocalFan α2 合取支在
    -- (vPrime_p2, ePrime_p2) 上的实例；hFF = yk7_FF_eq_faceOrbit（即第 2 槽
    -- 件的正向）、hD = yk9_Dih2k（= 旧第 3 槽件，提升为 hD4 复用）。
    -- 注：尾槽须以 2-元组 ⟨hD4, _⟩ 整体闭合（Dih2k ∧ ψ）——匿名构造的
    -- 扁平化会把多余项下沉进 Dih2k 的定义性 And 链，故不拆槽。
    exact ⟨hD4, yk10TwoReg hfan hb hf hfan' (yk7_FF_eq_faceOrbit hfan b hb f hf) hD4⟩
  · intro y hy
    refine ⟨?_, yk10_vPrime_subset_wedgeInFanGe V hlpfan hb hf hy⟩
    have hy1 : y ∈ dart1OfFan V (ESTD V) :=
      yk2_faceOrbit_subset_dart1 hfan b hb (by rw [← hf]; exact hy)
    rw [yk6_azimInFan_ePrime_eq hfan hfs b hb f hf hy,
      wk_azimInFan_eq_azimDart hfan hy1]
    exact le_of_lt (hfs y (Set.mem_union_right _ hy1))

/-! #### 9l.5 chord 件（JEJTVGB_std_concl 前提⑥ = HOL local_diag:581） -/

/-- 非边前提：vPrime 内不构成面边的点对，距离 ≥ 2h0。{a,b} ∉ E 支 =
LpFan.3；chord 支 = conforming_diagonal 合取支（GGZWYRM 上游）——
= HOL `diag_not_in_dart`（lp_main_estimate:415）的 pair-dart 重装。 -/
private theorem yk10_diag (V : Set V3) (hlpfan : LpFan V (ESTD V))
    {b : V3 × V3} (hb : b ∈ dart1OfFan V (ESTD V)) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b)
    {a c : V3} (ha : a ∈ vPrime_p2 V f) (hc : c ∈ vPrime_p2 V f) (hac : a ≠ c)
    (hne' : {a, c} ∉ ePrime_p2 (ESTD V) f) :
    2 * h0 ≤ dist a c := by
  by_cases hE : {a, c} ∈ ESTD V
  · exfalso
    have hfan : FAN 0 V (ESTD V) := hlpfan.1
    have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
    have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
    have hcard : ∀ v ∈ V, 1 < (setOfEdge v V (ESTD V)).ncard := hconf.1
    have hfan80 : fan80 0 V (ESTD V) := hconf.2.1
    obtain ⟨-, a', haa'⟩ := Set.mem_setOf_eq.mp ha
    obtain ⟨-, c', hcc'⟩ := Set.mem_setOf_eq.mp hc
    have hfsTl : (hypermapOfFanTl V (ESTD V) hfan).faceSet =
        @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
          (hypermapOfFan 0 V (ESTD V) hfan) := by
      unfold Hypermap.faceSet
      rw [dartsTl_eq, faceMapTl_eq]
    have hface : ((hypermapOfFanTl V (ESTD V) hfan).face b) = f := by
      rw [hf]; rfl
    have hfs_face : f ∈ @Hypermap.faceSet (V3 × V3)
        (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V (ESTD V) hfan) := by
      rw [← hface]
      exact wk_face_mem_faceSet (mem_dartsTl hb)
    have hne : (a, a') ≠ (c, c') := by
      intro he
      exact hac (congrArg Prod.fst he)
    obtain ⟨hncol, h3way⟩ :=
      hconf.2.2.2.2.2 f hfs_face (a, a') haa' (c, c') hcc' hne
    rcases h3way with h1 | h1 | h1
    · -- (a,a') = f1Fan (c,c') = (c', …) ⟹ a = c' ⟹ (c,a) = (c,c') ∈ f
      have ha2 : a = c' := by
        have h5 := congrArg Prod.fst h1
        simpa [f1Fan] using h5
      exact hne' ((yk6_in_ePrime f a c).mpr ⟨hE, Or.inr (by rw [ha2]; exact hcc')⟩)
    · -- (c,c') = f1Fan (a,a') = (a', …) ⟹ c = a' ⟹ (a,c) = (a,a') ∈ f
      have hc2 : c = a' := by
        have h5 := congrArg Prod.fst h1
        simpa [f1Fan] using h5
      exact hne' ((yk6_in_ePrime f a c).mpr ⟨hE, Or.inl (by rw [hc2]; exact haa')⟩)
    · -- affGt {0} {a,c} ⊆ dartsetLeadsIntoFan f：与 (a,c) ∈ dart1 的 xfan-包含夹逼
      have h0V : (0 : V3) ∉ V := hfan.2.2.2.1
      have haV : a ∈ V := ha.1
      have hcV : c ∈ V := hc.1
      have hz0 : (0 : V3) ≠ a := fun he => h0V (he ▸ haV)
      have hzc : (0 : V3) ≠ c := fun he => h0V (he ▸ hcV)
      have hdis : Disjoint ({0} : Set V3) ({a, c} : Set V3) := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        rw [Set.mem_singleton_iff] at hu1
        subst hu1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
        rcases hu2 with h | h
        · exact hz0 h
        · exact hzc h
      -- 中点 ∈ affGt
      have hmid : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c)
          ∈ affGt ({0} : Set V3) ({a, c} : Set V3) := by
        rw [aff_gt_1_2 hdis]
        refine ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        module
      -- affGt ⊆ affGe ⊆ xfan
      have hge : affGt ({0} : Set V3) ({a, c} : Set V3)
          ⊆ affGe ({0} : Set V3) ({a, c} : Set V3) := yk10_affGt_subset_affGe
      have hxfan : affGe ({0} : Set V3) ({a, c} : Set V3) ⊆ xfan 0 V (ESTD V) :=
        AFF_GE_SUBSET_XFAN 0 V (ESTD V) a c hE
      -- dartsetLeadsInto ⊆ yfan
      have hyfan : dartsetLeadsIntoFan 0 V (ESTD V) f ⊆ yfan 0 V (ESTD V) :=
        dartset_leads_into_subset_yfan hfan hcard hfan80 hfs_face
      have hmid2 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c
          ∈ dartsetLeadsIntoFan 0 V (ESTD V) f := h1 hmid
      have hmid3 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c ∈ yfan 0 V (ESTD V) :=
        hyfan hmid2
      have hmid4 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c ∈ xfan 0 V (ESTD V) :=
        hxfan (hge hmid)
      unfold yfan at hmid3
      exact hmid3.2 hmid4
  · -- {a,c} ∉ E：LpFan.3
    exact yk6_local_diag_notE hlpfan f ha hc hac hE

/-! #### 9l.6 tauK 共享装配 + 三枚 e2e -/

/-- tau4/5/6 共享装配：dTame k ≤ tauVEF（面 d）。 -/
private theorem yk10_tauK_aux (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6)
    {d : V3 × V3} (hd1 : d ∈ dart1OfFan V (ESTD V))
    (hcard : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = k) :
    dTame k ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hV : V.Finite := yk10_packingFinite hpack hsub
  have hfo : (hypermapOfFanTl V (ESTD V) hfan).face d
      = yk2_faceOrbit 0 V (ESTD V) hfan d := rfl
  set f := (hypermapOfFanTl V (ESTD V) hfan).face d with hfd
  have hk2 : 2 < f.ncard := by rw [hcard]; omega
  have hk4' : 4 ≤ f.ncard := by rw [hcard]; exact hk4
  have hcl := yk10_convexLocalFan V hlpfan hd1 hfo hk2
  have h4le : 4 ≤ (vPrime_p2 V f).ncard :=
    yk8_four_le_ncard_vPrime hfan hconf hV d hd1 f hfo hk4'
  have h6le : (vPrime_p2 V f).ncard ≤ 6 := by
    have hle := yk6_ncard_vPrime_le hfan d hd1 f hfo
    rw [hcard] at hle
    exact le_trans hle hk6
  have hdiag : ∀ v w : V3, v ≠ w → v ∈ vPrime_p2 V f → w ∈ vPrime_p2 V f →
      {v, w} ∉ ePrime_p2 (ESTD V) f → 2 * h0 ≤ dist v w :=
    fun v w hvw hv hw hne => yk10_diag V hlpfan hd1 hfo hv hw hvw hne
  have hstd : ∀ v w : V3, {v, w} ∈ ePrime_p2 (ESTD V) f →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := fun v w hw => yk6_local_std hfan hpack f hw
  have hkey := hineq (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f hcl
    (yk6_packing_vPrime f hpack) (yk6_vPrime_sub_ballAnnulus f hsub) h4le h6le
    hdiag hstd
  rw [yk8_ncard_vPrime_eq hfan hconf hV d hd1 f hfo, hcard] at hkey
  rw [yk6_tauVEF_eq_tauFun_ePrime hlpfan d hd1 f hfo]
  exact hkey


/-! ### 9l.6b —— 三枚 ineq_tauK_tauVEF_std（原 :2075-2138）（原行位搬迁至此，陈述逐字节未改，占位行已收口删除） -/
/-- HOL `ineq_tau4_tauVEF_std`（`lp_main_estimate-compiled.hl:796-817`）。
真证明 2026-10-23（Lane AT，§9l）：JEJTVGB_std_concl 在 (vPrime, ePrime, f)
上的实例（ConvexLocalFan = §9l.4 装配；ncard 界 = §9j/§9i 件；非边前提 =
§9l.5 chord 件；边前提 = yk6_local_std），经 yk6_tauVEF_eq_tauFun_ePrime 回写。 -/
theorem ineq_tau4_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 4 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0.206 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hdarts, hcard⟩ := hd
  rw [← wk_dtame4]
  exact yk10_tauK_aux V hlpfan hineq (le_refl 4) (by omega) (dartsTl_mem hdarts) hcard

/-- HOL `ineq_tau5_tauVEF_std`（`lp_main_estimate-compiled.hl:889-915`）。
真证明 2026-10-23（Lane AT，§9l）：同 tau4 装配（K=5 差分仅在 dTame 5 =
0.4819 的数值件与 ncard f = 5）。 -/
theorem ineq_tau5_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 5 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0.4819 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hdarts, hcard⟩ := hd
  rw [← wk_dtame5]
  exact yk10_tauK_aux V hlpfan hineq (by omega) (by omega) (dartsTl_mem hdarts) hcard

/-- HOL `ineq_tau6_tauVEF_std`（`lp_main_estimate-compiled.hl:988-1015`）。
真证明 2026-10-23（Lane AT，§9l）：同 tau4 装配（K=6 差分仅在 dTame 6 =
0.712 的数值件与 ncard f = 6）。 -/
theorem ineq_tau6_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 6 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0.712 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hdarts, hcard⟩ := hd
  rw [← wk_dtame6]
  exact yk10_tauK_aux V hlpfan hineq (by omega) (le_refl 6) (dartsTl_mem hdarts) hcard


/-! ### 9l.6c —— MQMSMAB_adm1（原 :6336-6368，消费上方三枚 tau）（原行位搬迁至此，陈述逐字节未改，占位行已收口删除） -/
/-- MQMSMAB 步 21-41（adm_1）：`w f = tauVEF` 时 adm_1 成立——tame_9a 给
`3 ≤ card(face d) ≤ 6`，枚举 {3,4,5,6} 各引 `ineq_tauK_tauVEF_std`
（JEJTVGB 前提由 `hmain.2.1`/`hmain.1` 分量直接供给，= HOL :60-64 的
h_main 重写步）。 -/
theorem MQMSMAB_adm1 (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hmain : lp_main_estimate)
    (h9a : Tame9a (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    Adm1 (hypermapOfFanTl V (ESTD V) hlpfan.1) (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro d hd
  obtain ⟨h3, h6⟩ := h9a d hd
  by_cases hn3 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 3
  · rw [hn3]
    show (0 : ℝ) ≤ tauVEF_p2 V (ESTD V)
      ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d)
    exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 d (Set.mem_setOf_eq.mpr ⟨hd, hn3⟩)
  by_cases hn4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 4
  · rw [hn4]
    show (0.206 : ℝ) ≤ tauVEF_p2 V (ESTD V)
      ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d)
    exact ineq_tau4_tauVEF_std V hlpfan hmain.1 d (Set.mem_setOf_eq.mpr ⟨hd, hn4⟩)
  by_cases hn5 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 5
  · rw [hn5]
    show (0.4819 : ℝ) ≤ tauVEF_p2 V (ESTD V)
      ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d)
    exact ineq_tau5_tauVEF_std V hlpfan hmain.1 d (Set.mem_setOf_eq.mpr ⟨hd, hn5⟩)
  by_cases hn6 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 6
  · rw [hn6]
    show (0.712 : ℝ) ≤ tauVEF_p2 V (ESTD V)
      ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d)
    exact ineq_tau6_tauVEF_std V hlpfan hmain.1 d (Set.mem_setOf_eq.mpr ⟨hd, hn6⟩)
  · have hb := h3
    have hb2 := h6
    omega


/-! ### 9l.6d —— MQMSMAB_tame13a + MQMSMAB（原 :6403-6436，消费 adm1）（原行位搬迁至此，陈述逐字节未改，占位行已收口删除） -/
/-- MQMSMAB 步 15-20（tame_13a）：见证 `w f = tauVEF`，adm_1/2/3 三分量
+ `sum_tauVEF_upper_bound`（≤ 4π−20sol0）+ Flyspeck 常数算术收
`total_weight < tgt`（步 18-19：12 ≤ scriptL V 由 contravening 第三合取项）。 -/
theorem MQMSMAB_tame13a (V : Set V3) (hc : Contravening V) (hlpfan : LpFan V (ESTD V))
    (hmain : lp_main_estimate) (hineq : KcblrqcIneqDef)
    (h9a : Tame9a (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    Tame13a (hypermapOfFanTl V (ESTD V) hlpfan.1) := by
  refine ⟨fun f => tauVEF_p2 V (ESTD V) f, ⟨MQMSMAB_adm1 V hlpfan hmain h9a,
    MQMSMAB_adm2 V hc hlpfan hmain hineq, MQMSMAB_adm3 V hc hlpfan hmain hineq⟩, ?_⟩
  have hscript : (12 : ℝ) ≤ scriptL V := le_of_lt hc.2.2.1
  have hsum := sum_tauVEF_upper_bound V (ESTD V) hlpfan.1 hlpfan.2.1 hscript
  show setSum (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet
      (fun f => tauVEF_p2 V (ESTD V) f) < tgt
  exact lt_of_le_of_lt hsum four_pi_sub_20_sol0_lt_tgt

/-- HOL `Mqmsmab.MQMSMAB`（MQMSMAB-compiled.hl:30-80）本章帽石（`hypermapOfFanTl`
折算版）：`contravening V` + `FAN 0 V (ESTD V)` + `lp_main_estimate` +
`kcblrqc_ineq_def` 消费切片 ⟹ `tame_planar_hypermap`。十二合取逐项：tame_1 ←
JGTDEBU2（plain）+JGTDEBU1（planar）；tame_2 ← JGTDEBU3+JGTDEBU4；tame_3/4/5a/8 ←
JGTDEBU5/6/7/8；tame_9a ← **CRTTXAT**（消费点，HOL 步 5：
`CRTTXAT (JGTDEBU4 contrV) (fully_surrounded_perimeter_bound fanV f_surr)`）；
tame_10/11a ← JGTDEBU10/11；tame_11b/12o ← SZIPOAS/BDJYFFB1；tame_13a ←
`MQMSMAB_tame13a`。Assembly 侧 `mqmsmab` 消费时经 §0b congr 家族换实例。 -/
theorem MQMSMAB (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V))
    (hmain : lp_main_estimate) (hineq : KcblrqcIneqDef) :
    TamePlanarHypermap (hypermapOfFanTl V (ESTD V) hfan) := by
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan V hc
  have h9a := CRTTXAT (fun V' hfan' hc' => JGTDEBU4 V' hc' hfan') V hc hfan
    (fully_surrounded_perimeter_bound V (ESTD V) hlpfan.1 hlpfan.2.1)
  exact ⟨⟨JGTDEBU2 V hc hfan, JGTDEBU1 V hc hfan⟩,
    ⟨JGTDEBU3 V hc hfan, JGTDEBU4 V hc hfan⟩, JGTDEBU5 V hc hfan, JGTDEBU6 V hc hfan,
    JGTDEBU7 V hc hfan, JGTDEBU8 V hc hfan, h9a, JGTDEBU10 V hc hfan,
    JGTDEBU11 V hc hfan, SZIPOAS hineq V hc hfan, BDJYFFB1 V hc hmain hineq hfan,
    MQMSMAB_tame13a V hc hlpfan hmain hineq h9a⟩


/-! ### 9m. ykit11 波（Lane AW 2026-10-23）：perimeter 精确降债波——
`fully_surrounded_perimeter_bound` 的 WSEWPCH 核收敛桥落地（纯追加，
yk11_* 前缀）。

HOL 五步装配（`lp_main_estimate-compiled.hl` §PerimeterBound :1473-1543）
在树内的对应物盘点与本波结论：
  步 1（face 表示 f = face d）= `Hypermap.face_representation`
    （hypermap.hl:2737 同名折算，树内真证）；
  步 2/3（face 和到顶点轨道和的重表达：local_fan 版 lemma_face_representation +
    sum_face_rho_node1 + `Polar_fan.FAN_PERIMETER`）= 本波**免除**：
    §9l.4 `yk10_convexLocalFan` 已对每个 face 给出
    `ConvexLocalFan (vPrime_p2, ePrime_p2, f)`，而周长和
    `setSum f (fun d => arcV 0 d.1 d.2)` 本身就是 WSEWPCH 的内容对象，
    `fanPerimeter`/rho_node1 轨道重表达可整体绕过——三桥自此不在依赖图上；
  步 4/5 = WSEWPCH 核 + f_surr_localization_convex_local（后者已被
    `yk10_convexLocalFan` 覆盖）。唯一残余锚 = **WSEWPCH 核**。

WSEWPCH 核（polar_fan.hl:2213）的依赖树现状（CIZMRRH 三分 + CARD V 良基
归纳三分支）：
  - circular 分支：KCHMAMG（local_lemmas.hl:3197）⟹ 全顶点共面于过 0 平面 +
    azim_cycle = rho_node1 + 逐点 azim = arcV，求和 = 2π 走
    ORDER_AZIM_SUM2Pi0——**求和引擎已在树内真证**（PackingAuto25:8921
    `ORDER_AZIM_SUM2Pi0`；PackingAuto22:7562 `ORDER_AZIM_SUM2Pi` 同）；
    **本支已收口**：`FAN_PERIMETER_LE_2PI_OF_CIRCULAR`（LocalAuto7:7134，标准三）；
  - lunar 分支：共线对劈半，周长和 = 两片平面扇 azim 望远镜和 ≤ π + π
    （COLLINEAR_AZIM_0_OR_PI 收口）；**本支已收口**：
    `FAN_PERIMETER_LE_2PI_OF_LUNAR`（LocalAuto7:4838，标准三），
    RHO_NODE1_MONO_WITH_AZIM 与 ITER 轨道 kit 已在 LA7 内落地；
  - generic 分支：内角全 < π 时走极扇 `BGMIFTE`（**已真证** LocalAuto7:7300，
    标准五合取，标准三）+ `polarFan` 构造（**已在 LA7:3727 定义**）；存在平角
    （interior_angle1 = π）顶点时直 dart 分裂成两小扇用归纳（W12 straight 支，
    件已起：`p12a_*`/`p12b_*`，`UNION_AFF_GE_1_2` 已真证）；
  - 三分前提 CIZMRRH（WRGCVDR.hl:3056；**已真证 LocalAuto3:2734，标准三**——
    旧注记「LocalAuto3:1881 同名件为桩」作废，1881 现为无关 private 辅助区）。
  即残余锚 = 极扇/局部扇深章整章（LocalAuto7 头注 DISCHARGES 契约本体），
  非单波机械件，需专职 lane 多波推进。

本波落地 `yk11_perimeterBound_of_core`：把 `PerimeterBound` 收敛为**单锚**
hcore（WSEWPCH 核的 Lean 渲染，face-和形，与 fanPerimeter 表达解耦）。
原位 `fully_surrounded_perimeter_bound` 及其 NEEDS 注记按纪律未动；下一波
真证 hcore 后，以 `exact yk11_perimeterBound_of_core V hlpfan
yk11_WSEWPCH_core` 一类单行装配即可闭合（建议新核心件命名
yk11_WSEWPCH_core，陈述逐字同 hcore）。 -/

/-- **PerimeterBound ⟸ WSEWPCH 核**（ykit11 装配桥）。hcore 即 HOL
`WSEWPCH`（polar_fan.hl:2213，`convex_local_fan ⟹ fan_perimeter ≤ 2π`）的
Lean 渲染：Content 对象直接取面-和 `setSum g (fun d => arcV 0 d.1 d.2)`
（对 LocalFan 面，此和与 fanPerimeter 经 FAN_PERIMETER 轨道重表达相等，
本桥无需该方向）。装配 = HOL 五步的树内对应：face 表示 =
`Hypermap.face_representation`；face ≥ 3 元 = `CARD_FACE_GE_3_TL` +
`SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL`（FullySurrounded 逐 dart 供给）；
ConvexLocalFan 面 = §9l.4 `yk10_convexLocalFan`；末端 = hcore 在
`(vPrime_p2 V g, ePrime_p2 (ESTD V) g, g)` 上的实例。 -/
private theorem yk11_perimeterBound_of_core (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hcore : ∀ (U : Set V3) (E' : Set (Set V3)) (g : Set (V3 × V3)),
      ConvexLocalFan U E' g → setSum g (fun d => arcV (0 : V3) d.1 d.2) ≤ 2 * Real.pi) :
    PerimeterBound V (ESTD V) hlpfan.1 := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hsurr : FullySurrounded V (ESTD V) := hlpfan.2.1
  intro f hfset
  obtain ⟨d, hd, rfl⟩ := Hypermap.face_representation _ hfset
  have hd1 : d ∈ dart1OfFan V (ESTD V) := dartsTl_mem hd
  have hcard : ∀ v ∈ V, 3 ≤ (setOfEdge v V (ESTD V)).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (fun e he _ => hsurr e he)
  have h3 : 3 ≤ ((hypermapOfFanTl V (ESTD V) hfan).face d).ncard :=
    CARD_FACE_GE_3_TL hfan hd1 hcard
  have hfo : ((hypermapOfFanTl V (ESTD V) hfan).face d)
      = yk2_faceOrbit 0 V (ESTD V) hfan d := rfl
  have hcl := yk10_convexLocalFan V hlpfan hd1 hfo (by omega)
  exact hcore _ _ _ hcl

/-! ### 9l.6d —— hLP M2.5 三族 diag3/pent-diag public wrappers
（lane `hlp-m25-faceonly-w1` 上游补件，2026-12-10；纯新增，既有声明零改动）

HOL 对应：`ineq_tau4_diag3_tauVEF`（`lp_main_estimate-compiled.hl:1234`）与
`ineq_tau5_diags_tauVEF`（`:1329`）。数值核直接消费 `lp_main_estimate` 的
`JEJTVGB_quad_diag_concl`（`hmain.2.2.2.2.2`）/ `JEJTVGB_pent_diag_concl`
（`hmain.2.2.1`），装配复用本文件既有的 `yk10_*`/`yk6_*`/`yk8_*` 私有件。
`hnonedge` 前提 = HOL 定理里的 `y4'` 界在局部 fan（`vPrime_p2`/`ePrime_p2`）
上的形式（4-面恰两条非边、5-面恰五条非边）。 -/

/-- `ineq_tau4_diag3_tauVEF` 装配（k=4，非边 `≥ 3`）。 -/
private theorem yk10_tau4_diag3_aux (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_quad_diag_concl) {d : V3 × V3}
    (hd1 : d ∈ dart1OfFan V (ESTD V))
    (hcard : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 4)
    (hdiag : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      (3 : ℝ) ≤ dist v w) :
    (0.467 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hV : V.Finite := yk10_packingFinite hpack hsub
  have hfo : (hypermapOfFanTl V (ESTD V) hfan).face d = yk2_faceOrbit 0 V (ESTD V) hfan d := rfl
  set f := (hypermapOfFanTl V (ESTD V) hfan).face d with hfd
  have hk2 : 2 < f.ncard := by rw [hcard]; omega
  have hcl := yk10_convexLocalFan V hlpfan hd1 hfo hk2
  have h4eq : (vPrime_p2 V f).ncard = 4 := by
    rw [yk8_ncard_vPrime_eq hfan hconf hV d hd1 f hfo, hcard]
  have hdiag' : ∀ v w : V3, v ≠ w → v ∈ vPrime_p2 V f → w ∈ vPrime_p2 V f →
      {v, w} ∉ ePrime_p2 (ESTD V) f → (3 : ℝ) ≤ dist v w := by
    intro v w hvw hv hw hne
    exact hdiag v w hvw (hfd ▸ hv) (hfd ▸ hw) (hfd ▸ hne)
  have hstd : ∀ v w : V3, {v, w} ∈ ePrime_p2 (ESTD V) f →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := fun v w hw => yk6_local_std hfan hpack f hw
  have hkey := hineq (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f hcl
    (yk6_packing_vPrime f hpack) (yk6_vPrime_sub_ballAnnulus f hsub) h4eq hdiag' hstd
  rw [yk6_tauVEF_eq_tauFun_ePrime hlpfan d hd1 f hfo]
  exact hkey

/-- `ineq_tau5_diags_tauVEF` 装配（k=5，非边 `≥ sqrt8`）。 -/
private theorem yk10_tau5_diags_aux (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_pent_diag_concl) {d : V3 × V3}
    (hd1 : d ∈ dart1OfFan V (ESTD V))
    (hcard : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 5)
    (hdiag : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) :
    (0.616 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hV : V.Finite := yk10_packingFinite hpack hsub
  have hfo : (hypermapOfFanTl V (ESTD V) hfan).face d = yk2_faceOrbit 0 V (ESTD V) hfan d := rfl
  set f := (hypermapOfFanTl V (ESTD V) hfan).face d with hfd
  have hk2 : 2 < f.ncard := by rw [hcard]; omega
  have hcl := yk10_convexLocalFan V hlpfan hd1 hfo hk2
  have h5eq : (vPrime_p2 V f).ncard = 5 := by
    rw [yk8_ncard_vPrime_eq hfan hconf hV d hd1 f hfo, hcard]
  have hdiag' : ∀ v w : V3, v ≠ w → v ∈ vPrime_p2 V f → w ∈ vPrime_p2 V f →
      {v, w} ∉ ePrime_p2 (ESTD V) f → Real.sqrt 8 ≤ dist v w := by
    intro v w hvw hv hw hne
    exact hdiag v w hvw (hfd ▸ hv) (hfd ▸ hw) (hfd ▸ hne)
  have hstd : ∀ v w : V3, {v, w} ∈ ePrime_p2 (ESTD V) f →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := fun v w hw => yk6_local_std hfan hpack f hw
  have hkey := hineq (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f hcl
    (yk6_packing_vPrime f hpack) (yk6_vPrime_sub_ballAnnulus f hsub) h5eq hdiag' hstd
  rw [yk6_tauVEF_eq_tauFun_ePrime hlpfan d hd1 f hfo]
  exact hkey

/-- **HOL `ineq_tau4_diag3_tauVEF`**（`lp_main_estimate-compiled.hl:1234`）：
4-dart 的局部 4-fan 非边 `≥ 3`（= 两条对角 `y4' ≥ 3` 的局部形式）⟹
`0.467 ≤ tauVEF`。数值核 = `hmain.2.2.2.2.2`（`JEJTVGB_quad_diag_concl`）。 -/
theorem ineq_tau4_diag3_tauVEF (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_quad_diag_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 4 (hypermapOfFanTl V (ESTD V) hlpfan.1))
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      (3 : ℝ) ≤ dist v w) :
    (0.467 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hdarts, hcard⟩ := hd
  exact yk10_tau4_diag3_aux V hlpfan hineq (dartsTl_mem hdarts) hcard hnonedge

/-- **HOL `ineq_tau5_diags_tauVEF`**（`lp_main_estimate-compiled.hl:1329`）：
5-dart 的局部 5-fan 非边 `≥ sqrt8`（= 五条对角 `y4' ≥ sqrt8` 的局部形式）⟹
`0.616 ≤ tauVEF`。数值核 = `hmain.2.2.1`（`JEJTVGB_pent_diag_concl`）。 -/
theorem ineq_tau5_diags_tauVEF (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_pent_diag_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 5 (hypermapOfFanTl V (ESTD V) hlpfan.1))
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) :
    (0.616 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hdarts, hcard⟩ := hd
  exact yk10_tau5_diags_aux V hlpfan hineq (dartsTl_mem hdarts) hcard hnonedge


/-! ## Gap-4 (`hlp-modelsatx-m2-gap4`): `ineq_tau4_pro_tauVEF`

The quad-`pro` companion of `ineq_tau4_diag3_tauVEF`: the numeric core
`JEJTVGB_quad_pro_concl` (`hmain.2.2.2.2.1`, HOL `appendix.hl:166`) at a
4-dart with one exceptional edge in `[2h0, sqrt 8]` and all non-edges
`≥ sqrt 8`.  Wrapper shape mirrors the HOL `ineq_tau4_pro_tauVEF_aux`
(`lp_main_estimate-compiled.hl:1134`); the exceptional-edge witness for
`quad_pro_concl` is `{d.1, d.2}` and `yk6_local_std` supplies the other
edges' `[2, 2h0]` bounds.
-/

/-- `yk10_tau4_pro_aux`: the `quad_pro` numeric core at k=4 with exceptional
edge `{d.1, d.2}` (`2h0 ≤ y6 ≤ sqrt8`) and non-edges `≥ sqrt8`. -/
private theorem yk10_tau4_pro_aux (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_quad_pro_concl) {d : V3 × V3}
    (hd1 : d ∈ dart1OfFan V (ESTD V))
    (hcard : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 4)
    (hex : 2 * h0 ≤ y6Fan d ∧ y6Fan d ≤ Real.sqrt 8)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) :
    (0.477 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hV : V.Finite := yk10_packingFinite hpack hsub
  have hfo : (hypermapOfFanTl V (ESTD V) hfan).face d = yk2_faceOrbit 0 V (ESTD V) hfan d := rfl
  set f := (hypermapOfFanTl V (ESTD V) hfan).face d with hfd
  have hk2 : 2 < f.ncard := by rw [hcard]; omega
  have hcl := yk10_convexLocalFan V hlpfan hd1 hfo hk2
  have h4eq : (vPrime_p2 V f).ncard = 4 := by
    rw [yk8_ncard_vPrime_eq hfan hconf hV d hd1 f hfo, hcard]
  have hdiag' : ∀ v w : V3, v ≠ w → v ∈ vPrime_p2 V f → w ∈ vPrime_p2 V f →
      {v, w} ∉ ePrime_p2 (ESTD V) f → Real.sqrt 8 ≤ dist v w := by
    intro v w hvw hv hw hne
    exact hnonedge v w hvw (hfd ▸ hv) (hfd ▸ hw) (hfd ▸ hne)
  -- exceptional-edge witness {d.1, d.2}
  have hmemdart : d ∈ f := by
    rw [hfd]; exact Hypermap.mem_face_self _ _
  have hmemE : ({d.1, d.2} : Set V3) ∈ ePrime_p2 (ESTD V) f := by
    rw [yk6_in_ePrime]
    exact ⟨hd1, Or.inl hmemdart⟩
  have hstd : ∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 (ESTD V) f →
      ({v, w} : Set V3) ≠ ({d.1, d.2} : Set V3) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
    intro v w hw _
    exact yk6_local_std hfan hpack f hw
  have hexw : ∃ v0 w0 : V3,
      (∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 (ESTD V) f →
        ({v, w} : Set V3) ≠ ({v0, w0} : Set V3) →
        2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
      ({v0, w0} : Set V3) ∈ ePrime_p2 (ESTD V) f ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8 :=
    ⟨d.1, d.2, hstd, hmemE, by simpa [y6Fan] using hex.1,
      by simpa [y6Fan] using hex.2⟩
  have hkey := hineq (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f hcl
    (yk6_packing_vPrime f hpack) (yk6_vPrime_sub_ballAnnulus f hsub) h4eq hdiag' hexw
  rw [yk6_tauVEF_eq_tauFun_ePrime hlpfan d hd1 f hfo]
  exact hkey

/-- **HOL `ineq_tau4_pro_tauVEF`** (`lp_main_estimate-compiled.hl:1184`,
aux at `:1134`): a 4-dart with one exceptional edge `y6 ∈ [2h0, sqrt8]`,
all other edges in `[2, 2h0]` and all non-edges `≥ sqrt8` (the `quad_pro`
split-pentagon branch) satisfies `0.477 ≤ tauVEF`.  Numeric core =
`hmain.2.2.2.2.1` (`JEJTVGB_quad_pro_concl`). -/
theorem ineq_tau4_pro_tauVEF (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_quad_pro_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 4 (hypermapOfFanTl V (ESTD V) hlpfan.1))
    (hex : 2 * h0 ≤ y6Fan d ∧ y6Fan d ≤ Real.sqrt 8)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) :
    (0.477 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hdarts, hcard⟩ := hd
  exact yk10_tau4_pro_aux V hlpfan hineq (dartsTl_mem hdarts) hcard hex hnonedge

#print axioms yk10_tau4_pro_aux
#print axioms ineq_tau4_pro_tauVEF

end Kepler.Text.TameLp
