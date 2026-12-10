import Kepler.Text.TameLp
import Kepler.Nli.KcblrqcT0.T0Atoms  -- kc-t0-atoms-w1（2026-12-01）：切片② r=0 行 (0,3)/(1,3)/(2,2) 三原子真证接线
import Kepler.Nli.Kc.AzimBridge  -- kc-geom-bridge-w1（2026-12-01）：切片①b/c azim 几何桥真证接线
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Root573  -- lp-5735-packed-close-w1（2026-12-08）：切片①a 5735387903 packed K2T 接线
import Kepler.Nli.Kc.BatchAPBridge  -- lp-batchA-close-w2（2026-12-09）：切片②③④ Batch A 8 条原子真证接线
import Kepler.Nli.Kc.Q3Q4RowWiring  -- kc-16-q3-wiring-w1（2026-12-10）：10 条 Q3 r=0 行接线
import Kepler.Nli.Kc.Q3Q4RowWiring2  -- kc-16-q3-wiring-w1（2026-12-10）：3 条 Q3 False 行接线
import Kepler.Nli.Kc.KcQ3PerDartNoLp  -- kc-16-q3-wiring-w1（2026-12-10）：no-hlpineq 逐 dart Q3 供给
import Kepler.Nli.Kc.KcQ4PerDartNoLp  -- kc-q4-final-close-w1（2026-12-10）：no-hlpineq 逐 dart Q4 + p3 供给

/-!
  Kepler/Nli/Assembly/NliKcblrqcSplit — direct-split-w1（2026-11-30）：
  `KcblrqcIneqDef` 拆条的 30 条原子子债（3 azim + 20 r=0 行 + 6 r>0 False 行
  + 1 (5,0,1) 三角和）。**本模块单独存在的唯一原因 = 实例环境**：原子陈述
  （`hypermapOfFanTl`/`typeOfNode` 等带 `[DecidableEq (V3×V3)]` 隐参）必须在
  与 TameLp/Part01 相同的实例解析下 elaborate——Assembly 脊柱文件（含消费者
  Kepler/Nli/Assembly/Nli.lean）顶部有 dartDecEq2 `[local instance 0]` 实例盾
  （A7，2026-10-12），该盾下重写合取原子得到的 Decidable 实例与
  `KcblrqcIneqDef` 冻结体（TameLp/Part01.lean:486-507，陈述冻结）非 defeq
  ——2026-11-30 直挂拆条车道实测 53 条 instance-mismatch（logs/nli_split.log）。
  本模块 import 面 = TameLp 同源、无实例盾，原子陈述与冻结合取逐字实例一致。
  前台 `Kepler.Assembly.nliKcblrqcIneqDef`（Nli.lean）由这 30 条原子纯组合
  证明（位置分派，零新数学）。零新增公理；子债 `:= sorry`（预期含 sorryAx）；
  禁 True 占位/回落闭合。registry 对账：`kcblrqcIneqDefIds` 28 键全部为 LP
  共享（28/28 在 lpIneqTable，LP 块逐键具名）；严格 per-id（28）不能作前台
  纯组合拆（前台语义原子=30 ≠ 28，24 条 id 行级映射未盘点，RECON §8）。 -/

namespace Kepler.Assembly
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! **直挂债拆条（direct-split-w1，2026-11-30）——分量 6/6 `nliKcblrqcIneqDef`
的 30 条原子子债（3 azim + 20 r=0 行 + 6 r>0 False 行 + 1 (5,0,1) 三角和）。
陈述 = `KcblrqcIneqDef`（TameLp/Part01.lean:486-507，陈述冻结）的合取原子逐
字节转录：切片①按内层 ∧ 拆 3 条 azim 原子（两条三角边界各对应一条机器
ineq，RECON §1.1 ①a/①b：5735387903=lo / 5490182221=hi；①c 非三角=2570626711）；
切片②按 cdTetatPairs 20 对拆行；切片③按 6 型列表拆 False；切片④单原子。
**registry 对账**：`kcblrqcIneqDefIds` 28 键全部 ∈ lpIneqTable（28/28 LP 共享，
本车道 LP 块已逐键具名）——严格 per-id（28）不能作前台纯组合拆（前台语义
合取原子=30 ≠ 28，且 24 条 id 的行级映射未盘点，RECON §8）；3 条 azim id
与原子精确对位见下注记。前台证明 = 30 原子纯组合（位置分派，零新数学）。
接口预留（收尾车道，本车道不证明）：**切片① 2570626711 半边** =
`nliKcblrqcAzimNontri`。勘误（2026-11-30，`kcblrqc-slice1-w1`）：原注记「证书
幸存 legacy 位 C2570626711p200，接线+粘合」**不成立**——幸存的 p200 是 279 叶
角子盒小样（y1-3∈[2.455,2.52]、y4 钉死、y5-6∈[2.39,2.52]），非全案盒
[2,2.52]³×{2.52}×[2,2.52]² 覆盖；且前台体是几何层陈述，HOL 桥四件
（CONTRAVENING_AZIM_DART_EQ_DIH_Y 等）Lean 树全零命中。闭合需全量重发
（农场级 [EST]）或区域结构化新数学 + 几何桥，详见
`~/c17_backup/lane_snapshots/kcblrqc-slice1-w1/DELIVERY.md` §3。 -/
/-- 切片①a：三角面 azim 下界 ↔ 机器 ineq `5735387903`（ineq.hl:2710-2717）。 -/
theorem nliKcblrqcAzimTriLo :
  ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (y : V3 × V3), Contravening V →
    y ∈ dartOfFan V (ESTD V) →
    (((hypermapOfFanTl V (ESTD V) hfan).face y).ncard = 3 →
        (0.852:ℝ) < azimDart V (ESTD V) y) :=
  Kepler.Nli.Kc.kcAzimTriLo_of_lp573 Kepler.Text.TaylorSecond.NLI6.C5735387903.lp573_proved

/-- 切片①b：三角面 azim 上界 ↔ 机器 ineq `5490182221`（ineq.hl:2722-2729；C549 族）。 -/
theorem nliKcblrqcAzimTriHi :
  ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (y : V3 × V3), Contravening V →
    y ∈ dartOfFan V (ESTD V) →
    (((hypermapOfFanTl V (ESTD V) hfan).face y).ncard = 3 →
        azimDart V (ESTD V) y < (1.893:ℝ)) := Kepler.Nli.Kc.kcAzimTriHi

/-- 切片①c：非三角面 azim 下界 ↔ 机器 ineq `2570626711`（证书幸存 legacy 位）。接口预留。 -/
theorem nliKcblrqcAzimNontri :
  ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (y : V3 × V3), Contravening V →
    y ∈ dartOfFan V (ESTD V) →
    (3 < ((hypermapOfFanTl V (ESTD V) hfan).face y).ncard →
        (1.15:ℝ) < azimDart V (ESTD V) y) := Kepler.Nli.Kc.kcAzimNontri

/-- 切片② r=0 行 (0,3)：bTame 0 3 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_0_3 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 3, 0) →
      bTame 0 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.KcblrqcT0.nliKcblrqcR0_0_3

/-- 切片② r=0 行 (0,4)：bTame 0 4 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_0_4 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 4, 0) →
      bTame 0 4 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_0_4_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (0,5)：bTame 0 5 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_0_5 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 5, 0) →
      bTame 0 5 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_0_5_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (1,2)：bTame 1 2 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_1_2 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 2, 0) →
      bTame 1 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring2.nliKcblrqcR0_1_2_of_certs hmain V hfan hc d hd htype
    Kepler.Nli.Kc.Q4NoLp.kcP3Certified
    (Kepler.Nli.Kc.Q4NoLp.kcQ4PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (1,3)：bTame 1 3 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_1_3 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 3, 0) →
      bTame 1 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.KcblrqcT0.nliKcblrqcR0_1_3

/-- 切片② r=0 行 (1,4)：bTame 1 4 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_1_4 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 4, 0) →
      bTame 1 4 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_1_4_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (2,1)：bTame 2 1 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_2_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 1, 0) →
      bTame 2 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring2.nliKcblrqcR0_2_1_of_certs hmain V hfan hc d hd htype
    Kepler.Nli.Kc.Q4NoLp.kcP3Certified
    (Kepler.Nli.Kc.Q4NoLp.kcQ4PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (2,2)：bTame 2 2 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_2_2 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 2, 0) →
      bTame 2 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.KcblrqcT0.nliKcblrqcR0_2_2

/-- 切片② r=0 行 (2,3)：bTame 2 3 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_2_3 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 3, 0) →
      bTame 2 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_2_3_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (3,1)：bTame 3 1 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_3_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 1, 0) →
      bTame 3 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring2.nliKcblrqcR0_3_1_of_q4 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q4NoLp.kcQ4PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (3,2)：bTame 3 2 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_3_2 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 2, 0) →
      bTame 3 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_3_2_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (3,3)：bTame 3 3 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_3_3 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 3, 0) →
      bTame 3 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_3_3_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (4,0)：bTame 4 0 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_4_0 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 0, 0) →
      bTame 4 0 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.Kc.BatchAPBridge.kcR0_4_0

/-- 切片② r=0 行 (4,1)：bTame 4 1 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_4_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 1, 0) →
      bTame 4 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_4_1_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (4,2)：bTame 4 2 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_4_2 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 2, 0) →
      bTame 4 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_4_2_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (5,0)：bTame 5 0 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_5_0 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (5, 0, 0) →
      bTame 5 0 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.Kc.BatchAPBridge.kcR0_5_0

/-- 切片② r=0 行 (5,1)：bTame 5 1 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_5_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (5, 1, 0) →
      bTame 5 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_5_1_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (6,0)：bTame 6 0 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_6_0 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (6, 0, 0) →
      bTame 6 0 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.Kc.BatchAPBridge.kcR0_6_0

/-- 切片② r=0 行 (6,1)：bTame 6 1 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_6_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (6, 1, 0) →
      bTame 6 1 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring.nliKcblrqcR0_6_1_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片② r=0 行 (7,0)：bTame 7 0 ≤ Σ face-meeting tauVEF。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_7_0 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (7, 0, 0) →
      bTame 7 0 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.Kc.BatchAPBridge.kcR0_7_0

/-- 切片③ r>0 矛盾行 (6,0,1) ⇒ False。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcFalse_6_0_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (6, 0, 1) → False := Kepler.Nli.Kc.BatchAPBridge.kcFalse_6_0_1

/-- 切片③ r>0 矛盾行 (3,0,3) ⇒ False。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcFalse_3_0_3 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 0, 3) → False := Kepler.Nli.Kc.BatchAPBridge.kcFalse_3_0_3

/-- 切片③ r>0 矛盾行 (3,1,2) ⇒ False。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcFalse_3_1_2 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 1, 2) → False := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring2.nliKcblrqcFalse_3_1_2_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片③ r>0 矛盾行 (3,2,1) ⇒ False。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcFalse_3_2_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (3, 2, 1) → False := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring2.nliKcblrqcFalse_3_2_1_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片③ r>0 矛盾行 (4,0,2) ⇒ False。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcFalse_4_0_2 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 0, 2) → False := Kepler.Nli.Kc.BatchAPBridge.kcFalse_4_0_2

/-- 切片③ r>0 矛盾行 (4,1,1) ⇒ False。机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcFalse_4_1_1 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (4, 1, 1) → False := by
  intro hmain V hfan hc d hd htype
  exact Kepler.Nli.Kc.Q3Q4RowWiring2.nliKcblrqcFalse_4_1_1_of_q3 hmain V hfan hc d hd htype
    (Kepler.Nli.Kc.Q3Q4NoLp.kcQ3PerDart_uncond V hfan hmain hc hd)

/-- 切片④：(5,0,1) 三角和 0.6366 ≤ Σ 三角面 tauVEF（HOL lp_data 末行）。 -/
theorem nliKcblrqcTausum501 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
    typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (5, 0, 1) →
    (0.6366:ℝ) ≤ setSum {f | f ∈ setOfFaceMeetingNode
        (hypermapOfFanTl V (ESTD V) hfan) d ∧ f.ncard = 3}
      (fun f => tauVEF_p2 V (ESTD V) f) := Kepler.Nli.Kc.BatchAPBridge.kcTausum501

end Kepler.Assembly

