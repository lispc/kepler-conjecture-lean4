/-
  Kepler/Nli/Assembly/Nli — NLI 债区（P4 原样搬出，2026-11-28）。

  P4 车道 `nli-p4-assembly-w1`：本模块 = `Kepler/Assembly.lean` 第 188–1842 行
  的逐字节搬移；113 个声明（97 个 nli* + 14 个非 nli 的 private w2* helper +
  2 个 LP 查询服务引理 `lpIneqs_domain_covered` / `certifiedIneqHolds_eq_table_of_mem`），
  零声明/陈述/定义/sorry 改动。`namespace Kepler.Assembly` 不变，故 FQN 仍是
  `Kepler.Assembly.nli*`；`Kepler/Assembly.lean` 经
  `import Kepler.Nli.Assembly.Nli` 解析同一批声明（import 锥 DAG 无环）。
-/

import Kepler.Statement
import Kepler.Nli.Banks.Tsk.NliBanks16
import Kepler.Nli.Banks.Cell3.NliBanks18  -- nliCell3QZECFICwt0corner 真证（math5-w4）
import Kepler.Nli.Banks.Cell3.NliBanks27  -- nliCell3QZECFICwt2A 62-cell 真证（cell3-wt2a-prod-w1）
import Kepler.Nli.Banks.Cell3.Wt2A  -- nliCell3QZECFICwt2A 验收下沉（90 件闭包，2026-11-20）
import Kepler.Text.Fan
import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto18
import Kepler.Text.PackingAuto21
import Kepler.Text.PackingAuto22
import Kepler.Nli.Banks.Rest.PackIneqA  -- nliPackIneqDefA 接线（packIneqAWAZLDCD）
import Kepler.Nli.Banks.Cell3.NliSqrt8  -- nliCell3QZECFICwt0sqrt8 真证（cell3-sqrt8-build-w1）
import Kepler.Nli.Banks.Rest.NliQitnpea  -- nliRestQITNPEA4003532128a 纯代数真证（qitnpea-w1）
import Kepler.Nli.Banks.Cell3.W1DCAssemblyFinal  -- nliCell3QZECFICwt1 真证（wt1 D1=221 DC 证书组装，2026-11-26）
import Kepler.Nli.Assembly.NliKcblrqcSplit
import Kepler.Text.TaylorSecond.NLI6.C3296257235.StmtBridge  -- lp-batchA-close-w2（2026-12-09）：3296257235 (LP#88) StmtBridge 真证
import Kepler.Text.TaylorSecond.NLI6.C8519146937.StmtBridge  -- lp-batchA-close-w2（2026-12-09）：8519146937 (LP#87) StmtBridge 真证
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.StmtBridge  -- lp-batchA-close-w2（2026-12-09）：4652969746 1 (LP#125) StmtBridge 真证
import Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.StmtBridge  -- lp-batchA-close-w2（2026-12-09）：4652969746 2 (LP#124) StmtBridge 真证
import Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Top
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Bridge782S3  -- t11-782-close-bern-w1: 7-leaf Bernstein closure of 7823243247 (标准三)
import Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Bridge111    -- t11-has1-wave0-mono-and-111-w1 + t11-782-close-bern-w1: 1_1_1 closure via 782 supply (标准三)
import Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.G3Bridge  -- nliRestIXPOTPA 真证（ixpotpa-e1-close-w1，E1 6D→3D Möbius 164 叶，标准三）
-- wt0 银行落地（wt0-land-432-w1，2026-11-30）：8 cell 全量证书树（cell0 + 7 sib，
-- w-form t>1 DEF-FIX 后 cell2/4/5/6/7 无假设）+ R1 公式桥 + 八盒覆盖，
-- 无假设 `Wt0Sib7.nliCell3QZECFICwt0_uncond : bank_QZECFICwt0`（标准三、零 sorryAx）。
import Kepler.Text.TaylorSecond.Wt0W.BankWt0W
import Kepler.Text.PackingAuto25
import Kepler.Text.TaylorCert.QitnpeaTermMergeTree  -- QITNPEA rad2+g4 merge 真证（qitnpea-rad2-terminal-close-w1）
import Kepler.Nli.Banks.Rest.NliBanks
import Kepler.Nli.Banks.Rest.NliBanks2
import Kepler.Nli.Banks.Rest.NliBanks3
import Kepler.Nli.Banks.Rest.NliBanks4
import Kepler.Nli.Banks.Rest.NliBanks5
import Kepler.Nli.Banks.Rest.NliBanks8
import Kepler.Nli.Rqwuddu.Close  -- nliRestRQWUDDU 真证（4.32 port：T2 dih kit + 5-cell cover，标准三）
import Kepler.Text.Tame.Corr.TameCorrMain
import Kepler.Nli.Kernels.Gamma4.Gamma4Feed
import Kepler.Text.Hypermap
import Kepler.Text.ContraFan
import Kepler.Text.LocalAuto16
-- J5-9 会师（2026-11-11）：`jcajydu` 接口占位填证——Reduction5 侧
-- `jcajyduReduction5`（U 段 + K 链 + D1 全链真证，标准三零未证公理）。
import Kepler.Text.Tame.Reduction.Reduction5J5JcajyduFinal
-- la1concl-reroute（2026-10，lane la1concl-reroute-w1；施工图
-- la1reroute-w1）：LocalConcl 装配层进 e2e 锥——(c1) 上移装配点。本文件两个
-- 消费点（linearProgrammingResults / textCapstone）改引
-- `nonlinear_imp_lp_main_estimate_p16_discharged`，LA1 注册表 21 件
-- `*_concl` 箭头经 LocalConcl `_discharged` 出口在锥内消费（债务面不变，
-- 债随证明项流动）。无环：全树零 LocalConcl importer + 模块闭包
-- 计算（la1reroute-w1 §1.2）。
import Kepler.Text.LocalConcl
import Kepler.Text.Packing.PackConcl
import Kepler.Nli.Banks.Tsk.PackIneqBiefjhuClose
-- TSKAJXY-XLLIPLS 全盒装配落地（tskasm-land-w1，2026-11-18）：`packIneqTskXLLIPLS`
--（6,612 叶证书树 + PosTree 覆盖树，全标准三）闭合下方 `nliTskXLLIPLS`。
import Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLSClose
import Kepler.Text.TameLp
import Kepler.Text.TaylorCert.Hl23Root
import Kepler.Text.TameLpPerimeter
import Kepler.Assembly.GoodListDefs
import Kepler.Assembly.GoodListAll
-- T1 自上而下第一波（2026-10-08）：六 ID 清单数据（P6-E 生成件，零依赖）+
-- `CertifiedIneqHolds` 查表的试点链（G4 证书 C3397113841 + 粘合 + 语义命题）。
import Kepler.Assembly.IdLists
import Kepler.Assembly.IneqPilot
-- lp-registry 车道（2026-11-06）：HOL `lp_ineqs` 127 条注册表（生成件），
-- `CertifiedIneqHolds` / `idsLpIneqs` 在此接线。
import Kepler.Assembly.LpIneqProps
-- nli A1 车道（2026-10-22）：rest 20 `FWGKMBZ` 的在库 G4 证书（605 分片 + Base，
-- 205,418 叶；导出 `CFWGKMBZ_pos`）。证书模块自包含，不依赖 Assembly。
import Kepler.Interval.Cases.CFWGKMBZ
import Kepler.Interval.Cases.TaumD1Slot  -- sharp-exact-pilot-w1: nliT11_OMKYNLT_3336871894 真证接线（TM-hull 导数符号证书）
-- nli A2-W2 车道（2026-10-30）：rest 9 `QITNPEA 3725403817` 的 G4 证书粘合
--（964,984 叶 / 2,775 分片 + Base；`A2QITNPEAGlue`：ite 树 = atn2 逐臂桥 +
-- `39/25 − dihY` 恒等式；导出 `nliRestQITNPEA3725403817_slot` 前提槽）。
import Kepler.Nli.Banks.Rest.A2QITNPEAGlue
-- 证书顶模块（olean 回灌自 A2 车道克隆，源 md5 一致）；`_pos` 在下方代入点填充，
-- 照 A1 `CFWGKMBZ` 先例直接 import 顶模块。
import Kepler.Interval.Cases.CQITNPEAx3725403817
-- nli N2 车道（2026-10-23）：rest 1 `6096597438 b` 的 G4 证书（78 叶；
-- `BBTreeGD`/CertGD 路径，避开头条 CertG 的 SF-42 pilot 重编失败）。
-- 表达式与原 case 数学恒等（sin 节点按
-- `sin t = ite (t<3/4) (sin t) (cos |π/2−t|)` 编码，绕开 Trans.lean
-- `sinGen` 在 (1,2.25) 的覆盖空洞）；closed atan(1) 走 `atan1K` pi4D。
import Kepler.Interval.Cases.C6096597438b
import Kepler.Interval.Cases.C4717061266  -- T11 GLUE 证书顶模块（terminalv11-close-w1，2026-11-30 补粘）
import Kepler.Interval.Cases.C8405387449  -- T11 GLUE 证书顶模块（terminalv11-close-w1，2026-11-30 补粘）
import Kepler.Interval.Cases.C1117202051  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C1348932091delta  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C2073661826  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C2125338128M  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C2171548893  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C2485876245a  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C2485876245b  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C3078028960  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C4559601669  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C4559601669b  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C4680581274deltacayleytr0  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C4680581274deltatopissue  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C5550839403delta  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C5557288534delta  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C6184614449  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C8346775862  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C8495326405  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C8631418063  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
import Kepler.Interval.Cases.C9368433105  -- T11 ENGINE-LEAF 证书顶模块（t11-engine-leaf-w1，2026-11-30 接线）
-- C549 G5 装配（c549-g5-assembly-w1，2026-12-01）：C549 四件套（cover 树
-- 16 shard × G4 舰队 1,983 叶 + A4-align 泛型 `AlignGen`）装配接线；
-- `Close.hleaf549` 全盒叶正性（标准三）闭合下方 `nliLp_5490182221`。
import Kepler.Text.TaylorSecond.NLI6.C549G5.Close
-- Kc wave A（kc-wave-a-w1，2026-12-01）：三件接线 ——
-- `nliLp_6184614449`（现成真证 `nliT11_6184614449` 的支-形桥）；
-- `nliLp_JNTEFVP_1`（在库 43-shard G4 证书 `CJNTEFVP_1/` + `CJNTEFVP1Close` 装配桥）；
-- `nliLp_2570626711`（646-叶 NLI6 舰队 `C2570626711` + `Root257.hleaf257`
--   + `StmtBridge257.bank_bridge_123`）。
import Kepler.Text.TaylorSecond.NLI6.C2570626711.Root257
import Kepler.Nli.WaveA.CJNTEFVP1Close
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.Root  -- T11 B-farm pilot 7881254908 110-leaf NLI6 证书（t11-bfarm-pilot-w1，2026-11-30；998df1ec 去重后本可接线）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4821120729  -- T11 fast-win fleet（t11-fastwin-fleet-w1，2026-12-01）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT5557288534  -- T11 fast-win fleet
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4887115291  -- T11 fast-win fleet（wide tag-11）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT1348932091  -- T11 fast-win fleet
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT6789182745  -- T11 fast-win fleet（slice B，t11-fastwin-sliceB-w1，2026-12-01）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT5550839403  -- T11 main-only batch（t11-mainonly-emitter-w1，2026-12-03）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4680581274_delta_issue_cayleytr  -- cayleytr（t11-cayley-geom-land-w1，2026-12-07）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT6762190381  -- 6762（t11-cayley-geom-land-w1，2026-12-07）
import Kepler.Nli.Slim.T11_4680581274_1x  -- 2-leaf BernPoly（slim-t11pilot-2b-w1，2026-12-10）
import Kepler.Nli.Slim.T11_5546_1948      -- unified 46-leaf K2T + 9-leaf BernPoly for 5546 & 1948（slim-t11pilot-2b-w1，2026-12-10）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT1008824382  -- Box B Batch A（t11-boxb-batchA-fleet-w1，2026-12-08）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2565248885  -- Box B Batch A（t11-boxb-batchA-fleet-w1，2026-12-08）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT7903347843  -- Box B Batch A（t11-boxb-batchA-fleet-w1，2026-12-08）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT7997589055  -- Box B Batch A（t11-boxb-batchA-fleet-w1，2026-12-08）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2468307358  -- Box B Batch A（t11-boxb-batchA-fleet-w1，2026-12-08）
import Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2320951108  -- Box B Batch A（t11-boxb-batchA-fleet-w1，2026-12-08）
import Kepler.Nli.Slim.T11_3665919985     -- 84-leaf K2T + BoxBMono（slim-t11pilot-2b-w1，2026-12-10）
import Kepler.Nli.Slim.T11_8875146520     -- 38-leaf K2T + 10-leaf BernPoly（slim-t11pilot-2b-w1，2026-12-10）
import Kepler.Nli.Banks.Rest.FhbHybridBridge  -- nliRestFHBVYXZa 纯代数 sym23 归约桥（fhb-sym-split-w1，2026-12-01）
import Kepler.Nli.Banks.Rest.Nli5691615370  -- 5691615370 双债纯代数 LemmaA + 双行 glue（nli-5691615370-plemma-w1，2026-12-08）
import Kepler.Nli.Banks.Rest.Nli8673686234  -- 8673686234 b/c 纯代数 5 项恒等式 + 常数链（g23sweep-close-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.C5735387903.Root573  -- 5735387903 packed K2T 12-shard 证书（lp-5735-packed-close-w1，2026-12-08）
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root829  -- 8293089898 packed K2 5D 证书（lp-829-wave1-close-w2，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root640  -- 6404645741 packed K2 5D 证书（lp-829-wave23-close-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root196  -- 1968758929 packed K2 5D 证书（lp-829-wave23-close-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root672  -- 6723997360 packed K2 5D 证书（lp-829-wave23-close-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root251  -- 2513405547 packed K2 5D 证书（lp-829-wave23-close-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root607res  -- 6078657299 纯多项式 5D 证书（lp-v10-residual-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root325res  -- 3253650737 纯多项式 5D 证书（lp-v10-residual-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Res.RootGateres  -- 3287695934 gate 纯多项式 5D 证书（lp-v10-residual-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.Taum161.StmtBridge  -- 1611600345x halfatn 4D 证书（taum-kit-b-goref-w1，2026-12-10）
import Kepler.Text.TaylorSecond.NLI6.Taum260.StmtBridge  -- 2608321088x halfatn 5D 证书（taum-kit-b-goref-w1，2026-12-10）
import Kepler.Text.TaylorSecond.NLI6.Taum350B.StmtBridge  -- 3508342905 Route B 976 叶证书（lp350-routeB-w1，2026-12-10）
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root838res  -- 8384429938 双条件 6D 空性树（lp-v10-residual-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root232res  -- 2327525027 双条件 6D 树（lp-v10-residual-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root842res  -- 8425800388 单目标 6D 树（lp-v10-residual-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root989res  -- 9893763499 607 式 5D 证书（lp-v10-989-refine-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.LP542Res.StmtBridge  -- 5429228381 C1 降维波（lp-v10-residual-w1，2026-12-09）
import Kepler.Text.TaylorSecond.NLI6.Wkg2D.WkgBridge  -- TSKAJXY-WKGUESB sym 6D→2D 降维 + 330 叶 packed K2 证书闭合（tsk-wkguesb-2d-close-w3，2026-12-09）
import Kepler.Nli.T11Direct.CloseAll  -- T11-direct 全 20 件清零（t11-direct-20-close-w1，2026-12-10）
import Kepler.TextCapstone
import Kepler.Text.OxN1I30Full.Main
import Kepler.Text.Oxn3i30.Main
import Kepler.Nli.OxCompact.Oxn2_i44.Main
import Kepler.Nli.OxCompact.Oxn1_i0.Main
import Kepler.Nli.OxCompact.Oxn1_i1.Main
import Kepler.Nli.OxCompact.Oxn1_i9.Main
import Kepler.Nli.OxCompact.Oxn1_i10.Main
import Kepler.Nli.OxCompact.Oxn1_i11.Main
import Kepler.Nli.OxCompact.Oxn1_i12.Main
import Kepler.Nli.OxCompact.Oxn1_i13.Main
import Kepler.Nli.OxCompact.Oxn1_i14.Main
import Kepler.Nli.OxCompact.Oxn1_i15.Main
import Kepler.Nli.OxCompact.Oxn1_i19.Main
import Kepler.Nli.OxCompact.Oxn1_i20.Main
import Kepler.Nli.OxCompact.WaveA.CloseWaveA
import Kepler.Nli.OxCompact.WaveB.CloseWaveB
import Kepler.Text.Oxn1_i7.Main
import Kepler.Nli.Has140.Close444  -- T11-nonhas1 7550003505_4_4_4 Has140MonoKit + 64叶零Mathlib 3D证书（t11-has140-w0-w1，2026-12-10）
import Kepler.Nli.Has140.CloseW1   -- T11-nonhas1 W1 8 debts (t11-has140-w123-w1, 2026-12-10)
import Kepler.Nli.Has140.CloseW2   -- T11-nonhas1 W2 7 debts (t11-has140-w123-w1, 2026-12-10)
import Kepler.Nli.Has140.CloseW3   -- T11-nonhas1 W3 3 debts (t11-has140-w123-w1, 2026-12-10)
import Kepler.Nli.Has140.CloseHas1 -- T11-has1 all 14 debts (t11-has1-has140-close-w1, 2026-12-10)
import Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP    -- Wave P1 LP POLY-ONLY 4/4 (094/106/118/121, bernpoly-p1-poly-w1, 2026-12-10)
import Kepler.Text.TaylorSecond.NLI6.BernP1.GroupAT11   -- Wave P1 T11 fast 2/2 (7439/7175, bernpoly-p1-poly-w1, 2026-12-10)
import Kepler.Text.TaylorSecond.NLI6.BernP1.CayleyR468  -- Wave P1 10-var Cayley-Menger 1-leaf (bernpoly-p1-poly-w1, 2026-12-10)
import Kepler.Text.TaylorSecond.NLI6.BernP1.Taud660     -- Wave P1 taudD2numX 6601228004 1-leaf (bernpoly-p1-poly-w1, 2026-12-10)
import Kepler.Text.TaylorSecond.NLI6.BernP1.Taud969     -- Wave P1 taudD2numX 9692636487 8-leaf (bernpoly-p1-poly-w1, 2026-12-10)
import Kepler.Nli.Engines.LpCompact.CloseW0            -- Wave W0 LpCompact 5/5 (3862621143_side, 4667071578, 181212899_1/3/5; lp-w0-compact-kit-w1, 2026-12-10)
import Kepler.Nli.LpCompact.CloseW1                    -- Wave W1 LpCompact 40+1 (lp-flat56-all85-close-w1)
import Kepler.Nli.LpCompact.W2.CloseW2                 -- Wave W2 LpCompact 18/18 (lp-flat56-all85-close-w1)
import Kepler.Nli.LpCompact.W3.CloseW3                 -- Wave W3 LpCompact 24/24 (lp-flat56-all85-close-w1)
import Kepler.Nli.RestCompact.CloseAll36               -- All 36/36 Rest (34) + Tsk (2) flat56 closure (rest-flat56-all36-close-w1, Standard Three)

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

-- hotfix 2026-11-01: LocalAuto3 全局实例 dartDecEq3 经 LocalAuto16→LA27→LA35→LA3
-- 泄入本文件，与定义层烘焙的 instDecidableEqProd 不合一（全文直译 24 处报错）。
-- 仅本文件本地屏蔽；需 dartDecEq3 型条款时显式携带。
attribute [-instance] Kepler.Text.dartDecEq3

-- 实例盾（2026-10-12 A7，随 `import Kepler.Text.TameLp` 引入）：TameLp 的闭包
-- 带入全局实例 `LocalAuto2.dartDecEq2 : DecidableEq (V3 × V3)`，与本文件既有的
-- `instDecidableEqProd` 解析竞争（§2c.8 A5 代码按后者钉死）。此处把 dartDecEq2
-- 在本文件内降为 0 优先级 local instance，恢复 import 前的解析行为。
attribute [local instance 0] dartDecEq2

namespace Kepler.Assembly

/-! ### 2a'. T1 中层骨架 —— 单根接口 sorry 的六分量展开（2026-10-08，
自上而下第一波）

`nonlinearInequalities`（§3）的证明体从单根 `sorry` 换成对下方具名骨架件的
显式装配；sorryAx 债务从「一个黑箱接口」分解为**按分量、按清单结构记账**的
骨架节点（主定理可达债务图 T 线第一层：15 枚具名骨架件 = 14 枚开放骨架 +
1 枚真装配，另有 §2a 查表上的会师点真叶 1 枚）。骨架形一律
`theorem nliX : <分量> := sorry`（内联形），每件带 HOL/ineq.hl 出处 +
底层资产状态（已闭合可证 / deferred-compute / 真缺口）+ `-- NEEDS:` 记账。

底层资产口径（STATUS.md Phase 4，诚实标记用）：非线性求解层 **68/176 y 空间
闭合**（bb_arb 证书多数不在库——旧机丢失）、**G4 内核端到端 8 案**、92 prep
家族证据链降级**待重做**、**16 条真残余**；155 定义闭包 **B=112/124 就位**
（余批赖 LA38 未移植 lane）。自下而上会师点 = `CertifiedIneqHolds` 查表
（§2a，现含试点键）+ `Kepler.Interval.Cases.*` 在库证书
（C3397113841 / C1965189142x34 / C3253650737 / C4717061266 /
C2570626711p200 / C549*）。 -/

/-! #### 分量 1/6 `pack_nonlinear_non_ox3q1h`（81 条；PA21 MERGE-INEQ wave 0
route A' 结构化：19 条消费切片 = cell3 7 + TSKAJXY 10 + GRKIBMP 2，加 62 条
rest 叶） -/

/-! **中层骨架 1a/1b 拆条波（2026-10-13 nli 接线波前置展开，rest 波样式套用）**：
`cell3_bank` 七条与 `tsk_bank` 十条逐条具名拆单——`nliCell3<NAME>` /
`nliTsk<NAME>` 共 17 枚，与 PA21 对应 `bank_*` def 一一对应（盒形/结论直录
PackingAuto21.lean:205-355），位次 1a k/7、1b k/10 = bank 合取序
（PackingAuto21.lean:388/382；cell3_hyp = merge_ineq.hl:3490-3495、
tsk_hyp = merge_ineq.hl:1370-1377 string 序）。本波真闭合 2/17
（`#print axioms` = 标准三公理，路线照 rest 2 常数算术先例）：1b-9
`TSKAJXY-delta_x4`（`deltaX4` 二次型盒区间算术，十枚单项 `mul_le_mul`
界 + linarith，最坏角组合 ≈58.58 > 0）与 1b-10 `TSKAJXY-eulerA`
（`Real.le_sqrt` 单调性 + 常数区间算术，`eulerAX` 四项逐项下界
11.2+0+7.7999+7.7999，真余量 ≈26.8）。其余 15 条为几何/实分析内容件
（`gamma3fXDivSqrtdelta`/`gamma4fgcy`/`eta_y`/`solEuler*`/`rad2X`/
`lmfun` 族，需逐条 G4 证书），维持 NEEDS 记账骨架。 -/

/-- 1a 1/7：HOL ineq entry `QZECFIC wt0`（ineq.hl:1372；PA21
`bank_QZECFICwt0`，盒 [1,1]³×[2.01,2hmin]×[2,2hmin]²）。资产状态：**真证**
（wt0-land-432-w1，2026-11-30）：8 cell 全量证书树（cell0 + 7 sib，w-form
t>1 DEF-FIX 后 cell2/4/5/6/7 无假设）+ R1 公式桥 + 八盒覆盖 ⇒ 无假设
`Kepler.Text.TaylorSecond.Wt0Sib7.nliCell3QZECFICwt0_uncond`
（`Kepler.Text.TaylorSecond.Wt0W.BankWt0W`，标准三、零 sorryAx）。 -/
theorem nliCell3QZECFICwt0 : bank_QZECFICwt0 :=
  Kepler.Text.TaylorSecond.Wt0Sib7.nliCell3QZECFICwt0_uncond

/-- 1a 2/7：HOL ineq entry `QZECFIC wt0 corner`（ineq.hl:1389；PA21
`bank_QZECFICwt0corner`，盒 [1,1]³×[2,2.01]³）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliCell3QZECFICwt0corner : bank_QZECFICwt0corner :=
  Kepler.NliBanks18.nb18_bank

/-- 1a 3/7：HOL ineq entry `QZECFIC wt0 sqrt8`（ineq.hl:1406；PA21
`bank_QZECFICwt0sqrt8`，盒 [1,1]³×[2hplus,√8]×[2,2hmin]²，析取第二支
`eta_y y4 y5 y6 ^ 2 > 2`）。资产状态：真证（cell3-sqrt8-build-w1，2026-11-19）：
右支 = δ<0 ⇒ eta²>2（NliBanks18 §12 复证）；左支 = `NliSqrt8.s8_bank` 的
26-cell antitone-角点证书电池（perSlot+prodMin，`w2a_cell` 孪生；全盒精确
有理 margin 最小 +2.6398e-4）。 -/
theorem nliCell3QZECFICwt0sqrt8 : bank_QZECFICwt0sqrt8 :=
  Kepler.Text.NliSqrt8.s8_bank

/-- 1a 4/7：HOL ineq entry `QZECFIC wt1`（ineq.hl:1425；PA21
`bank_QZECFICwt1`，盒 [√2,√2]³×[2hmin,2hplus]×[2,2hmin]²，`h0cut y4`
参数化双支）。资产状态：**已证**（2026-11-26）：D1=221 箱全量 DC 证书
（`W1DC_*` 221 模块，每箱 8 条 axioms 标准三）+ 端点单调组装
`W1DCAssemblyFinal.wt1_bank = bank_QZECFICwt1_of_core wt1_hcore`
（9 个 `W1DCAssembly<case>.case_pos` 经 `Wt1Glue.cover_all_flat` 覆盖）。 -/
theorem nliCell3QZECFICwt1 : bank_QZECFICwt1 :=
  Kepler.Text.TaylorSecond.W1DCAssemblyFinal.wt1_bank

-- 1a 5/7：HOL ineq entry `QZECFIC wt2 A`（ineq.hl:1443；PA21
-- `bank_QZECFICwt2A`，盒 [√2,√2]³×[2hmin,√8]²×[2,2hmin]，`h0cut y4/y5`
-- 参数化双支）。证明已下沉至 `Kepler.Targets.Wt2A`（同一 `Kepler.Assembly`
-- 名字空间、同一陈述/证明项），使目标验收闭包从完整 Assembly 容器降到 90 件；
-- 此处不再重复声明。（ERRATA 2026-11-23：`1ec06b28` 下沉时遗留孤儿 docstring
-- 使 Assembly 自 11-20 起语法不可编译，被池内旧 olean 掩盖三日；改普通注释修复，
-- 零陈述/证明变更。）


/-! ## W2b 服务块（nli-w2b-hminus 车道 2026-10-28）：`hminus` 下界与
`[2hminus,√8]` 盒上的 eta_y² 逐槽保序机件。 -/

/-- w2b 服务件：√2 双侧有理界（自足版；`Kepler.Interval.sqrt2_bounds` 在
探针 import 闭包外，此处按同法自证）。 -/
private theorem w2bsqrt2 :
    (1.4142:ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4143:ℝ) := by
  refine ⟨?_, ?_⟩
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · have h1 : Real.sqrt 2 ≤ Real.sqrt ((1.4143:ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt ((1.4143:ℝ)^2) = (1.4143:ℝ) := Real.sqrt_sq (by norm_num)
    linarith

set_option maxHeartbeats 1000000 in
/-- w2b 服务件：区间定号核心。在 [1.2, 1.225] 上 `marchalQuartic x < lfun x`
（√2 线性化：对 u=√2 斜率 K(x) ≤ 0，取上界 1.4143 处 Q 值；Q 在 x = 1.225 − d
的 d-展开证书逐系数定号）。 -/
private theorem w2bMqLtLfun (x : ℝ) (hlo : (1.2:ℝ) ≤ x) (hhi : x ≤ (1.225:ℝ)) :
    marchalQuartic x < (1.26 - x) / (0.26:ℝ) := by
  obtain ⟨hsq2lb, hsq2ub⟩ := w2bsqrt2
  -- P(x) = (1.3254−x)(17x−9x²−3) 的盒下界族
  have hp1 : (0.1004:ℝ) ≤ 1.3254 - x := by linarith
  have hp1n : (0:ℝ) ≤ 1.3254 - x := by linarith
  have hx2 : x ^ 2 ≤ 1.225 * x := by nlinarith [hlo, hhi]
  have hp2 : (4.17:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith [hx2, hlo]
  have hp2n : (0:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith [hp2]
  -- K(x) = 1.627(1.26−x) − 0.26·P(x) ≤ 0
  have hPlo : (0.1004 * 4.17:ℝ) ≤ (1.3254 - x) * (17 * x - 9 * x ^ 2 - 3) :=
    mul_le_mul hp1 hp2 (by norm_num) hp1n
  have h126x : (1.627:ℝ) * (1.26 - x) ≤ 1.627 * 0.06 :=
    mul_le_mul_of_nonneg_left (by linarith : (1.26:ℝ) - x ≤ 0.06) (by norm_num)
  have hP26 : (0.26:ℝ) * (0.1004 * 4.17) ≤ 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) :=
    mul_le_mul_of_nonneg_left hPlo (by norm_num)
  have hKle : (0:ℝ) ≥ 1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) := by linarith
  -- 目标展开 + 分母常数合并
  unfold marchalQuartic hplus
  rw [show ((Real.sqrt 2 - x) * (x - 1.3254)) * (9 * x ^ 2 - 17 * x + 3)
        = (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) by ring,
      show ((Real.sqrt 2 - 1) * 5 * ((1.3254:ℝ) - 1)) = (Real.sqrt 2 - 1) * 1.627
        by rw [mul_assoc]; norm_num]
  -- Q 在角点 x = 1.225 − d 的 d-展开证书（系数精确，Python Fraction 复核）
  have hQexp : (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = 0.0022481772255 + 0.32376762589 * (1.225 - x)
        - 1.4589402152 * (1.225 - x)^2 - 0.635102 * (1.225 - x)^3
        + 2.34 * (1.225 - x)^4 := by ring
  have hd0 : (0:ℝ) ≤ 1.225 - x := by linarith
  have hd1 : 1.225 - x ≤ 0.025 := by linarith
  have hdsq : (1.225 - x)^2 ≤ 0.000625 := by nlinarith [hd0, hd1]
  have hdcu : (1.225 - x)^3 ≤ 0.000015625 := by
    have hstep : (1.225 - x)^2 * (1.225 - x) ≤ 0.000625 * (1.225 - x) := by
      nlinarith [hdsq, hd0]
    rw [pow_succ]
    linarith [hstep, hd1]
  have t1 : (0:ℝ) ≤ 0.32376762589 * (1.225 - x) := mul_nonneg (by norm_num) hd0
  have t2 : (0:ℝ) ≤ 2.34 * (1.225 - x)^4 := by
    have dd : (0:ℝ) ≤ (1.225 - x)^2 := by nlinarith [hd0]
    exact mul_nonneg (by norm_num) (by nlinarith [dd])
  have t3 : (0:ℝ) ≤ -1.4589402152 * (1.225 - x)^2 + 0.0009118376345 := by
    linarith [hdsq]
  have t4 : (0:ℝ) ≤ -0.635102 * (1.225 - x)^3 + 0.00000992346875 := by
    linarith [hdcu]
  have hQ0 : (0:ℝ) < (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith
  -- u-线性化合拢：H(√2) ≥ H(1.4143) = Q > 0
  have hsplit : (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
        - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
        + (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
            - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  have hprod : (0:ℝ) ≤ (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    have ha : (0:ℝ) ≥ Real.sqrt 2 - 1.4143 := by linarith
    nlinarith [ha, hKle]
  have hmain : (0:ℝ) < (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
      - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith
  -- 去分母换形收尾
  have hDpos : (0:ℝ) < (Real.sqrt 2 - 1) * 1.627 :=
    mul_pos (by linarith) (by norm_num)
  rw [div_lt_iff₀ hDpos, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0:ℝ) < 0.26)]
  have hcomm : (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) * 0.26
      = 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  linarith [hcomm, hmain]

/-- w2b 服务件：`hminus > 49/40`（spec 方程 + 区间定号反证）。 -/
private theorem w2bHminusGt : (49:ℝ)/40 < hminus := by
  obtain ⟨h12, h13, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push_neg at hcon
  have h40 : ((49:ℝ)/40 : ℝ) = 1.225 := by norm_num
  have hbran : lmfun hminus = (1.26 - hminus) / (0.26:ℝ) := by
    have h0e : h0 = (1.26:ℝ) := rfl
    unfold lmfun
    rw [h0e, if_pos (show hminus ≤ 1.26 by linarith),
        show ((1.26:ℝ) - 1) = (0.26:ℝ) by norm_num]
  rw [hbran] at hspec
  have hgap := w2bMqLtLfun hminus h12 (by linarith [hcon, h40])
  linarith

/-- w2b 服务件：`3/2 < hminus²`（(49/40)² = 2401/1600 = 3/2 + 1/1600）。
日后可提升为公共引理。 -/
private theorem w2bHminusSq : (3:ℝ)/2 < hminus ^ 2 := by
  have h1 : (49:ℝ)/40 * hminus < hminus * hminus :=
    mul_lt_mul_of_pos_right w2bHminusGt (by linarith [mi_hminus_prop.1])
  have h2 : ((49:ℝ)/40) * ((49:ℝ)/40) < (49:ℝ)/40 * hminus :=
    mul_lt_mul_of_pos_left w2bHminusGt (by norm_num)
  rw [pow_two]
  linarith [h1, h2]

/-- w2b 服务件：交叉相乘去分母（0 < 分母，差非负）。 -/
private theorem w2bdivCross {A B U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (h : 0 ≤ B * U - A * V) : A / U ≤ B / V := by
  refine (div_le_iff₀ hU).mpr ?_
  have h2 : B / V * U = B * U / V := div_mul_eq_mul_div B V U
  rw [h2]
  exact le_div_iff₀ hV |>.mpr (by linarith)

/-- w2b 服务件：upsX 槽位交换对称。 -/
private theorem w2bhsymP (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

/-- w2b 服务件：`fun x => x*b*c/ups(x,b,c)` 第一槽保序（差 = 因子·步长·(a1a2−(b−c)²)）。 -/
private theorem w2betaStep1 (b c a1 a2 : ℝ) (hbc : 0 ≤ b * c) (hu1 : 0 < upsX a1 b c)
    (hu2 : 0 < upsX a2 b c) (h1 : a1 ≤ a2) (h2 : (b - c) ^ 2 ≤ a1 * a2) :
    a1 * b * c / upsX a1 b c ≤ a2 * b * c / upsX a2 b c := by
  have hkey : a2 * upsX a1 b c - a1 * upsX a2 b c
      = (a2 - a1) * (a1 * a2 - (b - c) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (a2 - a1) * (a1 * a2 - (b - c) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ b * c * ((a2 - a1) * (a1 * a2 - (b - c) ^ 2)) :=
    mul_nonneg hbc hnonneg
  have e1 : a2 * b * c * upsX a1 b c - a1 * b * c * upsX a2 b c
      = b * c * (a2 * upsX a1 b c - a1 * upsX a2 b c) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2b 服务件：`fun z => a*b*z/ups(a,b,z)` 第三槽保序（同型差分恒等式）。 -/
private theorem w2betaStep3 (a b c1 c2 : ℝ) (hab : 0 ≤ a * b) (hu1 : 0 < upsX a b c1)
    (hu2 : 0 < upsX a b c2) (h1 : c1 ≤ c2) (h2 : (a - b) ^ 2 ≤ c1 * c2) :
    a * b * c1 / upsX a b c1 ≤ a * b * c2 / upsX a b c2 := by
  have hkey : c2 * upsX a b c1 - c1 * upsX a b c2
      = (c2 - c1) * (c1 * c2 - (a - b) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (c2 - c1) * (c1 * c2 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ a * b * ((c2 - c1) * (c1 * c2 - (a - b) ^ 2)) :=
    mul_nonneg hab hnonneg
  have e1 : a * b * c2 * upsX a b c1 - a * b * c1 * upsX a b c2
      = a * b * (c2 * upsX a b c1 - c1 * upsX a b c2) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2b 服务件：upsX 在 [6,8]²×[4,8] 槽位域恒正（下界 72 − 16 = 56 > 0）。 -/
private theorem w2bupsPos : ∀ x y z : ℝ, (6:ℝ) ≤ x → x ≤ 8 →
    (6:ℝ) ≤ y → y ≤ 8 → (4:ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith
    have t2 : z - y ≤ 4 := by linarith
    nlinarith [t1, t1, t2, t2]
  have hmin : (12:ℝ) ≤ 2 * (y + z) - x := by linarith
  have hxn : (0:ℝ) ≤ x := by linarith
  have hm : (6:ℝ) * 12 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul hx hmin (by linarith) hxn
  have h72 : (72:ℝ) ≤ (6:ℝ) * 12 := by norm_num
  linarith [hform, hyz, hm, h72]

set_option maxHeartbeats 1000000 in
/-- 1a 6/7：HOL ineq entry `CIHTIUM`（ineq.hl:1462；PA21 `bank_CIHTIUM`，
盒 [1,1]³×[2hmin,√8]³，结论 `eta_y y4 y5 y6 ^ 2 > 2`）。资产状态：
**W2b 纯 Lean 闭合**（nli-w2b-hminus 2026-10-28）：`hminus` 是 ε-定义
（PA2 :473-475），spec 三合一由 PA21 `mi_hminus_prop`（:1892）暴露；本件先由
spec 方程 `marchalQuartic hminus = lmfun hminus` 反证定号 `49/40 < hminus`
（[1.2,1.225] 上 marchalQuartic−lfun 恒负：√2 ∈ [1.4142,1.4143] 线性化 +
角点 1.225 处 d-展开证书，全 ring/linarith/nlinarith 级），得 `3/2 < hminus²`
（2401/1600 = 3/2 + 1/1600），再平移 CJFZZDW 逐槽保序模式：eta_y² = a·b·c/ups
在 [4hminus²,√8]³ 三步保序至角点 (2hminus,2hminus,2hminus)，角点值
4hminus²/3 > 2 字面量算术。探针 `$S/nli-w2b-hminus/probe_cihtium.log`：RC=0，
`#print axioms Kepler.Assembly.nliCell3CIHTIUM` = 标准三
（propext/choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 9 枚 private w2b 前缀服务引理，见下方 w2b 块）。 -/
theorem nliCell3CIHTIUM : bank_CIHTIUM := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0:ℝ) ≤ hminus := by linarith
  have hH : (3:ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6:ℝ) < 4 * hminus ^ 2 := by linarith
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3:ℝ) ^ 2 := by nlinarith [h13, hmn]
    linarith
  -- x-空间盒事实：a=y4², b=y5², c=y6² ∈ [4hminus², 8]
  have b4 : 4 * hminus ^ 2 ≤ y4 * y4 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y4 * y4 :=
      mul_le_mul h4l h4l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : 4 * hminus ^ 2 ≤ y5 * y5 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y5 * y5 :=
      mul_le_mul h5l h5l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b5u : y5 * y5 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y5 * y5 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h5h h5h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b6 : 4 * hminus ^ 2 ≤ y6 * y6 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y6 * y6 :=
      mul_le_mul h6l h6l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  -- 6-下界（喂 w2bupsPos）
  have g4 : (6:ℝ) ≤ y4 * y4 := hA6.le.trans b4
  have g5 : (6:ℝ) ≤ y5 * y5 := hA6.le.trans b5
  have g6 : (6:ℝ) ≤ y6 * y6 := hA6.le.trans b6
  -- ups 正性（四处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (show (4:ℝ) ≤ y6*y6 by linarith) b6u
  have huabA : 0 < upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have huAbA : 0 < upsX (4*hminus^2) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 g5 b5u (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have huAAA : 0 < upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 hA6.le hA8 (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  -- 槽位差平方界
  have hab2 : ((y4*y4) - (y5*y5))^2 ≤ 4*hminus^2 * (y6*y6) := by
    have u1 : (y4*y4) - (y5*y5) ≤ 2 := by linarith
    have u2 : (y5*y5) - (y4*y4) ≤ 2 := by linarith
    have s4 : ((y4*y4) - (y5*y5))^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have hAA : (4:ℝ) ≤ 4*hminus^2 * (y6*y6) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y6*y6) :=
        mul_le_mul_of_nonneg_left b6 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hsb2 : ((y5*y5) - 4*hminus^2)^2 ≤ 4*hminus^2 * (y4*y4) := by
    have u1 : (y5*y5) - 4*hminus^2 ≤ 2 := by linarith
    have u2 : 4*hminus^2 - (y5*y5) ≤ 2 := by linarith
    have s4 : ((y5*y5) - 4*hminus^2)^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have hAA : (4:ℝ) ≤ 4*hminus^2 * (y4*y4) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y4*y4) :=
        mul_le_mul_of_nonneg_left b4 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hss0 : (4*hminus^2 - 4*hminus^2)^2 ≤ 4*hminus^2 * (y5*y5) := by
    have hz : (4*hminus^2 - 4*hminus^2)^2 = 0 := by ring
    have hp : (0:ℝ) ≤ 4*hminus^2 * (y5*y5) :=
      mul_nonneg (by linarith) h5n
    rw [hz]; linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,A) ≥ E(A,b,A) ≥ E(A,A,A) = 4hminus²/3 > 2
  have s3 : (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2betaStep3 _ _ _ _ hprod huabA huabc b6 hab2
  have s2 : (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg h5n (by linarith)) huAbA huabA b4 hsb2
  have huBAA : 0 < upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ g5 b5u hA6.le hA8 (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have s1pre : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (y5*y5) * (4*hminus^2) * (4*hminus^2) / upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg (by linarith) (by linarith)) huAAA huBAA b5 hss0
  have s1 : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
    have c1 : (y5*y5) * (4*hminus^2) * (4*hminus^2)
        / upsX (y5*y5) (4*hminus^2) (4*hminus^2)
        = (4*hminus^2) * (y5*y5) * (4*hminus^2)
          / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
      rw [w2bhsymP (y5*y5) (4*hminus^2) (4*hminus^2)]; ring
    linarith [s1pre, c1]
  have hcorner : (2:ℝ) < (4*hminus^2)*(4*hminus^2)*(4*hminus^2)
      / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := by
    have hups : upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
        = 3*((4*hminus^2)*(4*hminus^2)) := by unfold upsX; ring
    have hAne : (0:ℝ) < (4*hminus^2)*(4*hminus^2) := by nlinarith [hA6.le]
    have hDne : (0:ℝ) < 3*((4*hminus^2)*(4*hminus^2)) :=
      mul_pos (by norm_num) hAne
    have hkey : (6:ℝ)*((4*hminus^2)*(4*hminus^2))
        < (4*hminus^2)*(4*hminus^2)*(4*hminus^2) := by
      nlinarith [hA6, hAne.le]
    rw [hups, lt_div_iff₀ hDne]
    linarith [hkey]
  have heq : eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : eta_y y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) := s3
    _ ≥ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := s2
    _ ≥ (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
          / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := s1
    _ > 2 := hcorner


/-- w2 服务件：交叉相乘去分母（0 < 分母，差非负）。 -/
private theorem w2divCross {A B U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (h : 0 ≤ B * U - A * V) : A / U ≤ B / V := by
  refine (div_le_iff₀ hU).mpr ?_
  have h2 : B / V * U = B * U / V := div_mul_eq_mul_div B V U
  rw [h2]
  exact le_div_iff₀ hV |>.mpr (by linarith)

/-- w2 服务件：`fun x => x*b*c/ups(x,b,c)` 第一槽保序（差 = 因子·步长·(a1a2−(b−c)²)）。 -/
private theorem w2etaStep1 (b c a1 a2 : ℝ) (hbc : 0 ≤ b * c) (hu1 : 0 < upsX a1 b c)
    (hu2 : 0 < upsX a2 b c) (h1 : a1 ≤ a2) (h2 : (b - c) ^ 2 ≤ a1 * a2) :
    a1 * b * c / upsX a1 b c ≤ a2 * b * c / upsX a2 b c := by
  have hkey : a2 * upsX a1 b c - a1 * upsX a2 b c
      = (a2 - a1) * (a1 * a2 - (b - c) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (a2 - a1) * (a1 * a2 - (b - c) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ b * c * ((a2 - a1) * (a1 * a2 - (b - c) ^ 2)) :=
    mul_nonneg hbc hnonneg
  have e1 : a2 * b * c * upsX a1 b c - a1 * b * c * upsX a2 b c
      = b * c * (a2 * upsX a1 b c - a1 * upsX a2 b c) := by ring
  exact w2divCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2 服务件：`fun z => a*b*z/ups(a,b,z)` 第三槽保序（同型差分恒等式）。 -/
private theorem w2etaStep3 (a b c1 c2 : ℝ) (hab : 0 ≤ a * b) (hu1 : 0 < upsX a b c1)
    (hu2 : 0 < upsX a b c2) (h1 : c1 ≤ c2) (h2 : (a - b) ^ 2 ≤ c1 * c2) :
    a * b * c1 / upsX a b c1 ≤ a * b * c2 / upsX a b c2 := by
  have hkey : c2 * upsX a b c1 - c1 * upsX a b c2
      = (c2 - c1) * (c1 * c2 - (a - b) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (c2 - c1) * (c1 * c2 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ a * b * ((c2 - c1) * (c1 * c2 - (a - b) ^ 2)) :=
    mul_nonneg hab hnonneg
  have e1 : a * b * c2 * upsX a b c1 - a * b * c1 * upsX a b c2
      = a * b * (c2 * upsX a b c1 - c1 * upsX a b c2) := by ring
  exact w2divCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2 服务件：upsX 在本盒槽位域上恒正（下界 98 − 16 = 82 > 0，纯区间算术）。 -/
private theorem w2upsPos : ∀ x y z : ℝ, (7.02674064:ℝ) ≤ x → x ≤ 8 →
    (7.02674064:ℝ) ≤ y → y ≤ 8 → (4:ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith
    have t2 : z - y ≤ 4 := by linarith
    nlinarith [t1, t1, t2, t2]
  have hmin : (14.05:ℝ) ≤ 2 * (y + z) - x := by linarith
  have hxn : (0:ℝ) ≤ x := by linarith
  have hm : (7.02674064:ℝ) * 14.05 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul (show (7.02674064:ℝ) ≤ x by exact hx) hmin (by norm_num) hxn
  have h98 : (98:ℝ) ≤ (7.02674064:ℝ) * 14.05 := by norm_num
  linarith [hform, hyz, hm, h98]

/-- w2 服务件：upsX 槽位交换对称。 -/
private theorem w2hsymP (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

set_option maxHeartbeats 1000000 in
/-- 1a 7/7：HOL ineq entry `CJFZZDW`（ineq.hl:1479；PA21 `bank_CJFZZDW`，
盒 [1,1]³×[2hplus,√8]²×[2,√8]，结论同 CIHTIUM）。资产状态：
**W2 纯 Lean 闭合**（nli-w2-screen 2026-10-28）：eta_y² = a·b·c/ups(a,b,c)
在盒上是逐槽位保序有理函数（差分恒等式 = 因子·步长·(两数积−其余二数平方差)，
全 ring/linarith/nlinarith 级），角点值 eta_y(2hplus,2hplus,2)² = 2.0481… > 2
纯字面量算术。探针 `/tmp/nliw2/logs/probe_cjfzzdw.log`：RC=0，
`#print axioms Kepler.Assembly.nliCell3CJFZZDW` = 标准三
（propext/Classical.choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 5 枚 private w2 前缀服务引理）。 -/
theorem nliCell3CJFZZDW : bank_CJFZZDW := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  have hhp : hplus = 1.3254 := rfl
  -- x-空间盒事实：a=y4²∈[7.02674064,8]，b=y5²∈[7.02674064,8]，c=y6²∈[4,8]
  have b4 : (7.02674064:ℝ) ≤ y4 * y4 := by
    have t : (2 * hplus:ℝ) ≤ y4 := by linarith [h4l, hhp]
    have s : (2 * hplus) * (2 * hplus) = (7.02674064:ℝ) := by rw [hhp]; norm_num
    have m : (2 * hplus) * (2 * hplus) ≤ y4 * y4 :=
      mul_le_mul t t (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : (7.02674064:ℝ) ≤ y5 * y5 := by
    have t : (2 * hplus:ℝ) ≤ y5 := by linarith [h5l, hhp]
    have s : (2 * hplus) * (2 * hplus) = (7.02674064:ℝ) := by rw [hhp]; norm_num
    have m : (2 * hplus) * (2 * hplus) ≤ y5 * y5 :=
      mul_le_mul t t (by linarith) (by linarith)
    rw [s] at m; exact m
  have b5u : y5 * y5 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y5 * y5 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h5h h5h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b6 : (4:ℝ) ≤ y6 * y6 := by
    have s : (2:ℝ) * 2 = 4 := by norm_num
    have m : (2:ℝ) * 2 ≤ y6 * y6 := mul_le_mul h6l h6l (by norm_num) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  -- ups 正性（五处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) := w2upsPos _ _ _ b4 b4u b5 b5u b6 b6u
  have huab4 : 0 < upsX (y4*y4) (y5*y5) 4 :=
    w2upsPos _ _ _ b4 b4u b5 b5u (by norm_num) (by norm_num)
  have hull4 : 0 < upsX 7.02674064 (y5*y5) 4 :=
    w2upsPos _ _ _ (by norm_num) (by norm_num) b5 b5u (by norm_num) (by norm_num)
  have hulll4 : 0 < upsX 7.02674064 7.02674064 4 :=
    w2upsPos _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hubl4 : 0 < upsX (y5*y5) 7.02674064 4 := by
    rw [w2hsymP (y5*y5) 7.02674064 4]; exact hull4
  -- 符号事实
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  have hprodL : 0 ≤ (7.02674064:ℝ) * 4 := by norm_num
  -- 平方事实
  have hsqb4 : ((y5*y5) - 4)^2 ≤ (7.02674064:ℝ) * (y4*y4) := by
    have t1 : (y5*y5) - 4 ≤ 4 := by linarith
    have s16 : ((y5*y5) - 4)^2 ≤ 16 := by nlinarith [t1, t1]
    have hm : (7.02674064:ℝ) * (7.02674064:ℝ) ≤ (7.02674064:ℝ) * (y4*y4) :=
      mul_le_mul (le_refl _) b4 (by norm_num) (by norm_num)
    have h16 : (16:ℝ) ≤ (7.02674064:ℝ) * (7.02674064:ℝ) := by norm_num
    linarith
  have hsql4 : ((7.02674064:ℝ) - 4)^2 ≤ (7.02674064:ℝ) * (y5*y5) := by
    have h9 : ((7.02674064:ℝ) - 4)^2 ≤ 10 := by norm_num
    have hm : (7.02674064:ℝ) * (7.02674064:ℝ) ≤ (7.02674064:ℝ) * (y5*y5) :=
      mul_le_mul (le_refl _) b5 (by norm_num) (by norm_num)
    have h10 : (10:ℝ) ≤ (7.02674064:ℝ) * (7.02674064:ℝ) := by norm_num
    linarith
  have hsab : ((y4*y4) - (y5*y5))^2 ≤ 4 * (y6*y6) := by
    have t1 : (y4*y4) - (y5*y5) ≤ 1 := by linarith
    have t2 : (y5*y5) - (y4*y4) ≤ 1 := by linarith
    have s1' : ((y4*y4) - (y5*y5))^2 ≤ 1 := by nlinarith [t1, t1, t2, t2]
    have h16 : (16:ℝ) ≤ 4 * (y6*y6) := by nlinarith [b6]
    linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,4) ≥ E(A,b,4) ≥ E(A,A,4) = 2.048… > 2
  have s3 : (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2etaStep3 _ _ _ _ hprod huab4 huabc b6 hsab
  have s1 : (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 :=
    w2etaStep1 _ _ _ _ (mul_nonneg h5n (by norm_num)) hull4 huab4 b4 hsqb4
  have s2pre : (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4
      ≤ (y5*y5) * 7.02674064 * 4 / upsX (y5*y5) 7.02674064 4 :=
    w2etaStep1 _ _ _ _ hprodL hulll4 hubl4 b5 hsql4
  have hcorner : (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4 > 2 := by
    unfold upsX; norm_num
  have heq : eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : eta_y y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 := s3
    _ ≥ (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4 := s1
    _ ≥ (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4 := by
        have c1 : (y5*y5) * 7.02674064 * 4 / upsX (y5*y5) 7.02674064 4
            = (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4 := by
          rw [w2hsymP (y5*y5) 7.02674064 4]; ring
        linarith [s2pre, c1]
    _ > 2 := hcorner

/-- 中层骨架 1a 本体：cell3 七条的显式合取装配（照 PA21 `cell3_bank` def
逐位对齐；每枚组件 = 上方具名骨架件）。
-- NEEDS: 无独立债务——骨架债仅自上方 7 枚开放组件流入。 -/
theorem nliCell3Bank : cell3_bank :=
  ⟨nliCell3QZECFICwt0, nliCell3QZECFICwt0corner, nliCell3QZECFICwt0sqrt8,
    nliCell3QZECFICwt1, nliCell3QZECFICwt2A, nliCell3CIHTIUM, nliCell3CJFZZDW⟩

/-- 1b 1/10：HOL ineq entry `TSKAJXY-GXSABWC DIV`（ineq.hl:359；PA21
`bank_TSKAJXYGXSA`，x-空间盒 [2.8²,8]×[4,2.01²]²×[2.8²,8]×[4,2.01²]²，
solEuler/ldih 四项和折减 `1/12`，析取第二支 `deltaX < 0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskGXSA : bank_TSKAJXYGXSA := Kepler.NliBanks16.bank_TSKAJXYGXSA_proved

/-- 1b 2/10：HOL ineq entry `TSKAJXY-IYOUOBF sharp v2`（ineq.hl:242；PA21
`bank_TSKAJXYIYOUOBFsharpv2`，盒 [2hplus,√8]×[2,2.001]²×[2,2hmin]×
[2,2.001]²）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskIYOUOBFsharpv2 : bank_TSKAJXYIYOUOBFsharpv2 :=
  Kepler.Text.Hl23Root.hl23_bank

/-- 1b 3/10：HOL ineq entry `TSKAJXY-IYOUOBF sym`（ineq.hl:223；PA21
`bank_TSKAJXYIYOUOBFsym`，盒 [2hplus,√8]×[2.001,2hmin]×[2,2hmin]⁴，析取
三排序支 `y2 < y3/y5/y6`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskIYOUOBFsym : bank_TSKAJXYIYOUOBFsym := Kepler.Nli.RestCompact.CloseAll36.nliTskIYOUOBFsym

/-- 1b 4/10：HOL ineq entry `TSKAJXY-RIBCYXU sharp`（ineq.hl:165；PA21
`bank_TSKAJXYRIBCYXUsharp`，盒 [2,2.001]⁶）。

**2026-11-05 真证（`gamma4-w4` 车道）**：证书路线对本件不可能（角点恰为 0），走
坐标单调性：`Kepler.Text.Gamma4Feed.g4d_bank_RIBCYXUsharp` 在 `[2,2.001]⁶` 上
给出 `∂gamma4fgcy/∂yᵢ ≥ 0.0207 > 0`（六槽），经 PA21
`bank_TSKAJXYRIBCYXUsharp_of_mono` 装配；`#print axioms` = 标准三。
支撑层 8 模块 2,228 行（`Gamma4EnvAtoms/Env/EnvNum/Mono0/Mono/Mono2/VolY/Feed`）。 -/
theorem nliTskRIBCYXUsharp : bank_TSKAJXYRIBCYXUsharp :=
  Kepler.Text.g4d_bank_RIBCYXUsharp

/-- 1b 5/10：HOL ineq entry `TSKAJXY-RIBCYXU sym`（ineq.hl:183；PA21
`bank_TSKAJXYRIBCYXUsym`，盒 [2.001,2hmin]×[2,2hmin]⁵，析取八排序支）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym := Kepler.Nli.RestCompact.CloseAll36.nliTskRIBCYXUsym

/-- 1b 6/10：HOL ineq entry `TSKAJXY-TADIAMB`（ineq.hl:127；PA21
`bank_TSKAJXYTADIAMB`，盒 [2hplus,√8]²×[2,√8]⁴，结论
`2 < yOfX rad2X …`（外接半径平方））。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskTADIAMB : bank_TSKAJXYTADIAMB := Kepler.NliBanks2.nliTSKAJXYTADIAMB

/-- 1b 7/10：HOL ineq entry `TSKAJXY-WKGUESB sym`（ineq.hl:281；PA21
`bank_TSKAJXYWKGUESBsym`，盒 [2hplus,√8]×[2.01,2hmin]×[2,2hmin]×
[2hplus,√8]×[2,2hmin]²，析取四排序支）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskWKGUESBsym : bank_TSKAJXYWKGUESBsym :=
  Kepler.Text.TaylorSecond.NLI6.Wkg2D.bank_TSKAJXYWKGUESBsym_proved

/-- 1b 8/10：HOL ineq entry `TSKAJXY-XLLIPLS`（ineq.hl:304；PA21
`bank_TSKAJXYXLLIPLS`，盒 [2hplus,√8]×[2,2.01]²×[2hplus,2.8]×[2,2.01]²）。
资产状态：closed——6,612 叶证书树 + PosTree 覆盖树全标准三
（tskasm-land-w1，2026-11-18；`Kepler.Text.packIneqTskXLLIPLS`）。 -/
theorem nliTskXLLIPLS : bank_TSKAJXYXLLIPLS := Kepler.Text.packIneqTskXLLIPLS

/-- 1b 9/10：HOL ineq entry `TSKAJXY-delta_x4`（ineq.hl:341；PA21
`bank_TSKAJXYdx4`，x-空间盒 [4,2.01²]²×[2.8²,8]×[4,2.01²]²×[2.8²,8]）。
本波真闭合：`deltaX4` 二次型逐单项盒区间算术——`mul_le_mul` 十枚单项界
（x1² ≤ 4.0401²、x2x3/x5x6 ≤ 4.0401·8、x3x6 ≥ 2.8²·2.8² 等）+ linarith，
最坏角组合下界 ≈58.58 > 0（常数余量）。 -/
theorem nliTskdx4 : bank_TSKAJXYdx4 := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h1h' : x1 ≤ 4.0401 := by linarith [h1h, e]
  have h2h' : x2 ≤ 4.0401 := by linarith [h2h, e]
  have h4h' : x4 ≤ 4.0401 := by linarith [h4h, e]
  have h5h' : x5 ≤ 4.0401 := by linarith [h5h, e]
  have n1 : (0 : ℝ) ≤ x1 := by linarith
  have n2 : (0 : ℝ) ≤ x2 := by linarith
  have n3 : (0 : ℝ) ≤ x3 := by linarith
  have n4 : (0 : ℝ) ≤ x4 := by linarith
  have n5 : (0 : ℝ) ≤ x5 := by linarith
  have n6 : (0 : ℝ) ≤ x6 := by linarith
  have p11 : x1 * x1 ≤ 4.0401 * 4.0401 := mul_le_mul h1h' h1h' n1 (by norm_num)
  have p12 : (4 : ℝ) * 4 ≤ x1 * x2 := mul_le_mul h1l h2l (by norm_num) n1
  have p13 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x3 :=
    mul_le_mul h1l h3l (by norm_num) n1
  have p14 : x1 * x4 ≤ 4.0401 * 4.0401 :=
    mul_le_mul h1h' h4h' n4 (by norm_num)
  have p15 : (4 : ℝ) * 4 ≤ x1 * x5 := mul_le_mul h1l h5l (by norm_num) n1
  have p16 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x6 :=
    mul_le_mul h1l h6l (by norm_num) n1
  have p23 : x2 * x3 ≤ 4.0401 * 8 := mul_le_mul h2h' h3h n3 (by norm_num)
  have p25 : (4 : ℝ) * 4 ≤ x2 * x5 := mul_le_mul h2l h5l (by norm_num) n2
  have p36 : (2.8 : ℝ) ^ 2 * (2.8 : ℝ) ^ 2 ≤ x3 * x6 :=
    mul_le_mul h3l h6l (by norm_num) n3
  have p56 : x5 * x6 ≤ 4.0401 * 8 := mul_le_mul h5h' h6h n6 (by norm_num)
  unfold deltaX4
  linarith [p11, p12, p13, p14, p15, p16, p23, p25, p36, p56]

/-- 1b 10/10：HOL ineq entry `TSKAJXY-eulerA`（ineq.hl:324；PA21
`bank_TSKAJXYeulerA`，x-空间盒 [2.8²,8]×[4,2.01²]²×[2.8²,8]×[4,2.01²]²）。
本波真闭合：√ 单调性（`Real.le_sqrt`：√x1 ≥ 2.8、√x2/√x3 ≥ 2）+ 常数
区间算术——`eulerAX` 四项逐项下界 11.2 + 0 + 7.7999 + 7.7999（首项
√x1√x2√x3 ≥ 2.8·2·2；第二项线性因子 x2+x3−x4 ≥ 0；三/四项线性因子
x1+x3−x5、x1+x2−x6 ≥ 7.84+4−4.0401），真余量 ≈26.8。 -/
theorem nliTskeulerA : bank_TSKAJXYeulerA := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h5h' : x5 ≤ 4.0401 := by linarith [h5h, e]
  have h6h' : x6 ≤ 4.0401 := by linarith [h6h, e]
  have r1 : (2.8 : ℝ) ≤ Real.sqrt x1 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr h1l
  have r2 : (2 : ℝ) ≤ Real.sqrt x2 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have r3 : (2 : ℝ) ≤ Real.sqrt x3 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hsx1 : (0 : ℝ) ≤ Real.sqrt x1 := Real.sqrt_nonneg x1
  have hsx2 : (0 : ℝ) ≤ Real.sqrt x2 := Real.sqrt_nonneg x2
  have hsx3 : (0 : ℝ) ≤ Real.sqrt x3 := Real.sqrt_nonneg x3
  have t2 : (0 : ℝ) ≤ x2 + x3 - x4 := by linarith
  have t3 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x3 - x5 := by
    have e1 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
    linarith [e1, h1l, h3l, h5h']
  have t4 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x2 - x6 := by
    have e1 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
    linarith [e1, h1l, h2l, h6h']
  have p12 : (2.8 : ℝ) * 2 ≤ Real.sqrt x1 * Real.sqrt x2 :=
    mul_le_mul r1 r2 (by norm_num) hsx1
  have p123 : (2.8 : ℝ) * 2 * 2 ≤ Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 :=
    mul_le_mul p12 r3 (by norm_num) (mul_nonneg hsx1 hsx2)
  have z2 : (0 : ℝ) ≤ Real.sqrt x1 * (x2 + x3 - x4) :=
    mul_nonneg hsx1 t2
  have q3 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x2 * (x1 + x3 - x5) :=
    mul_le_mul r2 t3 (by linarith [t3]) hsx2
  have q4 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x3 * (x1 + x2 - x6) :=
    mul_le_mul r3 t4 (by linarith [t4]) hsx3
  unfold eulerAX
  linarith [p12, p123, z2, q3, q4]

/-- 中层骨架 1b 本体：TSKAJXY 十条的显式合取装配（照 PA21 `tsk_bank` def
逐位对齐 = merge_ineq.hl:1370-1377 string 序）。
-- NEEDS: 无独立债务——骨架债仅自上方 8 枚开放组件流入。 -/
theorem nliTskBank : tsk_bank :=
  ⟨nliTskGXSA, nliTskIYOUOBFsharpv2, nliTskIYOUOBFsym, nliTskRIBCYXUsharp,
    nliTskRIBCYXUsym, nliTskTADIAMB, nliTskWKGUESBsym, nliTskXLLIPLS,
    nliTskdx4, nliTskeulerA⟩

/-- 中层骨架 1c：GRKIBMP 切片组（merge_ineq.hl:3795 add_hyp 序；
PackingAuto21.lean:389，`GRKIBMP A V2` + `GRKIBMP B V2`，ineq.hl:1520/1537）。
资产状态：**两半均已 PA21 解析手证闭合**（2026-10-12：A V2 =
`bank_GRKIBMPAV2_proof` h0cut 三分+三倍角 arccos 种子+mm1 双侧围闭；
B V2 = `bank_GRKIBMPBV2_proof` 因式分解+单调+mm1<4/3 种子——尖锐边界组
两枚 residue16 销账，81 条记账"1c 两条"清零）。
-- RESOLVED: nliGrkBank := ⟨A V2, B V2⟩ 一行装配（编排者机械收口）。 -/
theorem nliGrkBank : grk_bank :=
  ⟨bank_GRKIBMPAV2_proof, bank_GRKIBMPBV2_proof⟩

/-! **中层骨架 1d（2026-10-13 nli 接线波前置展开）：81 条清单的其余 62 条
rest 叶**。PA21 已把 rest 叶拆为 62 条显式盒式 `bank_*` 合取
（PackingAuto21.lean:935 `pack_nonlinear_rest`，顺序 = IdLists 注册序；
PackingAuto21.lean:395 原 `PLACEHOLDER(G4)` 桩已废）并备齐 62 枚具名投影
`proj_bank_*`（PackingAuto21.lean:2488 起；消费样板 = PA25
`IXPOTPA_MERGED` 的 `proj_bank_IXPOTPA hnl y1 …` 逐应用法）。本节按"拆
单条"口径同步展开：62 枚具名骨架件 `nliRest*`（↔ PA21 62 枚 `proj_bank_*`
一一对应，rest 位次 k/62 记于各 docstring）+ 末端显式合取装配
`nliPackNonlinearRest`（签名至 `:=` 与冻结版逐字一致）。
应用签名审计（照 PA25 逐应用法逐条过）：60/62 为标准 6 变量盒（应用 =
`proj_bank_* hnl y1 … y6` + 12 盒前件）；例外 rest 2 `6096597438 a` 与
rest 60 `ZTGIJCF0` 为 1 变量盒（应用 = `proj_bank_* hnl h hh hhh` 形，
bank 定义体 delta 展开后照常逐应用，不构成接线障碍）。
本波真闭合 3/62（`#print axioms` = 标准三公理）：rest 2 `6096597438 a`
（常数算术）、rest 4 `1965189142 34`（`lfunY1 ≤ 1` 上界 + 线艺；
Interval/Cases.C1965189142x34 的 G4 证书在库冗余，其粘合引理归量产波，
与本体闭合互不依赖）、rest 60 `ZTGIJCF0`（spine 常数 + `Real.pi_lt_d4`
夹逼，真余量 ≈3.9e-5）。其余 59 条 deferred-compute（92 prep 家族重做
口径覆盖其中多数）；rest 9 `QITNPEA 3725403817` 内核闭合证书（964,984 叶，
2026-09-18，公理标准三）不在本仓，粘合引理归 nli 28+127 接线主波。 -/

/-- rest 1/62：HOL ineq entry `6096597438 b`（ineq.hl:1661，盒
[3,64]×[1,1]⁵；PA21 `bank_6096597438b` / `proj_bank_6096597438b`）。
已闭合：`Kepler.Interval.Cases.C6096597438b_pos`（78 叶，CertGD 证书）
经 `evalReal` 恒等式粘合；sin 节点用数学恒等的 hybrid 编码
`ite (t<3/4) (sin t) (cos |π/2−t|)`（Trans.lean `sinGen` 在 (1,2.25)
无覆盖），closed `atan 1` 走 `atan1K` 的 pi4D。证书的 disj 列表是
「主目标 ∨ 恒假目标」，证明体投影主目标（假目标由 `norm_num` 排除）。 -/
private theorem nliRest6096597438b_hybrid_sin (t : ℝ) :
    (if t - 3 / 4 < 0 then Real.sin t else Real.cos |Real.pi / 2 - t|) =
      Real.sin t := by
  by_cases h : t - 3 / 4 < 0
  · simp [h]
  · simp only [h, if_false, Real.cos_abs, Real.cos_pi_div_two_sub]

/-- `arcsin u = 2 * arctan (u / (1 + sqrt (1 - u^2)))` on `(-1, 1)`
(the emitter's half-angle form). -/
private theorem nliRest6096597438b_two_atan (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
    2 * Real.arctan (u / (1 + Real.sqrt (1 - u * u))) = Real.arcsin u := by
  have hu2sq : u * u < 1 := by nlinarith
  have h1mu : 0 < 1 - u * u := by linarith
  have hs : 0 < Real.sqrt (1 - u * u) := Real.sqrt_pos.mpr h1mu
  have hs2 : (Real.sqrt (1 - u * u)) ^ 2 = 1 - u * u :=
    Real.sq_sqrt (le_of_lt h1mu)
  set s := Real.sqrt (1 - u * u)
  have h1s : 0 < 1 + s := by linarith
  have hw1 : -1 < u / (1 + s) := by
    rw [lt_div_iff₀ h1s]; nlinarith
  have hw2 : u / (1 + s) < 1 := by
    rw [div_lt_iff₀ h1s]; nlinarith
  rw [Real.two_mul_arctan hw1 hw2]
  have hden : 1 - (u / (1 + s)) ^ 2 = 2 * s / (1 + s) := by
    field_simp [h1s.ne']; nlinarith [hs2]
  have hw : 2 * (u / (1 + s)) / (1 - (u / (1 + s)) ^ 2) = u / s := by
    rw [hden]; field_simp [h1s.ne', hs.ne']
  rw [hw]
  simpa [s, sq] using (Real.arcsin_eq_arctan ⟨hu1, hu2⟩).symm

private theorem nliRest6096597438b_cos797_pos :
    0 < Real.cos ((797 : ℝ) / 1000) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_gt_three]

private theorem nliRest6096597438b_cos797_lt_one :
    Real.cos ((797 : ℝ) / 1000) < 1 := by
  have h := Real.cos_lt_one_div_sqrt_sq_add_one
    (x := (797 : ℝ) / 1000)
    (by nlinarith [Real.pi_gt_three]) (by nlinarith [Real.pi_gt_three])
    (by norm_num)
  have hpos : 0 < ((797 : ℝ) / 1000) ^ 2 + 1 := by positivity
  have hlt : 1 / Real.sqrt (((797 : ℝ) / 1000) ^ 2 + 1) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hpos), Real.lt_sqrt (by norm_num)]
    nlinarith [sq_nonneg ((797 : ℝ) / 1000)]
  exact lt_trans h hlt

theorem nliRest6096597438b : bank_6096597438b := by
  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hx2 : x2 = 1 := by linarith
  have hx3 : x3 = 1 := by linarith
  have hx4 : x4 = 1 := by linarith
  have hx5 : x5 = 1 := by linarith
  have hx6 : x6 = 1 := by linarith
  subst hx2; subst hx3; subst hx4; subst hx5; subst hx6
  let ρ : Fin 6 → ℝ := ![x1, 1, 1, 1, 1, 1]
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C6096597438bBox ρ := by
    intro i
    fin_cases i
    · simp [Kepler.Interval.Cases.C6096597438bBox, Kepler.Interval.DInterval.mem, ρ]
      constructor <;> norm_num <;> linarith
    all_goals
      simp [Kepler.Interval.Cases.C6096597438bBox, Kepler.Interval.DInterval.mem, ρ]
  have hdisj := Kepler.Interval.Cases.C6096597438b_pos ρ hmem
  rcases hdisj with ⟨g, hgmem, hgeval⟩
  simp only [Kepler.Interval.Cases.C6096597438bGoals, List.mem_cons,
    List.not_mem_nil, or_false] at hgmem
  rcases hgmem with rfl | rfl
  · simp only [Kepler.Interval.DisjGoal.eval] at hgeval
    have hid : Kepler.Interval.Cases.C6096597438bExpr0.evalReal ρ =
        2 * Real.pi - 2 * asn797k x1 1 1 1 1 1 -
          (0.591 - 0.0331 * x1 + 0.506 * lfun 1 + 1) := by
      dsimp only [Kepler.Interval.Cases.C6096597438bExpr0,
        Kepler.Interval.Cases.C6096597438bMkExpr0,
        Kepler.Interval.IExpr.evalReal, Kepler.Interval.transReal]
      simp only [Kepler.Interval.Dyadic.toReal_def, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val',
        Fin.isValue, Fin.zero_eta, Fin.mk_one, pow_zero, mul_one, one_mul,
        Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, zpow_zero, zpow_one,
        zpow_neg, zpow_ofNat, ρ]
      have hpi : (4 : ℝ) * Real.arctan 1 = Real.pi := by
        rw [Real.arctan_one]; ring
      rw [hpi]
      have h34 : (3 : ℝ) * (2 ^ 2)⁻¹ = 3 / 4 := by norm_num
      rw [h34]
      rw [nliRest6096597438b_hybrid_sin]
      have hc : |Real.cos ((797 : ℝ) / 1000)| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith [nliRest6096597438b_cos797_pos],
          nliRest6096597438b_cos797_lt_one⟩
      have hs : |Real.sin (Real.pi / x1)| ≤ 1 :=
        abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      have hu : |Real.cos ((797 : ℝ) / 1000) * Real.sin (Real.pi / x1)| < 1 := by
        rw [abs_mul]
        calc |Real.cos ((797 : ℝ) / 1000)| * |Real.sin (Real.pi / x1)|
            ≤ |Real.cos ((797 : ℝ) / 1000)| * 1 :=
              mul_le_mul_of_nonneg_left hs (abs_nonneg _)
          _ = |Real.cos ((797 : ℝ) / 1000)| := by rw [mul_one]
          _ < 1 := hc
      rw [nliRest6096597438b_two_atan _
        (abs_lt.mp hu).1 (abs_lt.mp hu).2]
      simp [asn797k, lfun, h0]
      have h797 : (0.797 : ℝ) = 797 / 1000 := by norm_num
      rw [h797]
      norm_num
    rw [hid] at hgeval
    linarith
  · simp only [Kepler.Interval.DisjGoal.eval, Kepler.Interval.Cases.C6096597438bExpr1,
      Kepler.Interval.Cases.C6096597438bMkExpr1, Kepler.Interval.IExpr.evalReal] at hgeval
    norm_num at hgeval

/-- rest 2/62：HOL ineq entry `6096597438 a`（ineq.hl:1650，1 变量盒
[1,1]；PA21 `bank_6096597438a` / `proj_bank_6096597438a`）。
本波真闭合：`lfun 1 = 1`（`div_self`）后纯常数算术
（0.591 − 0.0331·64 + 0.506 + 1 = −0.0214 < 0）。 -/
theorem nliRest6096597438a : bank_6096597438a := by
  intro _h _hl _hh
  have hne : (h0 - 1 : ℝ) ≠ 0 := by norm_num [h0]
  have hlf : lfun 1 = 1 := by
    unfold lfun
    exact div_self hne
  rw [hlf]
  norm_num

/-- rest 3/62：HOL ineq entry `1965189142 a`（ineq.hl:1598，盒
[1.0,1.26]×[3,34]×[1,1]⁴；PA21 `bank_1965189142a` /
`proj_bank_1965189142a`）。资产状态：deferred-compute（`asnFnhk` 实分析
内容，证书不在库）。**已兑现 2026-11-12**（biefjhu-tm-w2）：证书发射入
`Kepler.Interval.Cases.C1965189142aHull`（300 叶 `by decide +kernel`，
零新增公理），closer `Kepler.Text.packIneqABIEFJHUa`
（PA22 `pka_bief_close` ∘ 证书正性）。
-- NEEDS: G4 证书发射（~~原需求~~ 已兑现）；§2a 查表接线主波（nli 28+127）
-- 其余件不变。 -/
theorem nliRest1965189142a : bank_1965189142a := Kepler.Text.packIneqABIEFJHUa

/-- rest 4/62：HOL ineq entry `1965189142 34`（ineq.hl:1587，盒
[1.0,1.26]×[1,1]⁵；PA21 `bank_1965189142x34` /
`proj_bank_1965189142x34`）。
本波真闭合：x1 ≥ 1 给 `lfunY1 … ≤ 1`，常数部 0.591 − 0.0331·34 = −0.5344
主导（余量 ≈0.0284）。Interval/Cases.C1965189142x34 的 G4 证书在库冗余
（其粘合引理归量产接线波，与本体闭合互不依赖）。 -/
theorem nliRest1965189142x34 : bank_1965189142x34 := by
  intro x1 x2 x3 x4 x5 x6 h1l _h1h _h2l _h2h _h3l _h3h _h4l _h4h _h5l _h5h _h6l _h6h
  have hlf : lfunY1 x1 x2 x3 x4 x5 x6 ≤ 1 := by
    unfold lfunY1 lfun h0
    exact (div_le_one (by norm_num : (0 : ℝ) < 1.26 - 1)).mpr (by linarith)
  have hc : (0.591 : ℝ) - 0.0331 * 34 = -0.5344 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- rest 5/62：HOL ineq entry `JSPEVYT`（ineq.hl:1495，盒
[1,1]³×[2hmin,√8]²×[2,√8]；PA21 `bank_JSPEVYT` / `proj_bank_JSPEVYT`）。
资产状态：
**W2b 纯 Lean 闭合**（nli-w2b-hminus 2026-10-28）：与 CIHTIUM 同族同法
（w2b 块 `3/2 < hminus²` + CJFZZDW 逐槽保序平移）：eta_y² = a·b·c/ups 在
[4hminus²,√8]²×[4,√8] 三步保序至角点 (2hminus,2hminus,2)，角点值
4·(4hminus²)²/(16·4hminus²−16) ≥ 9/5 > 1.34² 字面量算术（9/5 因子式
(A−6)(5A−6) ≥ 0 定号）。探针 `$S/nli-w2b-hminus/probe_jspevyt.log`：RC=0，
`#print axioms Kepler.Assembly.nliRestJSPEVYT` = 标准三
（propext/choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 复用 w2b 块）。 -/
theorem nliRestJSPEVYT : bank_JSPEVYT := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0:ℝ) ≤ hminus := by linarith
  have hH : (3:ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6:ℝ) < 4 * hminus ^ 2 := by linarith
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3:ℝ) ^ 2 := by nlinarith [h13, hmn]
    linarith
  -- x-空间盒事实：a=y4², b=y5² ∈ [4hminus², 8]，c=y6² ∈ [4, 8]
  have b4 : 4 * hminus ^ 2 ≤ y4 * y4 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y4 * y4 :=
      mul_le_mul h4l h4l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : 4 * hminus ^ 2 ≤ y5 * y5 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y5 * y5 :=
      mul_le_mul h5l h5l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b5u : y5 * y5 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y5 * y5 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h5h h5h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b6 : (4:ℝ) ≤ y6 * y6 := by
    have s : (2:ℝ) * 2 = 4 := by norm_num
    have m : (2:ℝ) * 2 ≤ y6 * y6 := mul_le_mul h6l h6l (by norm_num) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  have g4 : (6:ℝ) ≤ y4 * y4 := hA6.le.trans b4
  have g5 : (6:ℝ) ≤ y5 * y5 := hA6.le.trans b5
  -- ups 正性（四处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u b6 b6u
  have huab4 : 0 < upsX (y4*y4) (y5*y5) 4 :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (by norm_num) (by norm_num)
  have huAb4 : 0 < upsX (4*hminus^2) (y5*y5) 4 :=
    w2bupsPos _ _ _ hA6.le hA8 g5 b5u (by norm_num) (by norm_num)
  have huAA4 : 0 < upsX (4*hminus^2) (4*hminus^2) 4 :=
    w2bupsPos _ _ _ hA6.le hA8 hA6.le hA8 (by norm_num) (by norm_num)
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  -- 槽位差平方界
  have hab4 : ((y4*y4) - (y5*y5))^2 ≤ 4 * (y6*y6) := by
    have u1 : (y4*y4) - (y5*y5) ≤ 2 := by linarith
    have u2 : (y5*y5) - (y4*y4) ≤ 2 := by linarith
    have s4 : ((y4*y4) - (y5*y5))^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have h16 : (16:ℝ) ≤ 4 * (y6*y6) := by nlinarith [b6]
    linarith
  have hsb4 : ((y5*y5) - 4)^2 ≤ 4*hminus^2 * (y4*y4) := by
    have u1 : (y5*y5) - 4 ≤ 4 := by linarith
    have u2 : 4 - (y5*y5) ≤ 4 := by linarith
    have s4 : ((y5*y5) - 4)^2 ≤ 16 := by nlinarith [u1, u1, u2, u2]
    have hAA : (16:ℝ) ≤ 4*hminus^2 * (y4*y4) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y4*y4) :=
        mul_le_mul_of_nonneg_left b4 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hss4 : (4*hminus^2 - 4)^2 ≤ 4*hminus^2 * (y5*y5) := by
    have u1 : 4*hminus^2 - 4 ≤ 4 := by linarith
    have u2 : 4 - 4*hminus^2 ≤ 4 := by linarith
    have s4 : (4*hminus^2 - 4)^2 ≤ 16 := by nlinarith [u1, u1, u2, u2]
    have hAA : (16:ℝ) ≤ 4*hminus^2 * (y5*y5) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y5*y5) :=
        mul_le_mul_of_nonneg_left b5 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,4) ≥ E(A,b,4) ≥ E(A,A,4) ≥ 9/5 > 1.34²
  have s3 : (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2betaStep3 _ _ _ _ hprod huab4 huabc b6 hab4
  have s2 : (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg h5n (by norm_num)) huAb4 huab4 b4 hsb4
  have huB44 : 0 < upsX (y5*y5) (4*hminus^2) 4 :=
    w2bupsPos _ _ _ g5 b5u hA6.le hA8 (by norm_num) (by norm_num)
  have s1pre : (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4
      ≤ (y5*y5) * (4*hminus^2) * 4 / upsX (y5*y5) (4*hminus^2) 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg (by linarith) (by norm_num)) huAA4 huB44 b5 hss4
  have s1 : (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4
      ≤ (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := by
    have c1 : (y5*y5) * (4*hminus^2) * 4 / upsX (y5*y5) (4*hminus^2) 4
        = (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := by
      rw [w2bhsymP (y5*y5) (4*hminus^2) 4]; ring
    linarith [s1pre, c1]
  have hcorner : (1.34:ℝ)^2 < (4*hminus^2)*(4*hminus^2)*4
      / upsX (4*hminus^2) (4*hminus^2) 4 := by
    have hups4 : upsX (4*hminus^2) (4*hminus^2) 4 = 16*(4*hminus^2) - 16 := by
      unfold upsX; ring
    have hf : (0:ℝ) ≤ (4*hminus^2 - 6)*(5*(4*hminus^2) - 6) :=
      mul_nonneg (sub_nonneg.mpr hA6.le) (by linarith [hA6.le])
    have hpos16 : (0:ℝ) < 16*(4*hminus^2) - 16 := by linarith
    rw [hups4, lt_div_iff₀ hpos16]
    nlinarith [hf, hA6.le]
  have heq : eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : eta_y y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 := s3
    _ ≥ (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := s2
    _ ≥ (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4 := s1
    _ > 1.34 ^ 2 := hcorner


/-- rest 6/62：HOL ineq entry `QITNPEA 4003532128 a`（ineq.hl:1290，盒
[2hmin,2hplus]×[2,√8]×[√2,√2]³×[2,√8]；PA21 `bank_QITNPEA4003532128a` /
`proj_bank_QITNPEA4003532128a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA4003532128a : bank_QITNPEA4003532128a :=
  Kepler.NliQitnpea.nliRestQITNPEA4003532128a_proved

/-- rest 7/62：HOL ineq entry `IXPOTPA`（ineq.hl:1265，盒
[2hmin,2hplus]×[2,2hmin]²×[√8,4hmin]×[2,2hmin]²；PA21 `bank_IXPOTPA` /
`proj_bank_IXPOTPA`——PA25 `IXPOTPA_MERGED` 已按逐应用法消费此投影）。
资产状态：deferred-compute（证书不在库）。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestIXPOTPA : bank_IXPOTPA :=
  Kepler.Text.TaylorSecond.NLI6.IxpotpaE1.bank_IXPOTPA_proved

/-- rest 8/62：HOL ineq entry `TXQTPVC`（ineq.hl:1241，盒
[2hmin,2hplus]×[2,2hmin]²×[2,√8]×[2,2hmin]²；PA21 `bank_TXQTPVC` /
`proj_bank_TXQTPVC`——PA25 `TXQTPVC_MERGED` 已消费）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestTXQTPVC : bank_TXQTPVC := Kepler.Nli.RestCompact.CloseAll36.nliRestTXQTPVC

/-- rest 9/62：HOL ineq entry `QITNPEA 3725403817`（ineq.hl:1221，盒
[2hmin,2hplus]×[2,2hmin]³×[2,2.1]×[2,2hmin]²；PA21
`bank_QITNPEA3725403817` / `proj_bank_QITNPEA3725403817`）。
已闭合：在库 G4 证书 `Kepler.Interval.Cases.CQITNPEAx3725403817`
（964,984 叶 / 2,775 分片，prec 64 bb_arb）经 `evalReal` 恒等式粘合
（`A2QITNPEAGlue`：ite 树 = atn2 逐臂桥 + `39/25 − dihY` 恒等式）+
端点嵌入（`mi_hminus_prop`/`hplus` 十进制原盒 ⊆ dyadic 外扩盒）。 -/
theorem nliRestQITNPEA3725403817 : bank_QITNPEA3725403817 :=
  A2Rest9W1.nliRestQITNPEA3725403817_slot
    Kepler.Interval.Cases.CQITNPEAx3725403817_pos

/-- rest 10/62：HOL ineq entry `QITNPEAv2 4003532128`（ineq.hl:1193，盒
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]²；PA21
`bank_QITNPEAv24003532128` / `proj_bank_QITNPEAv24003532128`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEAv24003532128 : bank_QITNPEAv24003532128 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEAv24003532128

/-- rest 11/62：HOL ineq entry `PEMKWKU`（ineq.hl:1169，盒
[2hmin,2hplus]×[2,√8]×[2,2hmin]×[2,√8]×[2,2hmin]×[2,√8]；PA21
`bank_PEMKWU` / `proj_bank_PEMKWU`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestPEMKWU : bank_PEMKWU := Kepler.Nli.RestCompact.CloseAll36.nliRestPEMKWU

/-- rest 12/62：HOL ineq entry `TEWNSCJ`（ineq.hl:1146，盒
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]²；PA21 `bank_TEWNSCJ` /
`proj_bank_TEWNSCJ`——PA25 `TEWNSCJ_MERGED` 已消费，hrad/he1/he2 桥
`p25_gamma23Full8X_yOfX_eq` 就位）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestTEWNSCJ : bank_TEWNSCJ := Kepler.Nli.RestCompact.CloseAll36.nliRestTEWNSCJ

/-- rest 13/62：HOL ineq entry `QITNPEA 5400790175 b`（ineq.hl:1121，盒
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²；PA21
`bank_QITNPEA5400790175b` / `proj_bank_QITNPEA5400790175b`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5400790175b : bank_QITNPEA5400790175b := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA5400790175b

/-- rest 14/62：HOL ineq entry `QITNPEA 5400790175 a`（ineq.hl:1103，
盒同 rest 13；PA21 `bank_QITNPEA5400790175a` /
`proj_bank_QITNPEA5400790175a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5400790175a : bank_QITNPEA5400790175a := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA5400790175a

/-- rest 15/62：HOL ineq entry `QITNPEA 3848804089`（ineq.hl:1059，盒
[2hmin,2hplus]×[2,2hmin]⁵；PA21 `bank_QITNPEA3848804089` /
`proj_bank_QITNPEA3848804089`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA3848804089 : bank_QITNPEA3848804089 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA3848804089

/-- rest 16/62：HOL ineq entry `QITNPEA 5814748276`（ineq.hl:1041，盒同
rest 15；PA21 `bank_QITNPEA5814748276` / `proj_bank_QITNPEA5814748276`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5814748276 : bank_QITNPEA5814748276 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA5814748276

/-- rest 17/62：HOL ineq entry `QITNPEA 6206775865`（ineq.hl:1023，盒同
rest 15；PA21 `bank_QITNPEA6206775865` / `proj_bank_QITNPEA6206775865`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA6206775865 : bank_QITNPEA6206775865 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA6206775865

/-- rest 18/62：HOL ineq entry `QITNPEA 5653753305`（ineq.hl:1004，盒
[2hmin,2hplus]×[2,2hmin]⁵；PA21 `bank_QITNPEA5653753305` /
`proj_bank_QITNPEA5653753305`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5653753305 : bank_QITNPEA5653753305 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA5653753305

/-- rest 19/62：HOL ineq entry `BIXPCGW 9455898160`（ineq.hl:985，盒
[2hmin,2hplus]×[2,2hmin]⁵，HOL 字面 `-- #0.00569` 双重负号；PA21
`bank_BIXPCGW9455898160` / `proj_bank_BIXPCGW9455898160`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW9455898160 : bank_BIXPCGW9455898160 := Kepler.Nli.RestCompact.CloseAll36.nliRestBIXPCGW9455898160

/-- rest 20/62：HOL ineq entry `FWGKMBZ`（ineq.hl:967，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_FWGKMBZ` / `proj_bank_FWGKMBZ`）。

证明（nli A1 车道，2026-10-22）：在库 G4 证书
`Kepler.Interval.Cases.CFWGKMBZ`（605 分片 + Base，205,418 叶，
`CFWGKMBZ_pos`）经 `evalReal` 粘合（证书表达式 = `yOfX deltaX`，全多项式）
+ 端点嵌入（十进制原盒 ⊆ dyadic 外扩盒，`mi_hminus_prop`）。 -/
theorem nliRestFWGKMBZ : bank_FWGKMBZ := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsqrt8 : Real.sqrt 8 ≤ Kepler.Interval.Dyadic.toReal
      (⟨759250125, -28⟩ : Kepler.Interval.Dyadic) := by
    rw [Kepler.Interval.Dyadic.toReal_def]
    norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg 8]
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.CFWGKMBZBox
      ![hminus, y1, y2, y3, y4, y5, y6] := by
    intro i
    fin_cases i
    · show (⟨⟨322122547, -28⟩, ⟨348966093, -28⟩⟩ :
          Kepler.Interval.DInterval).mem hminus
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        linarith [mi_hminus_prop.1]
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        linarith [mi_hminus_prop.2.1]
    · show (⟨⟨2576980377, -30⟩, ⟨711568707, -28⟩⟩ :
          Kepler.Interval.DInterval).mem y1
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        linarith [mi_hminus_prop.1]
      · rw [Kepler.Interval.Dyadic.toReal_def]
        norm_num [hplus] at h1h ⊢
        linarith
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y2
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h2l
      · exact le_trans h2h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y3
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h3l
      · exact le_trans h3h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y4
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h4l
      · exact le_trans h4h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y5
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h5l
      · exact le_trans h5h hsqrt8
    · show (⟨⟨2, 0⟩, ⟨759250125, -28⟩⟩ : Kepler.Interval.DInterval).mem y6
      constructor
      · rw [Kepler.Interval.Dyadic.toReal_def]; norm_num
        exact h6l
      · exact le_trans h6h hsqrt8
  have heq : ∀ ρ : Fin 7 → ℝ,
      Kepler.Interval.Cases.CFWGKMBZExpr.evalReal ρ =
        yOfX deltaX (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) := by
    intro ρ
    simp only [Kepler.Interval.Cases.CFWGKMBZExpr, Kepler.Interval.IExpr.evalReal,
      deltaX, yOfX, Kepler.Interval.Dyadic.toReal_int, Int.cast_zero, sub_zero]
  have hpos := Kepler.Interval.Cases.CFWGKMBZ_pos
    ![hminus, y1, y2, y3, y4, y5, y6] hmem
  rw [heq] at hpos
  simpa using hpos

/-- rest 21/62：HOL ineq entry `FHBVYXZ b`（ineq.hl:942；PA21
`bank_FHBVYXZb` / `proj_bank_FHBVYXZb`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestFHBVYXZb : bank_FHBVYXZb := Kepler.Nli.RestCompact.CloseAll36.nliRestFHBVYXZb

/-- rest 23/62：HOL ineq entry `FHBVYXZv2 a`（ineq.hl:888；PA21
`bank_FHBVYXZv2a` / `proj_bank_FHBVYXZv2a`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestFHBVYXZv2a : bank_FHBVYXZv2a := Kepler.Nli.RestCompact.CloseAll36.nliRestFHBVYXZv2a

/-- rest 22/62：HOL ineq entry `FHBVYXZ a`（ineq.hl:914；PA21
`bank_FHBVYXZa` / `proj_bank_FHBVYXZa`）。资产状态：**派生态真证**
（fhb-sym-split-w1，2026-12-01）：经 `Kepler.Text.fhb_a_of_v2a`（sym23
不变性 + `0.0057 > 0`，标准三零 `sorryAx`）直接由 rest 23
`nliRestFHBVYXZv2a` 推导，无独立债叶（合取位次于下方
`nliPackNonlinearRest` 保持 22→23 不变）；待 `nliRestFHBVYXZv2a`
经 `fhb-hybrid-pilot-w1` 闭合后两件同时全标准三。 -/
theorem nliRestFHBVYXZa : bank_FHBVYXZa :=
  Kepler.Text.fhb_a_of_v2a nliRestFHBVYXZv2a

/-- rest 24/62：HOL ineq entry `QITNPEA 2134082733`（ineq.hl:864，盒
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²；PA21
`bank_QITNPEA2134082733` / `proj_bank_QITNPEA2134082733`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA2134082733 : bank_QITNPEA2134082733 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA2134082733

/-- rest 25/62：HOL idv `QITNPEA1 2 2 9063653052 A`（ineq.hl:845-862
make_F4/add_QITNPEA1 循环；PA21 `bank_QITNPEA1_2_2 = bank_QITNPEA1tmpl
2 2` / `proj_bank_QITNPEA1_2_2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_2 : bank_QITNPEA1_2_2 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_2

/-- rest 26/62：HOL idv `QITNPEA1 2 1 9063653052 A`（同循环；PA21
`bank_QITNPEA1_2_1` / `proj_bank_QITNPEA1_2_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_1 : bank_QITNPEA1_2_1 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_1

/-- rest 27/62：HOL idv `QITNPEA1 2 0 9063653052 A`（同循环；PA21
`bank_QITNPEA1_2_0` / `proj_bank_QITNPEA1_2_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_0 : bank_QITNPEA1_2_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA1_2_0

/-- rest 28/62：HOL idv `QITNPEA1 1 2 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_2` / `proj_bank_QITNPEA1_1_2`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2 :=
  Kepler.Text.QitnpeaTermMerge.merge_bank_QITNPEA1_1_2

/-- rest 29/62：HOL idv `QITNPEA1 1 1 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_1` / `proj_bank_QITNPEA1_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_1 : bank_QITNPEA1_1_1 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA1_1_1

/-- rest 30/62：HOL idv `QITNPEA1 1 0 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_0` / `proj_bank_QITNPEA1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_0 : bank_QITNPEA1_1_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA1_1_0

/-- rest 31/62：HOL ineq entry `QITNPEA 9939613598`（ineq.hl:798，盒
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]²；PA21
`bank_QITNPEA9939613598` / `proj_bank_QITNPEA9939613598`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA9939613598 : bank_QITNPEA9939613598 := Kepler.Nli.RestCompact.CloseAll36.nliRestQITNPEA9939613598

/-- rest 32/62：HOL ineq entry `BIXPCGW 7274157868 a`（ineq.hl:776，盒同
rest 31；PA21 `bank_BIXPCGW7274157868a` /
`proj_bank_BIXPCGW7274157868a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW7274157868a : bank_BIXPCGW7274157868a := Kepler.Nli.RestCompact.CloseAll36.nliRestBIXPCGW7274157868a

/-- rest 33/62：HOL ineq entry `BIXPCGW b`（ineq.hl:758，盒
[2hmin,2hplus]×[2,√8]²×[2,2hplus]×[2,√8]²；PA21 `bank_BIXPCGWb` /
`proj_bank_BIXPCGWb`）。资产状态：**真证**（2026-11-06 `nli-bank-triage` M1）。
证法：`deltaX` 对每个变量单独凹 ⇒ 盒上最小值在角点；有理放大盒 64 个角点
`norm_num` 判决（min 92.559 > 92 > 60，真最小 96.11）。实现在
`Kepler/NliBanks.lean`（211 行，只 import `PackingAuto21`，无环）。 -/
theorem nliRestBIXPCGWb : bank_BIXPCGWb := Kepler.NliBanks.nliRestBIXPCGWb

/-- rest 34/62：HOL ineq entry `BIXPCGW 1738910218 a2`（ineq.hl:739，盒
同 rest 33；PA21 `bank_BIXPCGW1738910218a2` /
`proj_bank_BIXPCGW1738910218a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 :=
  Kepler.NliBanks2.nliBIXPCGW1738910218a2

/-- rest 35/62：HOL ineq entry `BIXPCGW 7080972881 a2`（ineq.hl:721，盒
[2hmin,2hplus]×[2hmin,√8]×[2,√8]⁴；PA21 `bank_BIXPCGW7080972881a2` /
`proj_bank_BIXPCGW7080972881a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 :=
  Kepler.NliBanks2.nliBIXPCGW7080972881a2

/-- rest 36/62：HOL ineq entry `BIXPCGW 6652007036 a2`（ineq.hl:701，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_BIXPCGW6652007036a2` /
`proj_bank_BIXPCGW6652007036a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 :=
  Kepler.NliBanks2.nliBIXPCGW6652007036a2

/-- rest 37/62：HOL ineq entry `GLFVCVK4 2477216213 y4subcrit`
（ineq.hl:675，盒 [2hmin,2hplus]×[2hmin,√8]×[2,2hmin]⁴；PA21
`bank_GLFVCVK4y4subcrit` / `proj_bank_GLFVCVK4y4subcrit`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4subcrit : bank_GLFVCVK4y4subcrit := Kepler.Nli.RestCompact.CloseAll36.nliRestGLFVCVK4y4subcrit

/-- rest 38/62：HOL ineq entry `GLFVCVK4 2477216213 y4supercrit`
（ineq.hl:649，盒 [2hmin,2hplus]×[2,2h0]×[2,2hmin]×[2hplus,√8]×
[2,2hmin]²；PA21 `bank_GLFVCVK4y4supercrit` /
`proj_bank_GLFVCVK4y4supercrit`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4supercrit : bank_GLFVCVK4y4supercrit := Kepler.Nli.RestCompact.CloseAll36.nliRestGLFVCVK4y4supercrit

/-- rest 39/62：HOL ineq entry `GLFVCVK4 2477216213 y4crit`
（ineq.hl:623，盒 [2hmin,2hplus]×[2hmin,2hplus]×[2,2hmin]×
[2hmin,2hplus]×[2,2hmin]²；PA21 `bank_GLFVCVK4y4crit` /
`proj_bank_GLFVCVK4y4crit`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4crit : bank_GLFVCVK4y4crit := Kepler.Nli.RestCompact.CloseAll36.nliRestGLFVCVK4y4crit

/-- rest 40/62：HOL ineq entry `GLFVCVK4a 8328676778`（ineq.hl:586，盒
[2hmin,2hplus]×[2,2hmin]²×[2hmin,2hplus]×[2,2hmin]²；PA21
`bank_GLFVCVK4a8328676778` / `proj_bank_GLFVCVK4a8328676778`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4a8328676778 : bank_GLFVCVK4a8328676778 := Kepler.Nli.RestCompact.CloseAll36.nliRestGLFVCVK4a8328676778

/-- rest 41/62：HOL ineq entry `GLFVCVK4 2477216213`（ineq.hl:559，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_GLFVCVK4` / `proj_bank_GLFVCVK4`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4 : bank_GLFVCVK4 := Kepler.Nli.RestCompact.CloseAll36.nliRestGLFVCVK4

/-- rest 42/62：HOL ineq entry `MKFKQWU halfwt`（ineq.hl:523，盒
[2hmin,2hplus]×[2hplus,√8]×[2,√8]×[2hmin,√8]×[2,√8]²；PA21
`bank_MKFKQWUhalfwt` / `proj_bank_MKFKQWUhalfwt`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestMKFKQWUhalfwt : bank_MKFKQWUhalfwt :=
  Kepler.NliBanks5.nliRestMKFKQWUhalfwt

/-- rest 43/62：HOL ineq entry `MKFKQWU`（ineq.hl:502，盒
[2hmin,2hplus]×[2hmin,√8]²×[2,√8]×[2hmin,√8]²；PA21 `bank_MKFKQWU` /
`proj_bank_MKFKQWU`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestMKFKQWU : bank_MKFKQWU :=
  Kepler.NliBanks3.nliRestMKFKQWU

/-- rest 44/62：HOL idv `ZTGIJCF4 1 1 1 1 1821661595`（ineq.hl:486-499
make_F4 循环；PA21 `bank_ZTGIJCF4_1_1_1_1 = bank_ZTGIJCF4tmpl 1 1 1 1` /
`proj_bank_ZTGIJCF4_1_1_1_1`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_1_1 : bank_ZTGIJCF4_1_1_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_1

/-- rest 45/62：HOL idv `ZTGIJCF4 1 1 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_1_0` / `proj_bank_ZTGIJCF4_1_1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_1_0 : bank_ZTGIJCF4_1_1_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_0

/-- rest 46/62：HOL idv `ZTGIJCF4 1 1 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_0_1` / `proj_bank_ZTGIJCF4_1_1_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_0_1 : bank_ZTGIJCF4_1_1_0_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_0_1

/-- rest 47/62：HOL idv `ZTGIJCF4 1 1 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_0_0` / `proj_bank_ZTGIJCF4_1_1_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_0_0 : bank_ZTGIJCF4_1_1_0_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_1_1_0_0

/-- rest 48/62：HOL idv `ZTGIJCF4 1 0 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_1_1` / `proj_bank_ZTGIJCF4_1_0_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_1_1 : bank_ZTGIJCF4_1_0_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_1

/-- rest 49/62：HOL idv `ZTGIJCF4 1 0 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_1_0` / `proj_bank_ZTGIJCF4_1_0_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_1_0 : bank_ZTGIJCF4_1_0_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_0

/-- rest 50/62：HOL idv `ZTGIJCF4 1 0 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_0_1` / `proj_bank_ZTGIJCF4_1_0_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_0_1 : bank_ZTGIJCF4_1_0_0_1 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_1_0_0_1

/-- rest 51/62：HOL idv `ZTGIJCF4 1 0 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_0_0` / `proj_bank_ZTGIJCF4_1_0_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_0_0 : bank_ZTGIJCF4_1_0_0_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_1_0_0_0

/-- rest 52/62：HOL idv `ZTGIJCF4 0 1 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_1_1` / `proj_bank_ZTGIJCF4_0_1_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_1_1 : bank_ZTGIJCF4_0_1_1_1 :=
  Kepler.NliBanks5.nliRestZTGIJCF4_0_1_1_1

/-- rest 53/62：HOL idv `ZTGIJCF4 0 1 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_1_0` / `proj_bank_ZTGIJCF4_0_1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_1_0 : bank_ZTGIJCF4_0_1_1_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_0_1_1_0

/-- rest 54/62：HOL idv `ZTGIJCF4 0 1 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_0_1` / `proj_bank_ZTGIJCF4_0_1_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_0_1 : bank_ZTGIJCF4_0_1_0_1 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_0_1_0_1

/-- rest 55/62：HOL idv `ZTGIJCF4 0 1 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_0_0` / `proj_bank_ZTGIJCF4_0_1_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_0_0 : bank_ZTGIJCF4_0_1_0_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_0_1_0_0

/-- rest 56/62：HOL idv `ZTGIJCF4 0 0 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_1_1` / `proj_bank_ZTGIJCF4_0_0_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_1_1 : bank_ZTGIJCF4_0_0_1_1 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_0_0_1_1

/-- rest 57/62：HOL idv `ZTGIJCF4 0 0 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_1_0` / `proj_bank_ZTGIJCF4_0_0_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_1_0 : bank_ZTGIJCF4_0_0_1_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_0_0_1_0

/-- rest 58/62：HOL idv `ZTGIJCF4 0 0 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_0_1` / `proj_bank_ZTGIJCF4_0_0_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_0_1 : bank_ZTGIJCF4_0_0_0_1 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_0_0_0_1

/-- rest 59/62：HOL idv `ZTGIJCF4 0 0 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_0_0` / `proj_bank_ZTGIJCF4_0_0_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_0_0 : bank_ZTGIJCF4_0_0_0_0 := Kepler.Nli.RestCompact.CloseAll36.nliRestZTGIJCF4_0_0_0_0

/-- rest 60/62：HOL ineq entry `ZTGIJCF0`（ineq.hl:446，1 变量盒 [1,1]，
5-叶以上聚簇常数核算 `5a + b·2π > 0`；PA21 `bank_ZTGIJCF0` /
`proj_bank_ZTGIJCF0`）。
本波真闭合：spine 常数（`aSpine5 = 0.0560305`、`bSpine5 = −0.0445813`）
+ `Real.pi_lt_d4`（π < 3.1416）夹逼，真余量 ≈3.9e-5。 -/
theorem nliRestZTGIJCF0 : bank_ZTGIJCF0 := by
  intro _d _hl _hh
  have hm : (0.0891626 : ℝ) * Real.pi < 0.0891626 * 3.1416 :=
    mul_lt_mul_of_pos_left Real.pi_lt_d4 (by norm_num)
  unfold aSpine5 bSpine5
  norm_num at hm ⊢
  linarith

/-- rest 61/62：HOL ineq entry `GCKBQEA`（ineq.hl:1352，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_GCKBQEA` / `proj_bank_GCKBQEA`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGCKBQEA : bank_GCKBQEA :=
  Kepler.NliBanks8.nliRestGCKBQEA

/-- rest 62/62：HOL ineq entry `RQWUDDU`（ineq.hl:1332，盒同 rest 61；
PA21 `bank_RQWUDDU` / `proj_bank_RQWUDDU`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestRQWUDDU : bank_RQWUDDU :=
  Kepler.Nli.Rqwuddu.rqwudduClosed

/-- 中层骨架 1d 本体：62 条 rest 叶的显式合取装配（照 PA21
`pack_nonlinear_rest` 逐位对齐，位次 = IdLists 注册序；每枚组件 =
上方具名骨架件，与 PA21 62 枚 `proj_bank_*` 一一对应）。
-- NEEDS: 无独立债务——骨架债仅自上方 59 枚开放组件流入。 -/
theorem nliPackNonlinearRest : pack_nonlinear_rest :=
  ⟨nliRest6096597438b, nliRest6096597438a, nliRest1965189142a,
    nliRest1965189142x34, nliRestJSPEVYT, nliRestQITNPEA4003532128a,
    nliRestIXPOTPA, nliRestTXQTPVC, nliRestQITNPEA3725403817,
    nliRestQITNPEAv24003532128, nliRestPEMKWU, nliRestTEWNSCJ,
    nliRestQITNPEA5400790175b, nliRestQITNPEA5400790175a,
    nliRestQITNPEA3848804089, nliRestQITNPEA5814748276,
    nliRestQITNPEA6206775865, nliRestQITNPEA5653753305,
    nliRestBIXPCGW9455898160, nliRestFWGKMBZ, nliRestFHBVYXZb,
    nliRestFHBVYXZa, nliRestFHBVYXZv2a, nliRestQITNPEA2134082733,
    nliRestQITNPEA1_2_2, nliRestQITNPEA1_2_1, nliRestQITNPEA1_2_0,
    nliRestQITNPEA1_1_2, nliRestQITNPEA1_1_1, nliRestQITNPEA1_1_0,
    nliRestQITNPEA9939613598, nliRestBIXPCGW7274157868a, nliRestBIXPCGWb,
    nliRestBIXPCGW1738910218a2, nliRestBIXPCGW7080972881a2,
    nliRestBIXPCGW6652007036a2, nliRestGLFVCVK4y4subcrit,
    nliRestGLFVCVK4y4supercrit, nliRestGLFVCVK4y4crit,
    nliRestGLFVCVK4a8328676778, nliRestGLFVCVK4, nliRestMKFKQWUhalfwt,
    nliRestMKFKQWU, nliRestZTGIJCF4_1_1_1_1, nliRestZTGIJCF4_1_1_1_0,
    nliRestZTGIJCF4_1_1_0_1, nliRestZTGIJCF4_1_1_0_0,
    nliRestZTGIJCF4_1_0_1_1, nliRestZTGIJCF4_1_0_1_0,
    nliRestZTGIJCF4_1_0_0_1, nliRestZTGIJCF4_1_0_0_0,
    nliRestZTGIJCF4_0_1_1_1, nliRestZTGIJCF4_0_1_1_0,
    nliRestZTGIJCF4_0_1_0_1, nliRestZTGIJCF4_0_1_0_0,
    nliRestZTGIJCF4_0_0_1_1, nliRestZTGIJCF4_0_0_1_0,
    nliRestZTGIJCF4_0_0_0_1, nliRestZTGIJCF4_0_0_0_0, nliRestZTGIJCF0,
    nliRestGCKBQEA, nliRestRQWUDDU⟩

/-! **A11 车道记账（2026-10-08，纯注释块，骨架代码逐字零改动）**：上游 PA21
的 GIANT 已诚实收窄——`pack_nonlinear_rest` 的 def 体从 unknown-Prop
（`:= sorry`，语句本身未定形）换成 62 条显式盒式 `bank_*` 合取（PA21
"bank rest" 节；字面 40 条直录 ineq.hl，行号经 ineqs.json 交叉验证；生成
22 条按 make_F4 / add_QITNPEA1 循环模板参数化；QITNPEA1 模板残段
`// + &m *beta_bump_lb` 按 ineq.hl:855 doc 注记「Removed beta_bump_lb」
转录并登记 registered reconciliation）。效果链（`#print axioms` 实证）：
PA21 侧 `pack_nonlinear_rest` / `pack_nonlinear_non_ox3q1h` / 三枚
`proj_*_bank` / `tsk_hyp` = 标准三公理零 sorryAx；本节 1a-1d 四骨架件的
陈述自此全部 pin 死在显式盒式上。
-- NEEDS（重记账）: ①81 条逐条证书债务不变（1a 七条 + 1b 十条 + 1c 两条
+ 1d 六十二条；GRKIBMP B V2 属 16 条真残余清单）；②在库两案粘合接线：
`bank_QITNPEA3725403817`（内核闭合 2026-09-18）与 `bank_1965189142x34`
（Cases.C1965189142x34）→ §2a 查表（量产波）；③`nliPackNonlinearNonOx3q1h`
（骨架 1）的 sorryAx 仍来自四骨架件的 sorry 体——证书灌装波按件转真。 -/

/-- 中层骨架 1：HOL `pack_nonlinear_non_ox3q1h`（merge_ineq.hl:118-122）分量
本体 = 四切片组骨架件的显式装配（**真推导**，无独立债务；对照 PA21:403-405
def 的四个合取项）。 -/
theorem nliPackNonlinearNonOx3q1h : pack_nonlinear_non_ox3q1h :=
  ⟨nliCell3Bank, nliTskBank, nliGrkBank, nliPackNonlinearRest⟩

/-! #### 分量 2/6 `ox3q1hP25`（230 条 = ineqdata3q1h.hl 46 record × 5 支） -/

/-! **直挂债拆条（direct-split-w1，2026-11-30）——分量 2/6 `nliOx3q1h` 的
230 条 per-id 子债。每条陈述 = `ox3q1hP25`（PA25/Part01.lean:38，DEF-FIX
`b85eaade`）合取支逐字节转录，顺序 = 合取序 = `ox3q1hIds`（IdLists.lean:131-361，
merge_ineq.hl:78-92 record n 主 i 次；`sig` 周期-5 形状校验过）。第 k 支（0 起）
↔ 清单第 k 键 `OXLZLEZ 6346351218 <i=k%5> <n=k//5>`（SPLIT_MAP.tsv 全表）。
接口预留（收尾车道，本车道不证明）：**46 条线性合取**（i=0 支，campaign §1.4
判 `linarith` 零风险、最小余量 1.416e-7）= 本块 `nliOx3q1h_n<k>_i0`（k=0..45）。
证否红线：本块子债 `:= sorry`，禁经任何回落/占位闭合。 -/
set_option maxHeartbeats 2000000 in
mutual
/-- ox3q1hP25 合取支 1/230 ↔ `ox3q1hIds[0]` = "OXLZLEZ 6346351218 0 0". -/
theorem nliOx3q1h_n0_i0 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.01764 + 0.045166 + 0.021777) * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.198777) + (-0.306092) + (-0.259166)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 2/230 ↔ `ox3q1hIds[1]` = "OXLZLEZ 6346351218 1 0". -/
theorem nliOx3q1h_n1_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.113134) > 0) := Kepler.Nli.OxCompact.Oxn1_i0.Main.nliOx3q1h_n1_i0_proof

/-- ox3q1hP25 合取支 3/230 ↔ `ox3q1hIds[2]` = "OXLZLEZ 6346351218 2 0". -/
theorem nliOx3q1h_n2_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i0.Main.nliOx3q1h_n2_i0_proof

/-- ox3q1hP25 合取支 4/230 ↔ `ox3q1hIds[3]` = "OXLZLEZ 6346351218 3 0". -/
theorem nliOx3q1h_n3_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i0.Main.nliOx3q1h_n3_i0_proof

/-- ox3q1hP25 合取支 5/230 ↔ `ox3q1hIds[4]` = "OXLZLEZ 6346351218 4 0". -/
theorem nliOx3q1h_n4_i0 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.259166) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i2 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 6/230 ↔ `ox3q1hIds[5]` = "OXLZLEZ 6346351218 0 1". -/
theorem nliOx3q1h_n0_i1 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129699 + ((-0.060316) + 0.019214 + 0.021887 + 0.019214) * y1 + 2 * (0.002264 + (-0.002264)) * y12 + 2 * ((-0.002264) + 0.002264) * y23 + 2 * (0.002264 + (-0.002264)) * y34 + 2 * ((-0.002264) + 0.002264) * y41 + ((-0.112116) + (-0.203309) + (-0.29619) + (-0.203309)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 7/230 ↔ `ox3q1hIds[6]` = "OXLZLEZ 6346351218 1 1". -/
theorem nliOx3q1h_n1_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.129699 * dihY y1 y2 y3 y4 y5 y6 + (-0.060316) * y1 + 0.002264 * (y2 + y3 + y5 + y6) + (-0.112116) > 0) := Kepler.Nli.OxCompact.Oxn1_i1.Main.nliOx3q1h_n1_i1_proof

/-- ox3q1hP25 合取支 8/230 ↔ `ox3q1hIds[7]` = "OXLZLEZ 6346351218 2 1". -/
theorem nliOx3q1h_n2_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY y1 y2 y3 y4 y5 y6 + 0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i1.Main.nliOx3q1h_n2_i1_proof

/-- ox3q1hP25 合取支 9/230 ↔ `ox3q1hIds[8]` = "OXLZLEZ 6346351218 3 1". -/
theorem nliOx3q1h_n3_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY y1 y2 y3 y4 y5 y6 + 0.021887 * y1 + 0.002264 * (y2 + y3 + y5 + y6) + (-0.29619) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i1.Main.nliOx3q1h_n3_i1_proof

/-- ox3q1hP25 合取支 10/230 ↔ `ox3q1hIds[9]` = "OXLZLEZ 6346351218 4 1". -/
theorem nliOx3q1h_n4_i1 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY y1 y2 y3 y4 y5 y6 + 0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i1 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 11/230 ↔ `ox3q1hIds[10]` = "OXLZLEZ 6346351218 0 2". -/
theorem nliOx3q1h_n0_i2 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.021777 + 0.045166 + 0.01764) * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.259166) + (-0.306092) + (-0.198777)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 12/230 ↔ `ox3q1hIds[11]` = "OXLZLEZ 6346351218 1 2". -/
theorem nliOx3q1h_n1_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.113134) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n1_i0 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 13/230 ↔ `ox3q1hIds[12]` = "OXLZLEZ 6346351218 2 2". -/
theorem nliOx3q1h_n2_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.259166) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i2.Main.nliOx3q1h_n2_i2_proof

/-- ox3q1hP25 合取支 14/230 ↔ `ox3q1hIds[13]` = "OXLZLEZ 6346351218 3 2". -/
theorem nliOx3q1h_n3_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i0 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l
    (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 15/230 ↔ `ox3q1hIds[14]` = "OXLZLEZ 6346351218 4 2". -/
theorem nliOx3q1h_n4_i2 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i0 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 16/230 ↔ `ox3q1hIds[15]` = "OXLZLEZ 6346351218 0 3". -/
theorem nliOx3q1h_n0_i3 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.114872) + (0.133539 + 0.148605 + 0.08743 + 0.148605) * y1 + 2 * ((-0.080919) + 0.080919) * y12 + 2 * (0.080919 + (-0.080919)) * y23 + 2 * ((-0.080919) + 0.080919) * y34 + 2 * (0.080919 + (-0.080919)) * y41 + (0.532524 + (-0.855148) + 0.593722 + (-0.855148)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 17/230 ↔ `ox3q1hIds[16]` = "OXLZLEZ 6346351218 1 3". -/
theorem nliOx3q1h_n1_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.133539 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.532524 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i3.Main.nliOx3q1h_n1_i3_proof

/-- ox3q1hP25 合取支 18/230 ↔ `ox3q1hIds[17]` = "OXLZLEZ 6346351218 2 3". -/
theorem nliOx3q1h_n2_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i3_proof

/-- ox3q1hP25 合取支 19/230 ↔ `ox3q1hIds[18]` = "OXLZLEZ 6346351218 3 3". -/
theorem nliOx3q1h_n3_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.593722 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i3.Main.nliOx3q1h_n3_i3_proof

/-- ox3q1hP25 合取支 20/230 ↔ `ox3q1hIds[19]` = "OXLZLEZ 6346351218 4 3". -/
theorem nliOx3q1h_n4_i3 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i3 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 21/230 ↔ `ox3q1hIds[20]` = "OXLZLEZ 6346351218 0 4". -/
theorem nliOx3q1h_n0_i4 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.072591 + 0.042651 + 0.055356) * y1 + 2 * ((-0.024884) + 0.024884) * y12 + 2 * (0.024884 + (-0.024884)) * y23 + 2 * ((-0.024884) + 0.024884) * y34 + 2 * (0.024884 + (-0.024884)) * y41 + (0.097156 + (-0.464803) + 0.008797 + (-0.458108)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 22/230 ↔ `ox3q1hIds[21]` = "OXLZLEZ 6346351218 1 4". -/
theorem nliOx3q1h_n1_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + (-0.024884) * (y2 + y3 + y5 + y6) + 0.097156 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i4.Main.nliOx3q1h_n1_i4_proof

/-- ox3q1hP25 合取支 23/230 ↔ `ox3q1hIds[22]` = "OXLZLEZ 6346351218 2 4". -/
theorem nliOx3q1h_n2_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.464803) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i4.Main.nliOx3q1h_n2_i4_proof

/-- ox3q1hP25 合取支 24/230 ↔ `ox3q1hIds[23]` = "OXLZLEZ 6346351218 3 4". -/
theorem nliOx3q1h_n3_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.042651 * y1 + (-0.024884) * (y2 + y3 + y5 + y6) + 0.008797 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i4.Main.nliOx3q1h_n3_i4_proof

/-- ox3q1hP25 合取支 25/230 ↔ `ox3q1hIds[24]` = "OXLZLEZ 6346351218 4 4". -/
theorem nliOx3q1h_n4_i4 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.458108) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n4_i4_proof

/-- ox3q1hP25 合取支 26/230 ↔ `ox3q1hIds[25]` = "OXLZLEZ 6346351218 0 5". -/
theorem nliOx3q1h_n0_i5 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.029778) + 0.072591 + 0.055356 + 0.072591) * y1 + 2 * ((-0.027449) + 0.027449) * y12 + 2 * (0.027449 + (-0.027449)) * y23 + 2 * ((-0.027449) + 0.027449) * y34 + 2 * (0.027449 + (-0.027449)) * y41 + (0.170713 + (-0.485323) + (-0.039438) + (-0.485323)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 27/230 ↔ `ox3q1hIds[26]` = "OXLZLEZ 6346351218 1 5". -/
theorem nliOx3q1h_n1_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.029778) * y1 + (-0.027449) * (y2 + y3 + y5 + y6) + 0.170713 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i5.Main.nliOx3q1h_n1_i5_proof

/-- ox3q1hP25 合取支 28/230 ↔ `ox3q1hIds[27]` = "OXLZLEZ 6346351218 2 5". -/
theorem nliOx3q1h_n2_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i4 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 29/230 ↔ `ox3q1hIds[28]` = "OXLZLEZ 6346351218 3 5". -/
theorem nliOx3q1h_n3_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + (-0.027449) * (y2 + y3 + y5 + y6) + (-0.039438) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i5.Main.nliOx3q1h_n3_i5_proof

/-- ox3q1hP25 合取支 30/230 ↔ `ox3q1hIds[29]` = "OXLZLEZ 6346351218 4 5". -/
theorem nliOx3q1h_n4_i5 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i5 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 31/230 ↔ `ox3q1hIds[30]` = "OXLZLEZ 6346351218 0 6". -/
theorem nliOx3q1h_n0_i6 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.055356 + 0.072591 + 0.037947) * y1 + 2 * (0.025458 + (-0.025458)) * y12 + 2 * ((-0.025458) + 0.025458) * y23 + 2 * (0.025458 + (-0.025458)) * y34 + 2 * ((-0.025458) + 0.025458) * y41 + ((-0.30558) + (-0.055371) + (-0.469389) + 0.025236) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 32/230 ↔ `ox3q1hIds[31]` = "OXLZLEZ 6346351218 1 6". -/
theorem nliOx3q1h_n1_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + 0.025458 * (y2 + y3 + y5 + y6) + (-0.30558) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i6.Main.nliOx3q1h_n1_i6_proof

/-- ox3q1hP25 合取支 33/230 ↔ `ox3q1hIds[32]` = "OXLZLEZ 6346351218 2 6". -/
theorem nliOx3q1h_n2_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.055356 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) + (-0.055371) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i6.Main.nliOx3q1h_n2_i6_proof

/-- ox3q1hP25 合取支 34/230 ↔ `ox3q1hIds[33]` = "OXLZLEZ 6346351218 3 6". -/
theorem nliOx3q1h_n3_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.072591 * y1 + 0.025458 * (y2 + y3 + y5 + y6) + (-0.469389) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i4 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 35/230 ↔ `ox3q1hIds[34]` = "OXLZLEZ 6346351218 4 6". -/
theorem nliOx3q1h_n4_i6 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.037947 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) + 0.025236 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn4_i6.Main.nliOx3q1h_n4_i6_proof

/-- ox3q1hP25 合取支 36/230 ↔ `ox3q1hIds[35]` = "OXLZLEZ 6346351218 0 7". -/
theorem nliOx3q1h_n0_i7 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.114872) + (0.116669 + 0.08743 + 0.148605 + 0.08743) * y1 + 2 * (0.080919 + (-0.080919)) * y12 + 2 * ((-0.080919) + 0.080919) * y23 + 2 * (0.080919 + (-0.080919)) * y34 + 2 * ((-0.080919) + 0.080919) * y41 + ((-0.7251449999999999) + 0.595546 + (-0.853324) + 0.595546) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 37/230 ↔ `ox3q1hIds[36]` = "OXLZLEZ 6346351218 1 7". -/
theorem nliOx3q1h_n1_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.116669 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.7251449999999999) > 0) := Kepler.Text.Oxn1_i7.Main.nliOx3q1h_n1_i7_proof

/-- ox3q1hP25 合取支 38/230 ↔ `ox3q1hIds[37]` = "OXLZLEZ 6346351218 2 7". -/
theorem nliOx3q1h_n2_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n3_i3 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 39/230 ↔ `ox3q1hIds[38]` = "OXLZLEZ 6346351218 3 7". -/
theorem nliOx3q1h_n3_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.853324) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i3 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 40/230 ↔ `ox3q1hIds[39]` = "OXLZLEZ 6346351218 4 7". -/
theorem nliOx3q1h_n4_i7 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i7 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 41/230 ↔ `ox3q1hIds[40]` = "OXLZLEZ 6346351218 0 8". -/
theorem nliOx3q1h_n0_i8 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.09152) + 0.347659 + (-0.105208) + (-0.150931)) * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-1.030425) + 0.072849 + 0.176057) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 42/230 ↔ `ox3q1hIds[41]` = "OXLZLEZ 6346351218 1 8". -/
theorem nliOx3q1h_n1_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.034749) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n1_i10 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 43/230 ↔ `ox3q1hIds[42]` = "OXLZLEZ 6346351218 2 8". -/
theorem nliOx3q1h_n2_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.347659 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-1.030425) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i8.Main.nliOx3q1h_n2_i8_proof

/-- ox3q1hP25 合取支 44/230 ↔ `ox3q1hIds[43]` = "OXLZLEZ 6346351218 3 8". -/
theorem nliOx3q1h_n3_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i8.Main.nliOx3q1h_n3_i8_proof

/-- ox3q1hP25 合取支 45/230 ↔ `ox3q1hIds[44]` = "OXLZLEZ 6346351218 4 8". -/
theorem nliOx3q1h_n4_i8 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.150931) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.176057 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn4_i8.Main.nliOx3q1h_n4_i8_proof

/-- ox3q1hP25 合取支 46/230 ↔ `ox3q1hIds[45]` = "OXLZLEZ 6346351218 0 9". -/
theorem nliOx3q1h_n0_i9 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + (0.340765 + (-0.094917) + (-0.150931) + (-0.094917)) * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-1.124108) + 0.084866 + 0.138108 + 0.084866) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 47/230 ↔ `ox3q1hIds[46]` = "OXLZLEZ 6346351218 1 9". -/
theorem nliOx3q1h_n1_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.340765 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-1.124108) > 0) := Kepler.Nli.OxCompact.Oxn1_i9.Main.nliOx3q1h_n1_i9_proof

/-- ox3q1hP25 合取支 48/230 ↔ `ox3q1hIds[47]` = "OXLZLEZ 6346351218 2 9". -/
theorem nliOx3q1h_n2_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i9.Main.nliOx3q1h_n2_i9_proof

/-- ox3q1hP25 合取支 49/230 ↔ `ox3q1hIds[48]` = "OXLZLEZ 6346351218 3 9". -/
theorem nliOx3q1h_n3_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.150931) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.138108 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n4_i8 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 50/230 ↔ `ox3q1hIds[49]` = "OXLZLEZ 6346351218 4 9". -/
theorem nliOx3q1h_n4_i9 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n4_i10 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 51/230 ↔ `ox3q1hIds[50]` = "OXLZLEZ 6346351218 0 10". -/
theorem nliOx3q1h_n0_i10 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.129913 + ((-0.09152) + 0.291645 + (-0.105208) + (-0.094917)) * y1 + 2 * (0.002372 + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 + 2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-0.939234) + 0.072849 + 0.084866) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 52/230 ↔ `ox3q1hIds[51]` = "OXLZLEZ 6346351218 1 10". -/
theorem nliOx3q1h_n1_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.034749) > 0) := Kepler.Nli.OxCompact.Oxn1_i10.Main.nliOx3q1h_n1_i10_proof

/-- ox3q1hP25 合取支 53/230 ↔ `ox3q1hIds[52]` = "OXLZLEZ 6346351218 2 10". -/
theorem nliOx3q1h_n2_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.291645 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.939234) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i10.Main.nliOx3q1h_n2_i10_proof

/-- ox3q1hP25 合取支 54/230 ↔ `ox3q1hIds[53]` = "OXLZLEZ 6346351218 3 10". -/
theorem nliOx3q1h_n3_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i8 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l
    (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 55/230 ↔ `ox3q1hIds[54]` = "OXLZLEZ 6346351218 4 10". -/
theorem nliOx3q1h_n4_i10 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i9 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 56/230 ↔ `ox3q1hIds[55]` = "OXLZLEZ 6346351218 0 11". -/
theorem nliOx3q1h_n0_i11 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + (0.290371 + (-0.070878) + (-0.097658) + (-0.121835)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 * (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-1.026581) + 0.033394 + 0.050047 + 0.13571) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 57/230 ↔ `ox3q1hIds[56]` = "OXLZLEZ 6346351218 1 11". -/
theorem nliOx3q1h_n1_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.290371 * y1 + 0.003287 * (y2 + y3 + y5 + y6) + (-1.026581) > 0) := Kepler.Nli.OxCompact.Oxn1_i11.Main.nliOx3q1h_n1_i11_proof

/-- ox3q1hP25 合取支 58/230 ↔ `ox3q1hIds[57]` = "OXLZLEZ 6346351218 2 11". -/
theorem nliOx3q1h_n2_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i11.Main.nliOx3q1h_n2_i11_proof

/-- ox3q1hP25 合取支 59/230 ↔ `ox3q1hIds[58]` = "OXLZLEZ 6346351218 3 11". -/
theorem nliOx3q1h_n3_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i11.Main.nliOx3q1h_n3_i11_proof

/-- ox3q1hP25 合取支 60/230 ↔ `ox3q1hIds[59]` = "OXLZLEZ 6346351218 4 11". -/
theorem nliOx3q1h_n4_i11 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.13571 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n4_i11_proof

/-- ox3q1hP25 合取支 61/230 ↔ `ox3q1hIds[60]` = "OXLZLEZ 6346351218 0 12". -/
theorem nliOx3q1h_n0_i12 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + (0.263591 + (-0.070878) + (-0.121835) + (-0.070878)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 * (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.957343) + 0.033394 + 0.083125 + 0.033394) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 62/230 ↔ `ox3q1hIds[61]` = "OXLZLEZ 6346351218 1 12". -/
theorem nliOx3q1h_n1_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.263591 * y1 + 0.003287 * (y2 + y3 + y5 + y6) + (-0.957343) > 0) := Kepler.Nli.OxCompact.Oxn1_i12.Main.nliOx3q1h_n1_i12_proof

/-- ox3q1hP25 合取支 63/230 ↔ `ox3q1hIds[62]` = "OXLZLEZ 6346351218 2 12". -/
theorem nliOx3q1h_n2_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i11 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 64/230 ↔ `ox3q1hIds[63]` = "OXLZLEZ 6346351218 3 12". -/
theorem nliOx3q1h_n3_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.083125 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n4_i11 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 65/230 ↔ `ox3q1hIds[64]` = "OXLZLEZ 6346351218 4 12". -/
theorem nliOx3q1h_n4_i12 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i11 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 66/230 ↔ `ox3q1hIds[65]` = "OXLZLEZ 6346351218 0 13". -/
theorem nliOx3q1h_n0_i13 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.128506 + ((-0.066254) + 0.234791 + (-0.097658) + (-0.070878)) * y1 + 2 * (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 * (0.003287 + (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.104563) + (-0.786309) + 0.050047 + 0.033394) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 67/230 ↔ `ox3q1hIds[66]` = "OXLZLEZ 6346351218 1 13". -/
theorem nliOx3q1h_n1_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.066254) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + (-0.104563) > 0) := Kepler.Nli.OxCompact.Oxn1_i13.Main.nliOx3q1h_n1_i13_proof

/-- ox3q1hP25 合取支 68/230 ↔ `ox3q1hIds[67]` = "OXLZLEZ 6346351218 2 13". -/
theorem nliOx3q1h_n2_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.234791 * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + (-0.786309) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i13_proof

/-- ox3q1hP25 合取支 69/230 ↔ `ox3q1hIds[68]` = "OXLZLEZ 6346351218 3 13". -/
theorem nliOx3q1h_n3_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i11 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l
    (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 70/230 ↔ `ox3q1hIds[69]` = "OXLZLEZ 6346351218 4 13". -/
theorem nliOx3q1h_n4_i13 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n4_i12 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 71/230 ↔ `ox3q1hIds[70]` = "OXLZLEZ 6346351218 0 14". -/
theorem nliOx3q1h_n0_i14 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.127166 + ((-0.07331) + 0.23984 + (-0.096981) + (-0.069548)) * y1 + 2 * (0.003788 + (-0.003788)) * y12 + 2 * ((-0.003788) + 0.003788) * y23 + 2 * (0.003788 + (-0.003788)) * y34 + 2 * ((-0.003788) + 0.003788) * y41 + ((-0.105909) + (-0.767737) + 0.04248 + 0.032155) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 72/230 ↔ `ox3q1hIds[71]` = "OXLZLEZ 6346351218 1 14". -/
theorem nliOx3q1h_n1_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.07331) * y1 + 0.003788 * (y2 + y3 + y5 + y6) + (-0.105909) > 0) := Kepler.Nli.OxCompact.Oxn1_i14.Main.nliOx3q1h_n1_i14_proof

/-- ox3q1hP25 合取支 73/230 ↔ `ox3q1hIds[72]` = "OXLZLEZ 6346351218 2 14". -/
theorem nliOx3q1h_n2_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.127166 * dihY y1 y2 y3 y4 y5 y6 + 0.23984 * y1 + (-0.003788) * (y2 + y3 + y5 + y6) + (-0.767737) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i14.Main.nliOx3q1h_n2_i14_proof

/-- ox3q1hP25 合取支 74/230 ↔ `ox3q1hIds[73]` = "OXLZLEZ 6346351218 3 14". -/
theorem nliOx3q1h_n3_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.096981) * y1 + 0.003788 * (y2 + y3 + y5 + y6) + 0.04248 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i14.Main.nliOx3q1h_n3_i14_proof

/-- ox3q1hP25 合取支 75/230 ↔ `ox3q1hIds[74]` = "OXLZLEZ 6346351218 4 14". -/
theorem nliOx3q1h_n4_i14 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.069548) * y1 + (-0.003788) * (y2 + y3 + y5 + y6) + 0.032155 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn4_i14.Main.nliOx3q1h_n4_i14_proof

/-- ox3q1hP25 合取支 76/230 ↔ `ox3q1hIds[75]` = "OXLZLEZ 6346351218 0 15". -/
theorem nliOx3q1h_n0_i15 : (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.126777 + ((-0.053069) + 0.196466 + (-0.093532) + (-0.049865)) * y1 + 2 * (0.003525 + (-0.003525)) * y12 + 2 * ((-0.003525) + 0.003525) * y23 + 2 * (0.003525 + (-0.003525)) * y34 + 2 * ((-0.003525) + 0.003525) * y41 + ((-0.142652) + (-0.667227) + 0.035622 + (-0.022307)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 77/230 ↔ `ox3q1hIds[76]` = "OXLZLEZ 6346351218 1 15". -/
theorem nliOx3q1h_n1_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.053069) * y1 + 0.003525 * (y2 + y3 + y5 + y6) + (-0.142652) > 0) := Kepler.Nli.OxCompact.Oxn1_i15.Main.nliOx3q1h_n1_i15_proof

/-- ox3q1hP25 合取支 78/230 ↔ `ox3q1hIds[77]` = "OXLZLEZ 6346351218 2 15". -/
theorem nliOx3q1h_n2_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + 0.196466 * y1 + (-0.003525) * (y2 + y3 + y5 + y6) + (-0.667227) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i15_proof

/-- ox3q1hP25 合取支 79/230 ↔ `ox3q1hIds[78]` = "OXLZLEZ 6346351218 3 15". -/
theorem nliOx3q1h_n3_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.093532) * y1 + 0.003525 * (y2 + y3 + y5 + y6) + 0.035622 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i15_proof

/-- ox3q1hP25 合取支 80/230 ↔ `ox3q1hIds[79]` = "OXLZLEZ 6346351218 4 15". -/
theorem nliOx3q1h_n4_i15 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.049865) * y1 + (-0.003525) * (y2 + y3 + y5 + y6) + (-0.022307) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n4_i15_proof

/-- ox3q1hP25 合取支 81/230 ↔ `ox3q1hIds[80]` = "OXLZLEZ 6346351218 0 16". -/
theorem nliOx3q1h_n0_i16 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.014413) + (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530637) + 0.594377 + (-0.377571) + 0.608509) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 82/230 ↔ `ox3q1hIds[81]` = "OXLZLEZ 6346351218 1 16". -/
theorem nliOx3q1h_n1_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i16_proof

/-- ox3q1hP25 合取支 83/230 ↔ `ox3q1hIds[82]` = "OXLZLEZ 6346351218 2 16". -/
theorem nliOx3q1h_n2_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.594377 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i16_proof

/-- ox3q1hP25 合取支 84/230 ↔ `ox3q1hIds[83]` = "OXLZLEZ 6346351218 3 16". -/
theorem nliOx3q1h_n3_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.377571) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i16 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 85/230 ↔ `ox3q1hIds[84]` = "OXLZLEZ 6346351218 4 16". -/
theorem nliOx3q1h_n4_i16 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i18 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 86/230 ↔ `ox3q1hIds[85]` = "OXLZLEZ 6346351218 0 17". -/
theorem nliOx3q1h_n0_i17 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.02241) + (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530636) + 0.594377 + (-0.36344) + 0.594377) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 87/230 ↔ `ox3q1hIds[86]` = "OXLZLEZ 6346351218 1 17". -/
theorem nliOx3q1h_n1_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530636) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i17_proof

/-- ox3q1hP25 合取支 88/230 ↔ `ox3q1hIds[87]` = "OXLZLEZ 6346351218 2 17". -/
theorem nliOx3q1h_n2_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.594377 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i16 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 89/230 ↔ `ox3q1hIds[88]` = "OXLZLEZ 6346351218 3 17". -/
theorem nliOx3q1h_n3_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.36344) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i42 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 90/230 ↔ `ox3q1hIds[89]` = "OXLZLEZ 6346351218 4 17". -/
theorem nliOx3q1h_n4_i17 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.594377 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i42 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 91/230 ↔ `ox3q1hIds[90]` = "OXLZLEZ 6346351218 0 18". -/
theorem nliOx3q1h_n0_i18 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) + (-0.014413) + (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530637) + 0.608509 + (-0.377571) + 0.594377) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 92/230 ↔ `ox3q1hIds[91]` = "OXLZLEZ 6346351218 1 18". -/
theorem nliOx3q1h_n1_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n1_i16 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 93/230 ↔ `ox3q1hIds[92]` = "OXLZLEZ 6346351218 2 18". -/
theorem nliOx3q1h_n2_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i18_proof

/-- ox3q1hP25 合取支 94/230 ↔ `ox3q1hIds[93]` = "OXLZLEZ 6346351218 3 18". -/
theorem nliOx3q1h_n3_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.377571) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i16 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l
    (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 95/230 ↔ `ox3q1hIds[94]` = "OXLZLEZ 6346351218 4 18". -/
theorem nliOx3q1h_n4_i18 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.594377 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i42 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 96/230 ↔ `ox3q1hIds[95]` = "OXLZLEZ 6346351218 0 19". -/
theorem nliOx3q1h_n0_i19 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064 + (-0.016688) + (-0.016688) + (-0.016688)) * y1 + 2 * ((-0.057593) + 0.057593) * y12 + 2 * (0.057593 + (-0.057593)) * y23 + 2 * ((-0.057593) + (-0.057593)) * y34 + 2 * ((-0.057593) + (-0.057593)) * y41 + (0.397884 + (-0.362427) + 0.559062 + 0.559062) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 97/230 ↔ `ox3q1hIds[96]` = "OXLZLEZ 6346351218 1 19". -/
theorem nliOx3q1h_n1_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + 0.050064 * y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.397884 > 0) := Kepler.Nli.OxCompact.Oxn1_i19.Main.nliOx3q1h_n1_i19_proof

/-- ox3q1hP25 合取支 98/230 ↔ `ox3q1hIds[97]` = "OXLZLEZ 6346351218 2 19". -/
theorem nliOx3q1h_n2_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + 0.057593 * (y2 + y3 + y5 + y6) + (-0.362427) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i19_proof

/-- ox3q1hP25 合取支 99/230 ↔ `ox3q1hIds[98]` = "OXLZLEZ 6346351218 3 19". -/
theorem nliOx3q1h_n3_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i43 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 100/230 ↔ `ox3q1hIds[99]` = "OXLZLEZ 6346351218 4 19". -/
theorem nliOx3q1h_n4_i19 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i43 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 101/230 ↔ `ox3q1hIds[100]` = "OXLZLEZ 6346351218 0 20". -/
theorem nliOx3q1h_n0_i20 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.049823) + (0.047052 + (-0.015684) + (-0.015684) + (-0.015684)) * y1 + 2 * ((-0.061687) + 0.061687) * y12 + 2 * (0.061687 + (-0.061687)) * y23 + 2 * ((-0.061687) + 0.061687) * y34 + 2 * (0.061687 + (-0.061687)) * y41 + (0.463622 + (-0.379191) + 0.607807 + (-0.379191)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 102/230 ↔ `ox3q1hIds[101]` = "OXLZLEZ 6346351218 1 20". -/
theorem nliOx3q1h_n1_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (3 * h0 / 2 + 1 * hplus / 2) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + 0.047052 * y1 + (-0.061687) * (y2 + y3 + y5 + y6) + 0.463622 > 0) := Kepler.Nli.OxCompact.Oxn1_i20.Main.nliOx3q1h_n1_i20_proof

/-- ox3q1hP25 合取支 103/230 ↔ `ox3q1hIds[102]` = "OXLZLEZ 6346351218 2 20". -/
theorem nliOx3q1h_n2_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 + y3 + y5 + y6) + (-0.379191) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i20_proof

/-- ox3q1hP25 合取支 104/230 ↔ `ox3q1hIds[103]` = "OXLZLEZ 6346351218 3 20". -/
theorem nliOx3q1h_n3_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + (-0.061687) * (y2 + y3 + y5 + y6) + 0.607807 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i20_proof

/-- ox3q1hP25 合取支 105/230 ↔ `ox3q1hIds[104]` = "OXLZLEZ 6346351218 4 20". -/
theorem nliOx3q1h_n4_i20 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 + y3 + y5 + y6) + (-0.379191) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i20 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 106/230 ↔ `ox3q1hIds[105]` = "OXLZLEZ 6346351218 0 21". -/
theorem nliOx3q1h_n0_i21 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.053582) + (0.049452 + (-0.013853) + (-0.020791) + (-0.013853)) * y1 + 2 * ((-0.06302) + 0.06302) * y12 + 2 * (0.06302 + (-0.06302)) * y23 + 2 * ((-0.06302) + (-0.062897)) * y34 + 2 * ((-0.062897) + (-0.06302)) * y41 + (0.475514 + (-0.389234) + 0.637132 + 0.618101) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 107/230 ↔ `ox3q1hIds[106]` = "OXLZLEZ 6346351218 1 21". -/
theorem nliOx3q1h_n1_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + 0.049452 * y1 + (-0.06302) * (y2 + y3 + y5 + y6) + 0.475514 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i21_proof

/-- ox3q1hP25 合取支 108/230 ↔ `ox3q1hIds[107]` = "OXLZLEZ 6346351218 2 21". -/
theorem nliOx3q1h_n2_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + 0.06302 * (y2 + y3 + y5 + y6) + (-0.389234) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n4_i21 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 109/230 ↔ `ox3q1hIds[108]` = "OXLZLEZ 6346351218 3 21". -/
theorem nliOx3q1h_n3_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.020791) * y1 + (-0.06302) * (y2 + y3 + y5 + y6) + 0.637132 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i21_proof

/-- ox3q1hP25 合取支 110/230 ↔ `ox3q1hIds[109]` = "OXLZLEZ 6346351218 4 21". -/
theorem nliOx3q1h_n4_i21 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + (-0.062897) * (y2 + y3 + y5 + y6) + 0.618101 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n4_i21_proof

/-- ox3q1hP25 合取支 111/230 ↔ `ox3q1hIds[110]` = "OXLZLEZ 6346351218 0 22". -/
theorem nliOx3q1h_n0_i22 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.079693 + (-0.021495) + (-0.021495) + (-0.036704)) * y1 + 2 * (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 * (0.066241 + (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.605497) + 0.685308 + (-0.374549) + 0.715304) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 112/230 ↔ `ox3q1hIds[111]` = "OXLZLEZ 6346351218 1 22". -/
theorem nliOx3q1h_n1_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.079693 * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.605497) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i22_proof

/-- ox3q1hP25 合取支 113/230 ↔ `ox3q1hIds[112]` = "OXLZLEZ 6346351218 2 22". -/
theorem nliOx3q1h_n2_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i22.Main.nliOx3q1h_n2_i22_proof

/-- ox3q1hP25 合取支 114/230 ↔ `ox3q1hIds[113]` = "OXLZLEZ 6346351218 3 22". -/
theorem nliOx3q1h_n3_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.374549) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i22_proof

/-- ox3q1hP25 合取支 115/230 ↔ `ox3q1hIds[114]` = "OXLZLEZ 6346351218 4 22". -/
theorem nliOx3q1h_n4_i22 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.036704) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.715304 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n4_i22_proof

/-- ox3q1hP25 合取支 116/230 ↔ `ox3q1hIds[115]` = "OXLZLEZ 6346351218 0 23". -/
theorem nliOx3q1h_n0_i23 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.028887 + (-0.021495) + 0.014102 + (-0.021495)) * y1 + 2 * (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 * (0.066241 + (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.477466) + 0.685308 + (-0.472584) + 0.685308) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 117/230 ↔ `ox3q1hIds[116]` = "OXLZLEZ 6346351218 1 23". -/
theorem nliOx3q1h_n1_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.477466) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i23_proof

/-- ox3q1hP25 合取支 118/230 ↔ `ox3q1hIds[117]` = "OXLZLEZ 6346351218 2 23". -/
theorem nliOx3q1h_n2_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i22 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 119/230 ↔ `ox3q1hIds[118]` = "OXLZLEZ 6346351218 3 23". -/
theorem nliOx3q1h_n3_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.472584) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i24 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 120/230 ↔ `ox3q1hIds[119]` = "OXLZLEZ 6346351218 4 23". -/
theorem nliOx3q1h_n4_i23 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i24 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 121/230 ↔ `ox3q1hIds[120]` = "OXLZLEZ 6346351218 0 24". -/
theorem nliOx3q1h_n0_i24 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.066935) + (0.028887 + 0.014102 + (-0.021495) + (-0.021495)) * y1 + 2 * ((-0.066241) + 0.066241) * y12 + 2 * (0.066241 + (-0.066241)) * y23 + 2 * ((-0.066241) + 0.066241) * y34 + 2 * (0.066241 + (-0.066241)) * y41 + (0.582391 + (-0.472584) + 0.685308 + (-0.374549)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 122/230 ↔ `ox3q1hIds[121]` = "OXLZLEZ 6346351218 1 24". -/
theorem nliOx3q1h_n1_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.582391 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i24.Main.nliOx3q1h_n1_i24_proof

/-- ox3q1hP25 合取支 123/230 ↔ `ox3q1hIds[122]` = "OXLZLEZ 6346351218 2 24". -/
theorem nliOx3q1h_n2_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.472584) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i24_proof

/-- ox3q1hP25 合取支 124/230 ↔ `ox3q1hIds[123]` = "OXLZLEZ 6346351218 3 24". -/
theorem nliOx3q1h_n3_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i22 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 125/230 ↔ `ox3q1hIds[124]` = "OXLZLEZ 6346351218 4 24". -/
theorem nliOx3q1h_n4_i24 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.374549) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i22 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 126/230 ↔ `ox3q1hIds[125]` = "OXLZLEZ 6346351218 0 25". -/
theorem nliOx3q1h_n0_i25 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.070081) + (0.043025 + (-0.014342) + (-0.014342) + (-0.014342)) * y1 + 2 * (0.06775 + (-0.06775)) * y12 + 2 * ((-0.06775) + 0.06775) * y23 + 2 * (0.06775 + (-0.06775)) * y34 + 2 * ((-0.06775) + 0.06775) * y41 + ((-0.520998) + 0.681778 + (-0.402228) + 0.681778) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 127/230 ↔ `ox3q1hIds[126]` = "OXLZLEZ 6346351218 1 25". -/
theorem nliOx3q1h_n1_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + 0.043025 * y1 + 0.06775 * (y2 + y3 + y5 + y6) + (-0.520998) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i25_proof

/-- ox3q1hP25 合取支 128/230 ↔ `ox3q1hIds[127]` = "OXLZLEZ 6346351218 2 25". -/
theorem nliOx3q1h_n2_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 + y5 + y6) + 0.681778 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i25_proof

/-- ox3q1hP25 合取支 129/230 ↔ `ox3q1hIds[128]` = "OXLZLEZ 6346351218 3 25". -/
theorem nliOx3q1h_n3_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + 0.06775 * (y2 + y3 + y5 + y6) + (-0.402228) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i25_proof

/-- ox3q1hP25 合取支 130/230 ↔ `ox3q1hIds[129]` = "OXLZLEZ 6346351218 4 25". -/
theorem nliOx3q1h_n4_i25 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 + y5 + y6) + 0.681778 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i25 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 131/230 ↔ `ox3q1hIds[130]` = "OXLZLEZ 6346351218 0 26". -/
theorem nliOx3q1h_n0_i26 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.079355 + (-0.023711) + (-0.023711) + (-0.031932)) * y1 + 2 * (0.068595 + (-0.068595)) * y12 + 2 * ((-0.068595) + 0.068595) * y23 + 2 * (0.068595 + (-0.068595)) * y34 + 2 * ((-0.068595) + 0.068595) * y41 + ((-0.608613) + 0.719631 + (-0.37789) + 0.735738) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 132/230 ↔ `ox3q1hIds[131]` = "OXLZLEZ 6346351218 1 26". -/
theorem nliOx3q1h_n1_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.079355 * y1 + 0.068595 * (y2 + y3 + y5 + y6) + (-0.608613) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i26_proof

/-- ox3q1hP25 合取支 133/230 ↔ `ox3q1hIds[132]` = "OXLZLEZ 6346351218 2 26". -/
theorem nliOx3q1h_n2_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 + y6) + 0.719631 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i26_proof

/-- ox3q1hP25 合取支 134/230 ↔ `ox3q1hIds[133]` = "OXLZLEZ 6346351218 3 26". -/
theorem nliOx3q1h_n3_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.068595 * (y2 + y3 + y5 + y6) + (-0.37789) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i26_proof

/-- ox3q1hP25 合取支 135/230 ↔ `ox3q1hIds[134]` = "OXLZLEZ 6346351218 4 26". -/
theorem nliOx3q1h_n4_i26 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 + (-0.068595) * (y2 + y3 + y5 + y6) + 0.735738 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n3_i27 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 136/230 ↔ `ox3q1hIds[135]` = "OXLZLEZ 6346351218 0 27". -/
theorem nliOx3q1h_n0_i27 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.023711) + (-0.031932) + 0.035942) * y1 + 2 * ((-0.081204) + 0.081204) * y12 + 2 * (0.081204 + (-0.081204)) * y23 + 2 * ((-0.081204) + 0.081204) * y34 + 2 * (0.081204 + (-0.081204)) * y41 + (0.740105 + (-0.47876) + 0.836608 + (-0.629086)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 137/230 ↔ `ox3q1hIds[136]` = "OXLZLEZ 6346351218 1 27". -/
theorem nliOx3q1h_n1_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 * y1 + (-0.081204) * (y2 + y3 + y5 + y6) + 0.740105 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i27_proof

/-- ox3q1hP25 合取支 138/230 ↔ `ox3q1hIds[137]` = "OXLZLEZ 6346351218 2 27". -/
theorem nliOx3q1h_n2_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.081204 * (y2 + y3 + y5 + y6) + (-0.47876) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i26 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 139/230 ↔ `ox3q1hIds[138]` = "OXLZLEZ 6346351218 3 27". -/
theorem nliOx3q1h_n3_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 + (-0.081204) * (y2 + y3 + y5 + y6) + 0.836608 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i27_proof

/-- ox3q1hP25 合取支 140/230 ↔ `ox3q1hIds[139]` = "OXLZLEZ 6346351218 4 27". -/
theorem nliOx3q1h_n4_i27 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.081204 * (y2 + y3 + y5 + y6) + (-0.629086) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n4_i28 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 141/230 ↔ `ox3q1hIds[140]` = "OXLZLEZ 6346351218 0 28". -/
theorem nliOx3q1h_n0_i28 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.031932) + (-0.023711) + 0.035942) * y1 + 2 * ((-0.068595) + 0.068595) * y12 + 2 * (0.068595 + (-0.068595)) * y23 + 2 * ((-0.068595) + 0.068595) * y34 + 2 * (0.068595 + (-0.068595)) * y41 + (0.639237 + (-0.361784) + 0.719631 + (-0.528217)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 142/230 ↔ `ox3q1hIds[141]` = "OXLZLEZ 6346351218 1 28". -/
theorem nliOx3q1h_n1_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 * y1 + (-0.068595) * (y2 + y3 + y5 + y6) + 0.639237 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i28_proof

/-- ox3q1hP25 合取支 143/230 ↔ `ox3q1hIds[142]` = "OXLZLEZ 6346351218 2 28". -/
theorem nliOx3q1h_n2_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 + 0.068595 * (y2 + y3 + y5 + y6) + (-0.361784) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n3_i27 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 144/230 ↔ `ox3q1hIds[143]` = "OXLZLEZ 6346351218 3 28". -/
theorem nliOx3q1h_n3_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 + y6) + 0.719631 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i26 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 145/230 ↔ `ox3q1hIds[144]` = "OXLZLEZ 6346351218 4 28". -/
theorem nliOx3q1h_n4_i28 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.068595 * (y2 + y3 + y5 + y6) + (-0.528217) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n4_i28_proof

/-- ox3q1hP25 合取支 146/230 ↔ `ox3q1hIds[145]` = "OXLZLEZ 6346351218 0 29". -/
theorem nliOx3q1h_n0_i29 : (∀ y1 y12 y23 y34 y41 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.090009) + (0.04151 + (-0.013837) + (-0.013837) + (-0.013837)) * y1 + 2 * (0.073665 + (-0.073665)) * y12 + 2 * ((-0.073665) + 0.073665) * y23 + 2 * (0.073665 + (-0.073665)) * y34 + 2 * ((-0.073665) + 0.073665) * y41 + ((-0.523458) + 0.755879 + (-0.422755) + 0.755879) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 147/230 ↔ `ox3q1hIds[146]` = "OXLZLEZ 6346351218 1 29". -/
theorem nliOx3q1h_n1_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 / 2 + 3 * hplus / 2) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + 0.04151 * y1 + 0.073665 * (y2 + y3 + y5 + y6) + (-0.523458) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i29_proof

/-- ox3q1hP25 合取支 148/230 ↔ `ox3q1hIds[147]` = "OXLZLEZ 6346351218 2 29". -/
theorem nliOx3q1h_n2_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 + (-0.073665) * (y2 + y3 + y5 + y6) + 0.755879 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i29_proof

/-- ox3q1hP25 合取支 149/230 ↔ `ox3q1hIds[148]` = "OXLZLEZ 6346351218 3 29". -/
theorem nliOx3q1h_n3_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 + 0.073665 * (y2 + y3 + y5 + y6) + (-0.422755) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i29 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 150/230 ↔ `ox3q1hIds[149]` = "OXLZLEZ 6346351218 4 29". -/
theorem nliOx3q1h_n4_i29 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 + (-0.073665) * (y2 + y3 + y5 + y6) + 0.755879 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i29 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 151/230 ↔ `ox3q1hIds[150]` = "OXLZLEZ 6346351218 0 30". -/
theorem nliOx3q1h_n0_i30 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.17025) + (0.094709 + (-0.021455) + 0.009749 + (-0.021455)) * y1 + 2 * (0.098535 + (-0.098535)) * y12 + 2 * ((-0.098535) + 0.098535) * y23 + 2 * (0.098535 + (-0.098535)) * y34 + 2 * ((-0.098535) + 0.098535) * y41 + ((-0.692034) + 1.087114 + (-0.568591) + 1.087114) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 152/230 ↔ `ox3q1hIds[151]` = "OXLZLEZ 6346351218 1 30". -/
theorem nliOx3q1h_n1_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 / 2 + 3 * hplus / 2) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.094709 * y1 + 0.098535 * (y2 + y3 + y5 + y6) + (-0.692034) > 0) := Kepler.Text.OxN1I30Full.nliOx3q1h_n1_i30_proof

/-- ox3q1hP25 合取支 153/230 ↔ `ox3q1hIds[152]` = "OXLZLEZ 6346351218 2 30". -/
theorem nliOx3q1h_n2_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 + y6) + 1.087114 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i30_proof

/-- ox3q1hP25 合取支 154/230 ↔ `ox3q1hIds[153]` = "OXLZLEZ 6346351218 3 30". -/
theorem nliOx3q1h_n3_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.009749 * y1 + 0.098535 * (y2 + y3 + y5 + y6) + (-0.568591) > 0) := Kepler.Text.Oxn3i30.Main.nliOx3q1h_n3_i30_proof

/-- ox3q1hP25 合取支 155/230 ↔ `ox3q1hIds[154]` = "OXLZLEZ 6346351218 4 30". -/
theorem nliOx3q1h_n4_i30 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 + y6) + 1.087114 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i30 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 156/230 ↔ `ox3q1hIds[155]` = "OXLZLEZ 6346351218 0 31". -/
theorem nliOx3q1h_n0_i31 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.172166) + (0.09973 + 0.014169 + (-0.017353) + 0.014169) * y1 + 2 * ((-0.099785) + 0.099785) * y12 + 2 * (0.099785 + (-0.099785)) * y23 + 2 * ((-0.099785) + 0.099785) * y34 + 2 * (0.099785 + (-0.099785)) * y41 + (0.882284 + (-0.586728) + 1.0903 + (-0.586728)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 157/230 ↔ `ox3q1hIds[156]` = "OXLZLEZ 6346351218 1 31". -/
theorem nliOx3q1h_n1_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.09973 * y1 + (-0.099785) * (y2 + y3 + y5 + y6) + 0.882284 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i31_proof

/-- ox3q1hP25 合取支 158/230 ↔ `ox3q1hIds[157]` = "OXLZLEZ 6346351218 2 31". -/
theorem nliOx3q1h_n2_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) + (-0.586728) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i31_proof

/-- ox3q1hP25 合取支 159/230 ↔ `ox3q1hIds[158]` = "OXLZLEZ 6346351218 3 31". -/
theorem nliOx3q1h_n3_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + (-0.017353) * y1 + (-0.099785) * (y2 + y3 + y5 + y6) + 1.0903 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i31_proof

/-- ox3q1hP25 合取支 160/230 ↔ `ox3q1hIds[159]` = "OXLZLEZ 6346351218 4 31". -/
theorem nliOx3q1h_n4_i31 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) + (-0.586728) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i31 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 161/230 ↔ `ox3q1hIds[160]` = "OXLZLEZ 6346351218 0 32". -/
theorem nliOx3q1h_n0_i32 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.084789) + (0.039845 + (-0.013282) + (-0.013282) + (-0.013282)) * y1 + 2 * ((-0.071708) + (-0.071708)) * y12 + 2 * ((-0.071708) + (-0.071708)) * y23 + 2 * ((-0.071708) + 0.071708) * y34 + 2 * (0.071708 + (-0.071708)) * y41 + (0.632521 + 0.731624 + 0.731624 + (-0.415701)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 162/230 ↔ `ox3q1hIds[161]` = "OXLZLEZ 6346351218 1 32". -/
theorem nliOx3q1h_n1_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + 0.039845 * y1 + (-0.071708) * (y2 + y3 + y5 + y6) + 0.632521 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i32_proof

/-- ox3q1hP25 合取支 163/230 ↔ `ox3q1hIds[162]` = "OXLZLEZ 6346351218 2 32". -/
theorem nliOx3q1h_n2_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) + 0.731624 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i32.Main.nliOx3q1h_n2_i32_proof

/-- ox3q1hP25 合取支 164/230 ↔ `ox3q1hIds[163]` = "OXLZLEZ 6346351218 3 32". -/
theorem nliOx3q1h_n3_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) + 0.731624 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i32 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 165/230 ↔ `ox3q1hIds[164]` = "OXLZLEZ 6346351218 4 32". -/
theorem nliOx3q1h_n4_i32 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + (-0.013282) * y1 + 0.071708 * (y2 + y3 + y5 + y6) + (-0.415701) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i32 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 166/230 ↔ `ox3q1hIds[165]` = "OXLZLEZ 6346351218 0 33". -/
theorem nliOx3q1h_n0_i33 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.073933) + (-0.11227)) * y1 + 2 * ((-0.02292) + 0.02292) * y12 + 2 * (0.02292 + (-0.02292)) * y23 + 2 * ((-0.02292) + 0.02292) * y34 + 2 * (0.02292 + (-0.02292)) * y41 + (0.191326 + (-0.867278) + 0.286871 + (-0.019974)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 167/230 ↔ `ox3q1hIds[166]` = "OXLZLEZ 6346351218 1 33". -/
theorem nliOx3q1h_n1_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.191326 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i33.Main.nliOx3q1h_n1_i33_proof

/-- ox3q1hP25 合取支 168/230 ↔ `ox3q1hIds[167]` = "OXLZLEZ 6346351218 2 33". -/
theorem nliOx3q1h_n2_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i34 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 169/230 ↔ `ox3q1hIds[168]` = "OXLZLEZ 6346351218 3 33". -/
theorem nliOx3q1h_n3_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i33.Main.nliOx3q1h_n3_i33_proof

/-- ox3q1hP25 合取支 170/230 ↔ `ox3q1hIds[169]` = "OXLZLEZ 6346351218 4 33". -/
theorem nliOx3q1h_n4_i33 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i34 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 171/230 ↔ `ox3q1hIds[170]` = "OXLZLEZ 6346351218 0 34". -/
theorem nliOx3q1h_n0_i34 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.11227) + (-0.073933)) * y1 + 2 * (0.02292 + (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 + (-0.02292)) * y34 + 2 * ((-0.02292) + 0.02292) * y41 + ((-0.17539) + (-0.500562) + (-0.019974) + 0.286871) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 172/230 ↔ `ox3q1hIds[171]` = "OXLZLEZ 6346351218 1 34". -/
theorem nliOx3q1h_n1_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.17539) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i34.Main.nliOx3q1h_n1_i34_proof

/-- ox3q1hP25 合取支 173/230 ↔ `ox3q1hIds[172]` = "OXLZLEZ 6346351218 2 34". -/
theorem nliOx3q1h_n2_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + (-0.500562) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i34.Main.nliOx3q1h_n2_i34_proof

/-- ox3q1hP25 合取支 174/230 ↔ `ox3q1hIds[173]` = "OXLZLEZ 6346351218 3 34". -/
theorem nliOx3q1h_n3_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i35 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 175/230 ↔ `ox3q1hIds[174]` = "OXLZLEZ 6346351218 4 34". -/
theorem nliOx3q1h_n4_i34 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i33 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 176/230 ↔ `ox3q1hIds[175]` = "OXLZLEZ 6346351218 0 35". -/
theorem nliOx3q1h_n0_i35 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.065103 + ((-0.052337) + (-0.11227) + 0.23854 + (-0.073933)) * y1 + 2 * (0.02292 + (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 + (-0.02292)) * y34 + 2 * ((-0.02292) + 0.02292) * y41 + ((-0.175391) + 0.346743 + (-0.867278) + 0.286871) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 177/230 ↔ `ox3q1hIds[176]` = "OXLZLEZ 6346351218 1 35". -/
theorem nliOx3q1h_n1_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.175391) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i35.Main.nliOx3q1h_n1_i35_proof

/-- ox3q1hP25 合取支 178/230 ↔ `ox3q1hIds[177]` = "OXLZLEZ 6346351218 2 35". -/
theorem nliOx3q1h_n2_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.11227) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.346743 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i35.Main.nliOx3q1h_n2_i35_proof

/-- ox3q1hP25 合取支 179/230 ↔ `ox3q1hIds[178]` = "OXLZLEZ 6346351218 3 35". -/
theorem nliOx3q1h_n3_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + 0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i33 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 180/230 ↔ `ox3q1hIds[179]` = "OXLZLEZ 6346351218 4 35". -/
theorem nliOx3q1h_n4_i35 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n4_i34 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 181/230 ↔ `ox3q1hIds[180]` = "OXLZLEZ 6346351218 0 36". -/
theorem nliOx3q1h_n0_i36 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.06441) + 0.176245 + (-0.084906)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 * (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.273568 + (-0.72849) + 0.3039) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 182/230 ↔ `ox3q1hIds[181]` = "OXLZLEZ 6346351218 1 36". -/
theorem nliOx3q1h_n1_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.242815) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i36_proof

/-- ox3q1hP25 合取支 183/230 ↔ `ox3q1hIds[182]` = "OXLZLEZ 6346351218 2 36". -/
theorem nliOx3q1h_n2_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i36.Main.nliOx3q1h_n2_i36_proof

/-- ox3q1hP25 合取支 184/230 ↔ `ox3q1hIds[183]` = "OXLZLEZ 6346351218 3 36". -/
theorem nliOx3q1h_n3_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i37 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 185/230 ↔ `ox3q1hIds[184]` = "OXLZLEZ 6346351218 4 36". -/
theorem nliOx3q1h_n4_i36 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.3039 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i38 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 186/230 ↔ `ox3q1hIds[185]` = "OXLZLEZ 6346351218 0 37". -/
theorem nliOx3q1h_n0_i37 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + 0.176245 + (-0.084906) + (-0.06441)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 * (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + (-0.348621) + (-0.075969) + 0.273568) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 187/230 ↔ `ox3q1hIds[186]` = "OXLZLEZ 6346351218 1 37". -/
theorem nliOx3q1h_n1_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.242815) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n1_i36 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 188/230 ↔ `ox3q1hIds[187]` = "OXLZLEZ 6346351218 2 37". -/
theorem nliOx3q1h_n2_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + (-0.348621) > 0) := Kepler.Nli.OxCompact.WaveB.Oxn2_i37.Main.nliOx3q1h_n2_i37_proof

/-- ox3q1hP25 合取支 189/230 ↔ `ox3q1hIds[188]` = "OXLZLEZ 6346351218 3 37". -/
theorem nliOx3q1h_n3_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.075969) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i38 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 190/230 ↔ `ox3q1hIds[189]` = "OXLZLEZ 6346351218 4 37". -/
theorem nliOx3q1h_n4_i37 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i36 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 191/230 ↔ `ox3q1hIds[190]` = "OXLZLEZ 6346351218 0 38". -/
theorem nliOx3q1h_n0_i38 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.084906) + 0.176245 + (-0.06441)) * y1 + 2 * (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 * (0.023742 + (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.3039 + (-0.72849) + 0.273568) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 192/230 ↔ `ox3q1hIds[191]` = "OXLZLEZ 6346351218 1 38". -/
theorem nliOx3q1h_n1_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.242815) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n1_i36 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 193/230 ↔ `ox3q1hIds[192]` = "OXLZLEZ 6346351218 2 38". -/
theorem nliOx3q1h_n2_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.3039 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i38_proof

/-- ox3q1hP25 合取支 194/230 ↔ `ox3q1hIds[193]` = "OXLZLEZ 6346351218 3 38". -/
theorem nliOx3q1h_n3_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i36 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l
    (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 195/230 ↔ `ox3q1hIds[194]` = "OXLZLEZ 6346351218 4 38". -/
theorem nliOx3q1h_n4_i38 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n4_i37 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 196/230 ↔ `ox3q1hIds[195]` = "OXLZLEZ 6346351218 0 39". -/
theorem nliOx3q1h_n0_i39 : (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * 0.061714 + ((-0.014502) + 0.134266 + (-0.059882) + (-0.059882)) * y1 + 2 * ((-0.02407) + 0.02407) * y12 + 2 * (0.02407 + (-0.02407)) * y23 + 2 * ((-0.02407) + (-0.02407)) * y34 + 2 * ((-0.02407) + (-0.02407)) * y41 + (0.104941 + (-0.631477) + 0.261947 + 0.261947) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 197/230 ↔ `ox3q1hIds[196]` = "OXLZLEZ 6346351218 1 39". -/
theorem nliOx3q1h_n1_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.014502) * y1 + (-0.02407) * (y2 + y3 + y5 + y6) + 0.104941 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn1_i39.Main.nliOx3q1h_n1_i39_proof

/-- ox3q1hP25 合取支 198/230 ↔ `ox3q1hIds[197]` = "OXLZLEZ 6346351218 2 39". -/
theorem nliOx3q1h_n2_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + 0.134266 * y1 + 0.02407 * (y2 + y3 + y5 + y6) + (-0.631477) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i39_proof

/-- ox3q1hP25 合取支 199/230 ↔ `ox3q1hIds[198]` = "OXLZLEZ 6346351218 3 39". -/
theorem nliOx3q1h_n3_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5 + y6) + 0.261947 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i39_proof

/-- ox3q1hP25 合取支 200/230 ↔ `ox3q1hIds[199]` = "OXLZLEZ 6346351218 4 39". -/
theorem nliOx3q1h_n4_i39 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5 + y6) + 0.261947 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i39 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 201/230 ↔ `ox3q1hIds[200]` = "OXLZLEZ 6346351218 0 40". -/
theorem nliOx3q1h_n0_i40 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.014413) + (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2 * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530637) + 0.594377 + (-0.377571) + 0.608509) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 202/230 ↔ `ox3q1hIds[201]` = "OXLZLEZ 6346351218 1 40". -/
theorem nliOx3q1h_n1_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.530637) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i40_proof

/-- ox3q1hP25 合取支 203/230 ↔ `ox3q1hIds[202]` = "OXLZLEZ 6346351218 2 40". -/
theorem nliOx3q1h_n2_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.594377 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i16 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 204/230 ↔ `ox3q1hIds[203]` = "OXLZLEZ 6346351218 3 40". -/
theorem nliOx3q1h_n3_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.377571) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i16 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 205/230 ↔ `ox3q1hIds[204]` = "OXLZLEZ 6346351218 4 40". -/
theorem nliOx3q1h_n4_i40 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.608509 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i18 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 206/230 ↔ `ox3q1hIds[205]` = "OXLZLEZ 6346351218 0 41". -/
theorem nliOx3q1h_n0_i41 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.02241) + (-0.014413)) * y1 + 2 * ((-0.073427) + 0.073427) * y12 + 2 * (0.073427 + (-0.073427)) * y23 + 2 * ((-0.073427) + 0.073427) * y34 + 2 * (0.073427 + (-0.073427)) * y41 + (0.542756 + (-0.479016) + 0.709954 + (-0.479016)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 207/230 ↔ `ox3q1hIds[206]` = "OXLZLEZ 6346351218 1 41". -/
theorem nliOx3q1h_n1_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + (-0.073427) * (y2 + y3 + y5 + y6) + 0.542756 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i41_proof

/-- ox3q1hP25 合取支 208/230 ↔ `ox3q1hIds[207]` = "OXLZLEZ 6346351218 2 41". -/
theorem nliOx3q1h_n2_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3 + y5 + y6) + (-0.479016) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i41_proof

/-- ox3q1hP25 合取支 209/230 ↔ `ox3q1hIds[208]` = "OXLZLEZ 6346351218 3 41". -/
theorem nliOx3q1h_n3_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.073427) * (y2 + y3 + y5 + y6) + 0.709954 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i41_proof

/-- ox3q1hP25 合取支 210/230 ↔ `ox3q1hIds[209]` = "OXLZLEZ 6346351218 4 41". -/
theorem nliOx3q1h_n4_i41 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3 + y5 + y6) + (-0.479016) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i41 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 211/230 ↔ `ox3q1hIds[210]` = "OXLZLEZ 6346351218 0 42". -/
theorem nliOx3q1h_n0_i42 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) + (-0.014413) + (-0.014413)) * y1 + 2 * ((-0.060747) + 0.060747) * y12 + 2 * (0.060747 + (-0.060747)) * y23 + 2 * ((-0.060747) + 0.060747) * y34 + 2 * (0.060747 + (-0.060747)) * y41 + (0.44131200000000004 + (-0.36344) + 0.594377 + (-0.377571)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 212/230 ↔ `ox3q1hIds[211]` = "OXLZLEZ 6346351218 1 42". -/
theorem nliOx3q1h_n1_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.44131200000000004 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i42_proof

/-- ox3q1hP25 合取支 213/230 ↔ `ox3q1hIds[212]` = "OXLZLEZ 6346351218 2 42". -/
theorem nliOx3q1h_n2_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.36344) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsrc := nliOx3q1h_n2_i18 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  linarith [hsrc, h2l, h3l, h5l, h6l]

/-- ox3q1hP25 合取支 214/230 ↔ `ox3q1hIds[213]` = "OXLZLEZ 6346351218 3 42". -/
theorem nliOx3q1h_n3_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) + 0.594377 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i16 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (by linarith [h4h, mi_hminus_prop.1]) h5l h5h h6l h6h

/-- ox3q1hP25 合取支 215/230 ↔ `ox3q1hIds[214]` = "OXLZLEZ 6346351218 4 42". -/
theorem nliOx3q1h_n4_i42 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) + (-0.377571) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n3_i18 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 216/230 ↔ `ox3q1hIds[215]` = "OXLZLEZ 6346351218 0 43". -/
theorem nliOx3q1h_n0_i43 : (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064 + (-0.016688) + (-0.016688) + (-0.016688)) * y1 + 2 * (0.057593 + (-0.057593)) * y12 + 2 * ((-0.057593) + 0.057593) * y23 + 2 * (0.057593 + (-0.057593)) * y34 + 2 * ((-0.057593) + 0.057593) * y41 + ((-0.523604) + 0.559062 + (-0.362427) + 0.559062) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 217/230 ↔ `ox3q1hIds[216]` = "OXLZLEZ 6346351218 1 43". -/
theorem nliOx3q1h_n1_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + 0.050064 * y1 + 0.057593 * (y2 + y3 + y5 + y6) + (-0.523604) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i43_proof

/-- ox3q1hP25 合取支 218/230 ↔ `ox3q1hIds[217]` = "OXLZLEZ 6346351218 2 43". -/
theorem nliOx3q1h_n2_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i43_proof

/-- ox3q1hP25 合取支 219/230 ↔ `ox3q1hIds[218]` = "OXLZLEZ 6346351218 3 43". -/
theorem nliOx3q1h_n3_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + 0.057593 * (y2 + y3 + y5 + y6) + (-0.362427) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i19 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 220/230 ↔ `ox3q1hIds[219]` = "OXLZLEZ 6346351218 4 43". -/
theorem nliOx3q1h_n4_i43 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.559062 > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i43 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 221/230 ↔ `ox3q1hIds[220]` = "OXLZLEZ 6346351218 0 44". -/
theorem nliOx3q1h_n0_i44 : (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.177145) + (0.151334 + 0.041584 + 0.00995 + 0.041584) * y1 + 2 * ((-0.103308) + 0.103308) * y12 + 2 * (0.103308 + (-0.103308)) * y23 + 2 * ((-0.103308) + 0.103308) * y34 + 2 * (0.103308 + (-0.103308)) * y41 + (0.774954 + (-0.677721) + 1.057518 + (-0.677721)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 222/230 ↔ `ox3q1hIds[221]` = "OXLZLEZ 6346351218 1 44". -/
theorem nliOx3q1h_n1_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.151334 * y1 + (-0.103308) * (y2 + y3 + y5 + y6) + 0.774954 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i44_proof

/-- ox3q1hP25 合取支 223/230 ↔ `ox3q1hIds[222]` = "OXLZLEZ 6346351218 2 44". -/
theorem nliOx3q1h_n2_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3 + y5 + y6) + (-0.677721) > 0) := Kepler.Nli.OxCompact.Oxn2_i44.Main.nliOx3q1h_n2_i44_proof

/-- ox3q1hP25 合取支 224/230 ↔ `ox3q1hIds[223]` = "OXLZLEZ 6346351218 3 44". -/
theorem nliOx3q1h_n3_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.00995 * y1 + (-0.103308) * (y2 + y3 + y5 + y6) + 1.057518 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n3_i44_proof

/-- ox3q1hP25 合取支 225/230 ↔ `ox3q1hIds[224]` = "OXLZLEZ 6346351218 4 44". -/
theorem nliOx3q1h_n4_i44 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3 + y5 + y6) + (-0.677721) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i44 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-- ox3q1hP25 合取支 226/230 ↔ `ox3q1hIds[225]` = "OXLZLEZ 6346351218 0 45". -/
theorem nliOx3q1h_n0_i45 : (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.121189) + (0.06473 + (-0.016252) + (-0.022099) + (-0.016252)) * y1 + 2 * ((-0.084657) + 0.084657) * y12 + 2 * (0.084657 + (-0.084657)) * y23 + 2 * ((-0.084657) + 0.084657) * y34 + 2 * (0.084657 + (-0.084657)) * y41 + (0.741383 + (-0.45858) + 0.911046 + (-0.45858)) < 0) := by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]

/-- ox3q1hP25 合取支 227/230 ↔ `ox3q1hIds[226]` = "OXLZLEZ 6346351218 1 45". -/
theorem nliOx3q1h_n1_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.121189) * dihY y1 y2 y3 y4 y5 y6 + 0.06473 * y1 + (-0.084657) * (y2 + y3 + y5 + y6) + 0.741383 > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n1_i45_proof

/-- ox3q1hP25 合取支 228/230 ↔ `ox3q1hIds[227]` = "OXLZLEZ 6346351218 2 45". -/
theorem nliOx3q1h_n2_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) * dihY y1 y2 y3 y4 y5 y6 + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0) := Kepler.Nli.OxCompact.WaveA.nliOx3q1h_n2_i45_proof

/-- ox3q1hP25 合取支 229/230 ↔ `ox3q1hIds[228]` = "OXLZLEZ 6346351218 3 45". -/
theorem nliOx3q1h_n3_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) * dihY y1 y2 y3 y4 y5 y6 + (-0.022099) * y1 + (-0.084657) * (y2 + y3 + y5 + y6) + 0.911046 > 0) := Kepler.Nli.OxCompact.WaveB.Oxn3_i45.Main.nliOx3q1h_n3_i45_proof

/-- ox3q1hP25 合取支 230/230 ↔ `ox3q1hIds[229]` = "OXLZLEZ 6346351218 4 45". -/
theorem nliOx3q1h_n4_i45 : (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) * dihY y1 y2 y3 y4 y5 y6 + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0) := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact nliOx3q1h_n2_i45 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
end

/-- 中层骨架 2：HOL `ox3q1h`（Oxl_def.hl；cc_v11 模型 4-基数 quarter case 的
证书不等式库）接口分量本体。
资产状态：陈述层已定形——`ox3q1hP25`（PackingAuto25.lean:94）已于 DEF-FIX
`b85eaade`（2026-11-06）显式化为 230 条非线性不等式合取（`ineqdata3q1h.hl`
46 record × 5 支，构造序 = `merge_ineq.hl:78-92` record-major/case-minor）；
本骨架 `nliOx3q1h` 的占位主体是**纯证书债**（230 条逐条，无语句级缺口）。
-- NEEDS: 230 条逐条证书接线。注册表影子接口已随 non-LP `True` 回落
DEF-FIX 退役；本定理直接展开 `ox3q1hP25`，不经过注册表。 -/
theorem nliOx3q1h : ox3q1hP25 := by
  unfold ox3q1hP25
  constructor
  · exact nliOx3q1h_n0_i0
  constructor
  · exact nliOx3q1h_n1_i0
  constructor
  · exact nliOx3q1h_n2_i0
  constructor
  · exact nliOx3q1h_n3_i0
  constructor
  · exact nliOx3q1h_n4_i0
  constructor
  · exact nliOx3q1h_n0_i1
  constructor
  · exact nliOx3q1h_n1_i1
  constructor
  · exact nliOx3q1h_n2_i1
  constructor
  · exact nliOx3q1h_n3_i1
  constructor
  · exact nliOx3q1h_n4_i1
  constructor
  · exact nliOx3q1h_n0_i2
  constructor
  · exact nliOx3q1h_n1_i2
  constructor
  · exact nliOx3q1h_n2_i2
  constructor
  · exact nliOx3q1h_n3_i2
  constructor
  · exact nliOx3q1h_n4_i2
  constructor
  · exact nliOx3q1h_n0_i3
  constructor
  · exact nliOx3q1h_n1_i3
  constructor
  · exact nliOx3q1h_n2_i3
  constructor
  · exact nliOx3q1h_n3_i3
  constructor
  · exact nliOx3q1h_n4_i3
  constructor
  · exact nliOx3q1h_n0_i4
  constructor
  · exact nliOx3q1h_n1_i4
  constructor
  · exact nliOx3q1h_n2_i4
  constructor
  · exact nliOx3q1h_n3_i4
  constructor
  · exact nliOx3q1h_n4_i4
  constructor
  · exact nliOx3q1h_n0_i5
  constructor
  · exact nliOx3q1h_n1_i5
  constructor
  · exact nliOx3q1h_n2_i5
  constructor
  · exact nliOx3q1h_n3_i5
  constructor
  · exact nliOx3q1h_n4_i5
  constructor
  · exact nliOx3q1h_n0_i6
  constructor
  · exact nliOx3q1h_n1_i6
  constructor
  · exact nliOx3q1h_n2_i6
  constructor
  · exact nliOx3q1h_n3_i6
  constructor
  · exact nliOx3q1h_n4_i6
  constructor
  · exact nliOx3q1h_n0_i7
  constructor
  · exact nliOx3q1h_n1_i7
  constructor
  · exact nliOx3q1h_n2_i7
  constructor
  · exact nliOx3q1h_n3_i7
  constructor
  · exact nliOx3q1h_n4_i7
  constructor
  · exact nliOx3q1h_n0_i8
  constructor
  · exact nliOx3q1h_n1_i8
  constructor
  · exact nliOx3q1h_n2_i8
  constructor
  · exact nliOx3q1h_n3_i8
  constructor
  · exact nliOx3q1h_n4_i8
  constructor
  · exact nliOx3q1h_n0_i9
  constructor
  · exact nliOx3q1h_n1_i9
  constructor
  · exact nliOx3q1h_n2_i9
  constructor
  · exact nliOx3q1h_n3_i9
  constructor
  · exact nliOx3q1h_n4_i9
  constructor
  · exact nliOx3q1h_n0_i10
  constructor
  · exact nliOx3q1h_n1_i10
  constructor
  · exact nliOx3q1h_n2_i10
  constructor
  · exact nliOx3q1h_n3_i10
  constructor
  · exact nliOx3q1h_n4_i10
  constructor
  · exact nliOx3q1h_n0_i11
  constructor
  · exact nliOx3q1h_n1_i11
  constructor
  · exact nliOx3q1h_n2_i11
  constructor
  · exact nliOx3q1h_n3_i11
  constructor
  · exact nliOx3q1h_n4_i11
  constructor
  · exact nliOx3q1h_n0_i12
  constructor
  · exact nliOx3q1h_n1_i12
  constructor
  · exact nliOx3q1h_n2_i12
  constructor
  · exact nliOx3q1h_n3_i12
  constructor
  · exact nliOx3q1h_n4_i12
  constructor
  · exact nliOx3q1h_n0_i13
  constructor
  · exact nliOx3q1h_n1_i13
  constructor
  · exact nliOx3q1h_n2_i13
  constructor
  · exact nliOx3q1h_n3_i13
  constructor
  · exact nliOx3q1h_n4_i13
  constructor
  · exact nliOx3q1h_n0_i14
  constructor
  · exact nliOx3q1h_n1_i14
  constructor
  · exact nliOx3q1h_n2_i14
  constructor
  · exact nliOx3q1h_n3_i14
  constructor
  · exact nliOx3q1h_n4_i14
  constructor
  · exact nliOx3q1h_n0_i15
  constructor
  · exact nliOx3q1h_n1_i15
  constructor
  · exact nliOx3q1h_n2_i15
  constructor
  · exact nliOx3q1h_n3_i15
  constructor
  · exact nliOx3q1h_n4_i15
  constructor
  · exact nliOx3q1h_n0_i16
  constructor
  · exact nliOx3q1h_n1_i16
  constructor
  · exact nliOx3q1h_n2_i16
  constructor
  · exact nliOx3q1h_n3_i16
  constructor
  · exact nliOx3q1h_n4_i16
  constructor
  · exact nliOx3q1h_n0_i17
  constructor
  · exact nliOx3q1h_n1_i17
  constructor
  · exact nliOx3q1h_n2_i17
  constructor
  · exact nliOx3q1h_n3_i17
  constructor
  · exact nliOx3q1h_n4_i17
  constructor
  · exact nliOx3q1h_n0_i18
  constructor
  · exact nliOx3q1h_n1_i18
  constructor
  · exact nliOx3q1h_n2_i18
  constructor
  · exact nliOx3q1h_n3_i18
  constructor
  · exact nliOx3q1h_n4_i18
  constructor
  · exact nliOx3q1h_n0_i19
  constructor
  · exact nliOx3q1h_n1_i19
  constructor
  · exact nliOx3q1h_n2_i19
  constructor
  · exact nliOx3q1h_n3_i19
  constructor
  · exact nliOx3q1h_n4_i19
  constructor
  · exact nliOx3q1h_n0_i20
  constructor
  · exact nliOx3q1h_n1_i20
  constructor
  · exact nliOx3q1h_n2_i20
  constructor
  · exact nliOx3q1h_n3_i20
  constructor
  · exact nliOx3q1h_n4_i20
  constructor
  · exact nliOx3q1h_n0_i21
  constructor
  · exact nliOx3q1h_n1_i21
  constructor
  · exact nliOx3q1h_n2_i21
  constructor
  · exact nliOx3q1h_n3_i21
  constructor
  · exact nliOx3q1h_n4_i21
  constructor
  · exact nliOx3q1h_n0_i22
  constructor
  · exact nliOx3q1h_n1_i22
  constructor
  · exact nliOx3q1h_n2_i22
  constructor
  · exact nliOx3q1h_n3_i22
  constructor
  · exact nliOx3q1h_n4_i22
  constructor
  · exact nliOx3q1h_n0_i23
  constructor
  · exact nliOx3q1h_n1_i23
  constructor
  · exact nliOx3q1h_n2_i23
  constructor
  · exact nliOx3q1h_n3_i23
  constructor
  · exact nliOx3q1h_n4_i23
  constructor
  · exact nliOx3q1h_n0_i24
  constructor
  · exact nliOx3q1h_n1_i24
  constructor
  · exact nliOx3q1h_n2_i24
  constructor
  · exact nliOx3q1h_n3_i24
  constructor
  · exact nliOx3q1h_n4_i24
  constructor
  · exact nliOx3q1h_n0_i25
  constructor
  · exact nliOx3q1h_n1_i25
  constructor
  · exact nliOx3q1h_n2_i25
  constructor
  · exact nliOx3q1h_n3_i25
  constructor
  · exact nliOx3q1h_n4_i25
  constructor
  · exact nliOx3q1h_n0_i26
  constructor
  · exact nliOx3q1h_n1_i26
  constructor
  · exact nliOx3q1h_n2_i26
  constructor
  · exact nliOx3q1h_n3_i26
  constructor
  · exact nliOx3q1h_n4_i26
  constructor
  · exact nliOx3q1h_n0_i27
  constructor
  · exact nliOx3q1h_n1_i27
  constructor
  · exact nliOx3q1h_n2_i27
  constructor
  · exact nliOx3q1h_n3_i27
  constructor
  · exact nliOx3q1h_n4_i27
  constructor
  · exact nliOx3q1h_n0_i28
  constructor
  · exact nliOx3q1h_n1_i28
  constructor
  · exact nliOx3q1h_n2_i28
  constructor
  · exact nliOx3q1h_n3_i28
  constructor
  · exact nliOx3q1h_n4_i28
  constructor
  · exact nliOx3q1h_n0_i29
  constructor
  · exact nliOx3q1h_n1_i29
  constructor
  · exact nliOx3q1h_n2_i29
  constructor
  · exact nliOx3q1h_n3_i29
  constructor
  · exact nliOx3q1h_n4_i29
  constructor
  · exact nliOx3q1h_n0_i30
  constructor
  · exact nliOx3q1h_n1_i30
  constructor
  · exact nliOx3q1h_n2_i30
  constructor
  · exact nliOx3q1h_n3_i30
  constructor
  · exact nliOx3q1h_n4_i30
  constructor
  · exact nliOx3q1h_n0_i31
  constructor
  · exact nliOx3q1h_n1_i31
  constructor
  · exact nliOx3q1h_n2_i31
  constructor
  · exact nliOx3q1h_n3_i31
  constructor
  · exact nliOx3q1h_n4_i31
  constructor
  · exact nliOx3q1h_n0_i32
  constructor
  · exact nliOx3q1h_n1_i32
  constructor
  · exact nliOx3q1h_n2_i32
  constructor
  · exact nliOx3q1h_n3_i32
  constructor
  · exact nliOx3q1h_n4_i32
  constructor
  · exact nliOx3q1h_n0_i33
  constructor
  · exact nliOx3q1h_n1_i33
  constructor
  · exact nliOx3q1h_n2_i33
  constructor
  · exact nliOx3q1h_n3_i33
  constructor
  · exact nliOx3q1h_n4_i33
  constructor
  · exact nliOx3q1h_n0_i34
  constructor
  · exact nliOx3q1h_n1_i34
  constructor
  · exact nliOx3q1h_n2_i34
  constructor
  · exact nliOx3q1h_n3_i34
  constructor
  · exact nliOx3q1h_n4_i34
  constructor
  · exact nliOx3q1h_n0_i35
  constructor
  · exact nliOx3q1h_n1_i35
  constructor
  · exact nliOx3q1h_n2_i35
  constructor
  · exact nliOx3q1h_n3_i35
  constructor
  · exact nliOx3q1h_n4_i35
  constructor
  · exact nliOx3q1h_n0_i36
  constructor
  · exact nliOx3q1h_n1_i36
  constructor
  · exact nliOx3q1h_n2_i36
  constructor
  · exact nliOx3q1h_n3_i36
  constructor
  · exact nliOx3q1h_n4_i36
  constructor
  · exact nliOx3q1h_n0_i37
  constructor
  · exact nliOx3q1h_n1_i37
  constructor
  · exact nliOx3q1h_n2_i37
  constructor
  · exact nliOx3q1h_n3_i37
  constructor
  · exact nliOx3q1h_n4_i37
  constructor
  · exact nliOx3q1h_n0_i38
  constructor
  · exact nliOx3q1h_n1_i38
  constructor
  · exact nliOx3q1h_n2_i38
  constructor
  · exact nliOx3q1h_n3_i38
  constructor
  · exact nliOx3q1h_n4_i38
  constructor
  · exact nliOx3q1h_n0_i39
  constructor
  · exact nliOx3q1h_n1_i39
  constructor
  · exact nliOx3q1h_n2_i39
  constructor
  · exact nliOx3q1h_n3_i39
  constructor
  · exact nliOx3q1h_n4_i39
  constructor
  · exact nliOx3q1h_n0_i40
  constructor
  · exact nliOx3q1h_n1_i40
  constructor
  · exact nliOx3q1h_n2_i40
  constructor
  · exact nliOx3q1h_n3_i40
  constructor
  · exact nliOx3q1h_n4_i40
  constructor
  · exact nliOx3q1h_n0_i41
  constructor
  · exact nliOx3q1h_n1_i41
  constructor
  · exact nliOx3q1h_n2_i41
  constructor
  · exact nliOx3q1h_n3_i41
  constructor
  · exact nliOx3q1h_n4_i41
  constructor
  · exact nliOx3q1h_n0_i42
  constructor
  · exact nliOx3q1h_n1_i42
  constructor
  · exact nliOx3q1h_n2_i42
  constructor
  · exact nliOx3q1h_n3_i42
  constructor
  · exact nliOx3q1h_n4_i42
  constructor
  · exact nliOx3q1h_n0_i43
  constructor
  · exact nliOx3q1h_n1_i43
  constructor
  · exact nliOx3q1h_n2_i43
  constructor
  · exact nliOx3q1h_n3_i43
  constructor
  · exact nliOx3q1h_n4_i43
  constructor
  · exact nliOx3q1h_n0_i44
  constructor
  · exact nliOx3q1h_n1_i44
  constructor
  · exact nliOx3q1h_n2_i44
  constructor
  · exact nliOx3q1h_n3_i44
  constructor
  · exact nliOx3q1h_n4_i44
  constructor
  · exact nliOx3q1h_n0_i45
  constructor
  · exact nliOx3q1h_n1_i45
  constructor
  · exact nliOx3q1h_n2_i45
  constructor
  · exact nliOx3q1h_n3_i45
  · exact nliOx3q1h_n4_i45

/-! #### 分量 3/6 `main_nonlinear_terminal_v11`（109 条 Main_estimate 标签；
993 条主体） -/

/-! **直挂债拆条（direct-split-w1，2026-11-30）——分量 3/6
`nliMainNonlinearTerminalV11` 的 109 条 per-id 子债。陈述 = `mainEstimate_*`
（LA1:1356-1902 具名语句债，`get_main_nonlinear` 109 显式分支 ↔
`mainNonlinearTerminalV11Ids_t11` ↔ `IdLists.mainNonlinearTerminalV11Ids` 三方
109↔109↔109 精确双射（本车道实测复算；campaign §1.3 编排者复核同判）。
注意：任务书口径「registry 100/109」实为 Ids 侧查表覆盖——109 条 id 中仅
9 条在 `lpIneqTable`（LP 共享），其余 100 条 `CertifiedIneqHolds` 走
else-True 回落（Ids 侧骨架 VACUOUS，campaign §1.1）——本车道不动 Ids 侧
（仍 sorry）。LP-shared 逐键见 SPLIT_MAP.tsv 注 LP-shared（各自在 LP 块有
对应 `nliLp_*` 子债）。
接口预留（收尾车道，本车道不证明）：**3 MATH**（campaign §1.9 余量已测、64 顶点
枚举即完整证明）= 本块见 MATH 注记的 3 条；**补粘** = 见 GLUE 注记的 2 条
（4717061266 / 8405387449）。 -/
/-- mainEstimate 支 1/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2125338128 : mainEstimate_2125338128 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C2125338128MExpr).evalReal ρ
        = Kepler.Text.deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C2125338128MExpr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C2125338128MBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C2125338128M_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  exact hpos

/-- mainEstimate 支 2/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2445657182 : mainEstimate_2445657182 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_2445657182_proved

/-- mainEstimate 支 3/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_9096461391 : mainEstimate_9096461391 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9096461391_proved

/-- mainEstimate 支 4/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_8495326405 : mainEstimate_8495326405 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C8495326405Expr).evalReal ρ
        = -(Kepler.Text.deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C8495326405Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0v] at h5l h5h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C8495326405Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨9728208299, -30⟩, ⟨36, 0⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨6818690079, -30⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨9728208299, -30⟩, ⟨36, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C8495326405_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- mainEstimate 支 5/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_OMKYNLT_3336871894 : mainEstimate_OMKYNLT_3336871894 :=
  Kepler.Text.mainEstimate_OMKYNLT_3336871894_proof

/-- mainEstimate 支 6/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5541487347 : mainEstimate_5541487347 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5541487347_proved

/-- mainEstimate 支 7/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6833979866 : mainEstimate_6833979866 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_6833979866_proved

/-- mainEstimate 支 8/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4010906068 : mainEstimate_4010906068 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_4010906068_proved

/-- mainEstimate 支 9/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7881254908 : mainEstimate_7881254908 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.mainEstimate_7881254908_proved

/-- mainEstimate 支 10/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5026777310a : mainEstimate_5026777310a :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5026777310a_proved

/-- mainEstimate 支 11/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5405130650 : mainEstimate_5405130650 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5405130650_proved

/-- mainEstimate 支 12/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_3603097872 : mainEstimate_3603097872 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_3603097872_proved

/-- mainEstimate 支 13/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2468307358 : mainEstimate_2468307358 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2468307358.mainEstimate_2468307358_proved

/-- mainEstimate 支 14/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2171548893 : mainEstimate_2171548893 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C2171548893Expr).evalReal ρ
        = -(Kepler.Text.deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C2171548893Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C2171548893Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨9728208299, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨7035371179, -29⟩, ⟨36, 0⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9728208299, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨7035371179, -29⟩, ⟨36, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C2171548893_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- mainEstimate 支 15/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_top_issue : mainEstimate_4680581274_delta_top_issue := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C4680581274deltatopissueExpr).evalReal ρ
        = -(Kepler.Text.deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C4680581274deltatopissueExpr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C4680581274deltatopissueBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨5381355651, -29⟩, ⟨16, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨9728208299, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨5381355651, -29⟩, ⟨16, 0⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C4680581274deltatopissue_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- mainEstimate 支 16/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_issue_cayleyR : mainEstimate_4680581274_delta_issue_cayleyR :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.CayleyR468.mainEstimate_4680581274_delta_issue_cayleyR_proved

/-- mainEstimate 支 17/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_issue_cayleytr : mainEstimate_4680581274_delta_issue_cayleytr :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4680581274_delta_issue_cayleytr.mainEstimate_4680581274_delta_issue_cayleytr_proved

/-- Verbatim copy of goal 1 of `Kepler.Interval.Cases.C4680581274deltacayleytr0Goals`. -/
private def nliT11_glue_g_cay0_1 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 3)) (.const ⟨4, 0⟩)) (.const ⟨4, 0⟩)) (.mul (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 3)) (.var 4)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.neg (.const ⟨1, 0⟩)) (.mul (.mul (.const ⟨1, 0⟩) (.var 3)) (.var 3))) (.const ⟨0, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 5)) (.var 3)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 5)) (.var 3)) (.var 4))) (.mul (.mul (.const ⟨2, 0⟩) (.var 5)) (.mul (.mul (.const ⟨1, 0⟩) (.var 3)) (.var 3)))) (.mul (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 0)) (.var 3)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 0)) (.var 3)) (.const ⟨4, 0⟩))) (.mul (.mul (.const ⟨2, 0⟩) (.var 0)) (.mul (.mul (.const ⟨1, 0⟩) (.var 3)) (.var 3)))) (.mul (.mul (.mul (.const ⟨4, 0⟩) (.var 0)) (.var 5)) (.var 3))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.const ⟨4, 0⟩)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.var 4)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.const ⟨4, 0⟩) (.var 1)) (.var 4)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 1)) (.var 3)) (.const ⟨0, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.var 3)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.var 3)) (.var 4))) (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 1)) (.var 5)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.var 5)) (.var 4))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.var 5)) (.var 3))) (.mul (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 1)) (.var 0)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.var 0)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 1)) (.var 0)) (.var 3))) (.mul (.mul (.neg (.const ⟨1, 0⟩)) (.mul (.mul (.const ⟨1, 0⟩) (.var 1)) (.var 1))) (.const ⟨0, 0⟩))) (.mul (.mul (.const ⟨2, 0⟩) (.mul (.mul (.const ⟨1, 0⟩) (.var 1)) (.var 1))) (.const ⟨4, 0⟩))) (.mul (.mul (.const ⟨2, 0⟩) (.mul (.mul (.const ⟨1, 0⟩) (.var 1)) (.var 1))) (.var 4))) (.mul (.mul (.mul (.mul (.const ⟨4, 0⟩) (.var 2)) (.const ⟨4, 0⟩)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.const ⟨4, 0⟩)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 4)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 2)) (.var 3)) (.const ⟨0, 0⟩))) (.mul (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 3)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 3)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 5)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 2)) (.var 5)) (.var 4))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 5)) (.var 3))) (.mul (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 0)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 2)) (.var 0)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 0)) (.var 3))) (.mul (.mul (.mul (.const ⟨2, 0⟩) (.var 2)) (.var 1)) (.const ⟨0, 0⟩))) (.mul (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 1)) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 1)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 1)) (.const ⟨4, 0⟩))) (.mul (.mul (.mul (.neg (.const ⟨2, 0⟩)) (.var 2)) (.var 1)) (.var 4))) (.mul (.mul (.mul (.const ⟨4, 0⟩) (.var 2)) (.var 1)) (.var 3))) (.mul (.mul (.neg (.const ⟨1, 0⟩)) (.mul (.mul (.const ⟨1, 0⟩) (.var 2)) (.var 2))) (.const ⟨0, 0⟩))) (.mul (.mul (.mul (.const ⟨2, 0⟩) (.mul (.mul (.const ⟨1, 0⟩) (.var 2)) (.var 2))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64))) (.div (.const ⟨301, 0⟩) (.const ⟨100, 0⟩) (-64)))) (.mul (.mul (.const ⟨2, 0⟩) (.mul (.mul (.const ⟨1, 0⟩) (.var 2)) (.var 2))) (.const ⟨4, 0⟩))))

/-- Verbatim copy of goal 2 of `Kepler.Interval.Cases.C4680581274deltacayleytr0Goals`. -/
private def nliT11_glue_g_cay0_2 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.add (.mul (.const ⟨1, 0⟩) (.const ⟨10, 0⟩)) (.mul (.sub (.sub (.sub (.sub (.add (.add (.mul (.mul (.var 0) (.var 3)) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.const ⟨4, 0⟩))) (.mul (.mul (.var 1) (.var 4)) (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.const ⟨4, 0⟩)))) (.mul (.mul (.var 2) (.const ⟨4, 0⟩)) (.sub (.add (.add (.sub (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.const ⟨4, 0⟩)))) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.var 4))) (.mul (.mul (.var 0) (.var 1)) (.const ⟨4, 0⟩))) (.mul (.mul (.var 3) (.var 4)) (.const ⟨4, 0⟩))) (.neg (.const ⟨1, 0⟩)))))

/-- Verbatim copy of goal 3 of `Kepler.Interval.Cases.C4680581274deltacayleytr0Goals`. -/
private def nliT11_glue_g_cay0_3 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.mul (.add (.sub (.add (.add (.sub (.mul (.neg (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.const ⟨4, 0⟩))) (.mul (.var 4) (.const ⟨4, 0⟩))) (.mul (.var 0) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.const ⟨4, 0⟩)))) (.neg (.const ⟨1, 0⟩))))

private theorem nliT11_glue_goals_cay0 : Kepler.Interval.Cases.C4680581274deltacayleytr0Goals = [Kepler.Interval.DisjGoal.pos nliT11_glue_g_cay0_1, Kepler.Interval.DisjGoal.pos nliT11_glue_g_cay0_2, Kepler.Interval.DisjGoal.pos nliT11_glue_g_cay0_3] := rfl

private theorem nliT11_glue_eval_g_cay0_1v (x1 x2 x3 x4 x5 x7 : ℝ) :
    (nliT11_glue_g_cay0_1).evalReal ![x1, x2, x3, x4, x5, x7]
      = -Kepler.Text.cayleytr_t11 x3 x2 x1 x7 x4 x5 (4 : ℝ) (4 : ℝ) (9.0601 : ℝ) (0 : ℝ) := by
  dsimp only [nliT11_glue_g_cay0_1, Kepler.Interval.IExpr.evalReal, Kepler.Text.cayleytr_t11]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

private theorem nliT11_glue_eval_g_cay0_2v (x1 x2 x3 x4 x5 x7 : ℝ) :
    (nliT11_glue_g_cay0_2).evalReal ![x1, x2, x3, x4, x5, x7]
      = Kepler.Text.deltaX x1 x2 x3 x4 x5 (4 : ℝ) - (10 : ℝ) := by
  dsimp only [nliT11_glue_g_cay0_2, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

private theorem nliT11_glue_eval_g_cay0_3v (x1 x2 x3 x4 x5 x7 : ℝ) :
    (nliT11_glue_g_cay0_3).evalReal ![x1, x2, x3, x4, x5, x7]
      = Kepler.Text.deltaX4 x1 x2 x3 x4 x5 (4 : ℝ) := by
  dsimp only [nliT11_glue_g_cay0_3, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

/-- mainEstimate 支 18/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_issue_cayleytr0 : mainEstimate_4680581274_delta_issue_cayleytr0 := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h h7l h7h h8l h8h h9l h9h
  have hv635 : (2.0 : ℝ) * (1.26 : ℝ) * (2.0 : ℝ) * (1.26 : ℝ) = (6.3504 : ℝ) := by norm_num
  have hv906 : (3.01 : ℝ) * (3.01 : ℝ) = (9.0601 : ℝ) := by norm_num
  have hv316 : (3.166 : ℝ) * (3.166 : ℝ) = (10.023556 : ℝ) := by norm_num
  simp only [hv635] at h1h h2h h3h h7h
  simp only [hv906] at h4l h9l h9h
  simp only [hv316] at h4h
  have hx5 : x5 = (4 : ℝ) := by linarith
  have hx6 : x6 = (4 : ℝ) := by linarith
  have hx8 : x8 = (4 : ℝ) := by linarith
  have hx9 : x9 = (3.01 : ℝ) * (3.01 : ℝ) := by linarith
  rw [hv906] at hx9
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C4680581274deltacayleytr0Box ![x1, x2, x3, x4, x5, x7] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x1
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> linarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x2
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> linarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x3
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> linarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨10762711303, -30⟩⟩ : Kepler.Interval.DInterval).mem x4
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> linarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem x5
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> linarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem x7
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> linarith [h7l, h7h]
  obtain ⟨g, hg, hge⟩ := Kepler.Interval.Cases.C4680581274deltacayleytr0_pos ![x1, x2, x3, x4, x5, x7] hmem
  rw [nliT11_glue_goals_cay0] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_cay0_1v] at hge
    refine Or.inl ?_
    show Kepler.Text.cayleytr_t11 x3 x2 x1 x7 x4 x5 x8 x6 x9 (0 : ℝ) < (0 : ℝ)
    rw [hx8, hx6, hx9]
    linarith
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_cay0_2v] at hge
    refine Or.inr (Or.inl ?_)
    show (10 : ℝ) + Kepler.Text.deltaX x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ)
    rw [hx6]
    linarith
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_cay0_3v] at hge
    refine Or.inr (Or.inr ?_)
    show Kepler.Text.deltaX4 x1 x2 x3 x4 x5 x6 * (-1 : ℝ) < (0 : ℝ)
    rw [hx6]
    linarith

/-- mainEstimate 支 19/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_2x : mainEstimate_4680581274_2x :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_4680581274_2x_proved

/-- mainEstimate 支 20/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_1x : mainEstimate_4680581274_1x :=
  Kepler.Nli.Slim.T11_4680581274_1x.mainEstimate_4680581274_1x_proved

/-- mainEstimate 支 21/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5550839403_delta : mainEstimate_5550839403_delta := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C5550839403deltaExpr).evalReal ρ
        = Kepler.Text.deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C5550839403deltaExpr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0v] at h6l h6h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C5550839403deltaBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9728208299, -30⟩, ⟨13531831337, -30⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C5550839403delta_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  exact hpos

/-- mainEstimate 支 22/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5550839403 : mainEstimate_5550839403 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT5550839403.mainEstimate_5550839403_proved

/-- mainEstimate 支 23/109（terminal.hl 清单序）；接口预留 补粘：证书在库 40,785 叶/498 分片（未粘，接线即用）. -/
theorem nliT11_8405387449 : mainEstimate_8405387449 := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C8405387449Expr).evalReal ρ
        = -(4 * (ρ 0 * deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5))
            + (-193 / 50 : ℝ) * (deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) ^ 2) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C8405387449Expr, Kepler.Interval.IExpr.evalReal,
      deltaX, deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_def]
    norm_num
    ring
  let ρ : Fin 6 → ℝ := ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6]
  have hv0 : ρ 0 = y1 * y1 := rfl
  have hv1 : ρ 1 = y2 * y2 := rfl
  have hv2 : ρ 2 = y3 * y3 := rfl
  have hv3 : ρ 3 = y4 * y4 := rfl
  have hv4 : ρ 4 = y5 * y5 := rfl
  have hv5 : ρ 5 = y6 * y6 := rfl
  have h6l : (2.52 : ℝ) ≤ y6 := by
    have h : (2 : ℝ) * Kepler.Text.h0 = 2.52 := by norm_num [Kepler.Text.h0]
    linarith
  have hρ0 : Kepler.Interval.boxMem Kepler.Interval.Cases.C8405387449Box
      ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        nlinarith [h1, h1']
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        nlinarith [h2, h2']
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        nlinarith [h3, h3']
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        nlinarith [h4, h4']
    · show (⟨⟨9728208299, -30⟩, ⟨13531831337, -30⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        nlinarith [h5, h5']
    · show (⟨⟨6818690079, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        nlinarith [h6l, h6']
  have hρ : Kepler.Interval.boxMem Kepler.Interval.Cases.C8405387449Box ρ := hρ0
  obtain ⟨g, hg, hge⟩ := Kepler.Interval.Cases.C8405387449_pos ρ hρ
  simp only [Kepler.Interval.Cases.C8405387449Goals, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    change 0 < (Kepler.Interval.Cases.C8405387449Expr).evalReal ρ at hge
    rw [heval] at hge
    rw [hv0, hv1, hv2, hv3, hv4, hv5] at hge
    left
    unfold x1DeltaY_t11 delta4SquaredY_t11
    nlinarith
  · simp only [Kepler.Interval.DisjGoal.eval, Kepler.Interval.IExpr.evalReal,
      Kepler.Interval.Dyadic.toReal_def] at hge
    norm_num at hge
    right
    rw [hv0, hv1, hv2, hv3, hv4, hv5] at hge
    unfold deltaY deltaX
    ring_nf at hge ⊢
    linarith

/-- mainEstimate 支 24/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_9368433105 : mainEstimate_9368433105 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C9368433105Expr).evalReal ρ
        = Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C9368433105Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0v] at h6l h6h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C9368433105Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9728208299, -30⟩, ⟨13531831337, -30⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨6818690079, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C9368433105_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  exact hpos

/-- mainEstimate 支 25/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5557288534_delta : mainEstimate_5557288534_delta := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C5557288534deltaExpr).evalReal ρ
        = Kepler.Text.deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C5557288534deltaExpr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C5557288534deltaBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9728208299, -30⟩, ⟨730815529, -26⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C5557288534delta_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  exact hpos

/-- mainEstimate 支 26/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5557288534 : mainEstimate_5557288534 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT5557288534.mainEstimate_5557288534_proved

/-- mainEstimate 支 27/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1348932091_delta : mainEstimate_1348932091_delta := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C1348932091deltaExpr).evalReal ρ
        = Kepler.Text.deltaX (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C1348932091deltaExpr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C1348932091deltaBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨6818690079, -30⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9728208299, -30⟩, ⟨730815529, -26⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C1348932091delta_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  exact hpos

/-- mainEstimate 支 28/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1348932091 : mainEstimate_1348932091 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT1348932091.mainEstimate_1348932091_proved

/-- mainEstimate 支 29/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2073661826 : mainEstimate_2073661826 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C2073661826Expr).evalReal ρ
        = -(Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C2073661826Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0w] at h4l h4h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C2073661826Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨1691478917, -27⟩, ⟨27274760317, -30⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨6818690079, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C2073661826_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- mainEstimate 支 30/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_6184614449 : mainEstimate_6184614449 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C6184614449Expr).evalReal ρ
        = -(Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C6184614449Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0v] at h1l h1h h2l h2h h3l h3h h5l h5h h6l h6h
  simp only [h0w] at h4l h4h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C6184614449Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨11693048463, -30⟩, ⟨27274760317, -30⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C6184614449_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- mainEstimate 支 31/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5202826650_a : mainEstimate_5202826650_a :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5202826650_a_proved

/-- mainEstimate 支 32/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_4821120729 : mainEstimate_4821120729 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4821120729.mainEstimate_4821120729_proved

/-- mainEstimate 支 33/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_8631418063 : mainEstimate_8631418063 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C8631418063Expr).evalReal ρ
        = Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C8631418063Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0v] at h1l h1h h2l h2h h3l h3h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C8631418063Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9728208299, -30⟩, ⟨16457482529, -30⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C8631418063_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  exact hpos

/-- Verbatim copy of goal 1 of `Kepler.Interval.Cases.C8346775862Goals`. -/
private def nliT11_glue_g_C8346775862_1 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.add (.mul (.const ⟨1, 0⟩) (.const ⟨200, 0⟩)) (.mul (.sub (.sub (.sub (.sub (.add (.add (.mul (.mul (.var 0) (.var 3)) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))) (.mul (.mul (.var 1) (.var 4)) (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 2) (.var 5)) (.sub (.add (.add (.sub (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.var 4))) (.mul (.mul (.var 0) (.var 1)) (.var 5))) (.mul (.mul (.var 3) (.var 4)) (.var 5))) (.neg (.const ⟨1, 0⟩)))))

private def nliT11_glue_g_C8346775862_2 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.add (.sub (.add (.add (.sub (.mul (.neg (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.mul (.var 4) (.var 5))) (.mul (.var 0) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))))

private theorem nliT11_glue_goals_C8346775862 : Kepler.Interval.Cases.C8346775862Goals = [Kepler.Interval.DisjGoal.pos nliT11_glue_g_C8346775862_1, Kepler.Interval.DisjGoal.pos nliT11_glue_g_C8346775862_2] := rfl

private theorem nliT11_glue_eval_g_C8346775862_1v (y1 y2 y3 y4 y5 y6 : ℝ) :
    (nliT11_glue_g_C8346775862_1).evalReal ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) - (200 : ℝ) := by
  dsimp only [nliT11_glue_g_C8346775862_1, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX, Kepler.Text.deltaX4]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

private theorem nliT11_glue_eval_g_C8346775862_2v (y1 y2 y3 y4 y5 y6 : ℝ) :
    (nliT11_glue_g_C8346775862_2).evalReal ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = -Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  dsimp only [nliT11_glue_g_C8346775862_2, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX, Kepler.Text.deltaX4]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

/-- mainEstimate 支 34/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_8346775862 : mainEstimate_8346775862 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h0v : (2 : ℝ) * Kepler.Text.h0 = (2.52 : ℝ) := by norm_num [Kepler.Text.h0]
  have h0w : (4 : ℝ) * Kepler.Text.h0 = (5.04 : ℝ) := by norm_num [Kepler.Text.h0]
  simp only [h0v] at h1l h1h h2l h2h h3l h3h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C8346775862Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨16457482529, -30⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  obtain ⟨g, hg, hge⟩ := Kepler.Interval.Cases.C8346775862_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [nliT11_glue_goals_C8346775862] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_C8346775862_1v] at hge
    refine Or.inl ?_
    show (200 : ℝ) < Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    linarith
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_C8346775862_2v] at hge
    refine Or.inr ?_
    show Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
    linarith

/-- mainEstimate 支 35/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_6762190381 : mainEstimate_6762190381 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT6762190381.mainEstimate_6762190381_proved

/-- mainEstimate 支 36/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_4_4_4 : mainEstimate_7550003505_4_4_4 :=
  Kepler.Nli.Has140.Close444.mainEstimate_7550003505_4_4_4_proved

/-- mainEstimate 支 37/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_3_4_4 : mainEstimate_7550003505_3_4_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_3_4_4_proved

/-- mainEstimate 支 38/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_3_3_4 : mainEstimate_7550003505_3_3_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_3_3_4_proved

/-- mainEstimate 支 39/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_3_3_3 : mainEstimate_7550003505_3_3_3 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_3_3_3_proved

/-- mainEstimate 支 40/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_4_4 : mainEstimate_7550003505_2_4_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_4_4_proved

/-- mainEstimate 支 41/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_3_4 : mainEstimate_7550003505_2_3_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_3_4_proved

/-- mainEstimate 支 42/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_3_3 : mainEstimate_7550003505_2_3_3 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_3_3_proved

/-- mainEstimate 支 43/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_2_4 : mainEstimate_7550003505_2_2_4 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_2_2_4_proved

/-- mainEstimate 支 44/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_2_3 : mainEstimate_7550003505_2_2_3 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_2_3_proved

/-- mainEstimate 支 45/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_2_2 : mainEstimate_7550003505_2_2_2 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot755.P2Top.mainEstimate_7550003505_2_2_2_proved

/-- mainEstimate 支 46/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_4_4 : mainEstimate_7550003505_1_4_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_4_4_proved

/-- mainEstimate 支 47/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_3_4 : mainEstimate_7550003505_1_3_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_3_4_proved

/-- mainEstimate 支 48/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_3_3 : mainEstimate_7550003505_1_3_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_3_3_proved

/-- mainEstimate 支 49/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_2_4 : mainEstimate_7550003505_1_2_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_2_4_proved

/-- mainEstimate 支 50/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_2_3 : mainEstimate_7550003505_1_2_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_2_3_proved

/-- mainEstimate 支 51/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_2_2 : mainEstimate_7550003505_1_2_2 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_2_2_proved

/-- mainEstimate 支 52/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_1_4 : mainEstimate_7550003505_1_1_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_1_4_proved

/-- mainEstimate 支 53/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_1_3 : mainEstimate_7550003505_1_1_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_1_3_proved

/-- mainEstimate 支 54/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_1_2 : mainEstimate_7550003505_1_1_2 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_1_2_proved

private theorem deltaSupply7823243247 :
    Kepler.Text.TaylorSecond.NLI6.Has1Family.DeltaSupply :=
  fun x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he =>
    (Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7823243247S3 x1 x2 x3 x4 x5 x6
      h1 h2 h3 h4 h5 h6 (by norm_num; exact h7) h8 (by norm_num; exact h9) h10
      (by norm_num; exact h11) h12).resolve_right (not_lt.mpr he)

/-- mainEstimate 支 55/109（terminal.hl 清单序）；真证接线（`t11-has1-wave0-mono-and-111-w1` + `t11-782-close-bern-w1`，标准三）. -/
theorem nliT11_7550003505_1_1_1 : mainEstimate_7550003505_1_1_1 :=
  Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7550003505_1_1_1_of_supply deltaSupply7823243247

/-- mainEstimate 支 56/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_4_4 : mainEstimate_7550003505_0_4_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_0_4_4_proved

/-- mainEstimate 支 57/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_3_4 : mainEstimate_7550003505_0_3_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_0_3_4_proved

/-- mainEstimate 支 58/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_3_3 : mainEstimate_7550003505_0_3_3 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_3_3_proved

/-- mainEstimate 支 59/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_2_4 : mainEstimate_7550003505_0_2_4 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_2_4_proved

/-- mainEstimate 支 60/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_2_3 : mainEstimate_7550003505_0_2_3 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_2_3_proved

/-- mainEstimate 支 61/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_2_2 : mainEstimate_7550003505_0_2_2 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_2_2_proved

/-- mainEstimate 支 62/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_4 : mainEstimate_7550003505_0_1_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_4_proved

/-- mainEstimate 支 63/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_3 : mainEstimate_7550003505_0_1_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_3_proved

/-- mainEstimate 支 64/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_2 : mainEstimate_7550003505_0_1_2 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_2_proved

/-- mainEstimate 支 65/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_1 : mainEstimate_7550003505_0_1_1 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_1_proved

/-- mainEstimate 支 66/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_4 : mainEstimate_7550003505_0_0_4 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_0_4_proved

/-- mainEstimate 支 67/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_3 : mainEstimate_7550003505_0_0_3 :=
  Kepler.Nli.Has140.CloseW3.mainEstimate_7550003505_0_0_3_proved

/-- mainEstimate 支 68/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_2 : mainEstimate_7550003505_0_0_2 :=
  Kepler.Nli.Has140.CloseW3.mainEstimate_7550003505_0_0_2_proved

/-- mainEstimate 支 69/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_1 : mainEstimate_7550003505_0_0_1 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_0_1_proved

/-- mainEstimate 支 70/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_0 : mainEstimate_7550003505_0_0_0 :=
  Kepler.Nli.Has140.CloseW3.mainEstimate_7550003505_0_0_0_proved

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 71/109（terminal.hl 清单序）；纯代数真证（lane
`t11-poly-math2-w1`，2026-12-01）：Gram 恒等式
`4·x1·deltaX + deltaX4² = upsX(x1,x2,x6)·upsX(x1,x3,x5)` + `upsX ≥ 48`
角点证书 ⇒ `deltaX4 = 0` 支取 `deltaX > 0`，否则 `deltaX4² > 0`. -/
theorem nliT11_5744538693 : mainEstimate_5744538693 := by
  intro x1 x2 x3 x4 x5 x6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hups : ∀ a b c : ℝ, 4 ≤ a → a ≤ 8 → 4 ≤ b → b ≤ 7 → 4 ≤ c → c ≤ 7 →
      (48 : ℝ) ≤ upsX a b c := by
    intro a b c ha ha' hb hb' hc hc'
    have hcert : upsX a b c - 48
        = (a - 4) * (2 * b + 2 * c - a - 4) + 5 * (b - 4) + (b - 4) * (7 - b)
          + 5 * (c - 4) + (c - 4) * (7 - c) + 2 * (b - 4) * (c - 4) := by
      unfold upsX; ring
    have l1 : (0 : ℝ) ≤ a - 4 := by linarith
    have l2 : (0 : ℝ) ≤ 2 * b + 2 * c - a - 4 := by linarith
    have l3 : (0 : ℝ) ≤ b - 4 := by linarith
    have l4 : (0 : ℝ) ≤ 7 - b := by linarith
    have l5 : (0 : ℝ) ≤ c - 4 := by linarith
    have l6 : (0 : ℝ) ≤ 7 - c := by linarith
    have t1 : (0 : ℝ) ≤ (a - 4) * (2 * b + 2 * c - a - 4) := mul_nonneg l1 l2
    have t2 : (0 : ℝ) ≤ (b - 4) * (7 - b) := mul_nonneg l3 l4
    have t3 : (0 : ℝ) ≤ (c - 4) * (7 - c) := mul_nonneg l5 l6
    have t4 : (0 : ℝ) ≤ (b - 4) * (c - 4) := mul_nonneg l3 l5
    linarith
  by_cases hD4 : deltaX4 x1 x2 x3 x4 x5 x6 = 0
  · -- deltaX4 = 0：Gram 恒等式 ⇒ 4·x1·deltaX = upsX·upsX ≥ 48² > 0 ⇒ deltaX > 0
    refine Or.inr ?_
    have hgram : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6
        + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
        = upsX x1 x2 x6 * upsX x1 x3 x5 := by
      unfold deltaX deltaX4 upsX; ring
    have hz2 : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 = 0 := by rw [hD4]; norm_num
    rw [hz2, add_zero] at hgram
    have hu1 := hups x1 x2 x6 h1 h1' h2 h2' h6 h6'
    have hu2 := hups x1 x3 x5 h1 h1' h3 h3' h5 h5'
    have hprod : (0 : ℝ) < upsX x1 x2 x6 * upsX x1 x3 x5 :=
      mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 48) hu1)
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 48) hu2)
    have hkey : (0 : ℝ) < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
      rw [hgram]; exact hprod
    rcases lt_trichotomy (deltaX x1 x2 x3 x4 x5 x6) 0 with hd | hd0 | hd
    · exfalso
      have hle : (4 : ℝ) * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 0 := by
        nlinarith [hd, h1]
      linarith
    · exfalso
      rw [hd0, mul_zero] at hkey
      linarith
    · exact hd
  · -- deltaX4 ≠ 0 ⇒ 0 < deltaX4² = delta4SquaredX
    refine Or.inl ?_
    unfold delta4SquaredX_t11
    exact sq_pos_of_ne_zero hD4

/-- mainEstimate 支 72/109（terminal.hl 清单序）；真证接线（`t11-782-close-bern-w1`，7 叶 Bernstein + S3，标准三）. -/
theorem nliT11_7823243247 : mainEstimate_7823243247 :=
  Kepler.Text.TaylorSecond.NLI6.Has1Family.mainEstimate_7823243247S3

/-- mainEstimate 支 73/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_9692636487 : mainEstimate_9692636487 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.Taud969.mainEstimate_9692636487_proved

/-- mainEstimate 支 74/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6877738680 : mainEstimate_6877738680 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_6877738680_proved

/-- mainEstimate 支 75/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7439076204 : mainEstimate_7439076204 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.GroupAT11.mainEstimate_7439076204_proved

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 76/109（terminal.hl 清单序）；接口预留 MATH-REDUCE：645 slab deltaY（64 顶点枚举，campaign §1.9 MATH-REDUCE）. -/
theorem nliT11_6459846571 : mainEstimate_6459846571 := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  by_cases h4lt : y4 < (3.915 : ℝ)
  · exact Or.inl h4lt
  · push_neg at h4lt
    right
    have hy5 : y5 = 2 := le_antisymm h5' h5
    have hy6 : y6 = 2 := le_antisymm h6' h6
    have hx1lo : (4 : ℝ) ≤ y1 * y1 := by nlinarith
    have hx2hi : y2 * y2 ≤ 6.3504 := by
      have hp1 : (0 : ℝ) ≤ 2.52 - y2 := by linarith
      have hp2 : (0 : ℝ) ≤ 2.52 + y2 := by linarith
      have hprod := mul_nonneg hp1 hp2
      have hexp : (2.52 - y2) * (2.52 + y2) = 6.3504 - y2 * y2 := by ring
      rw [hexp] at hprod; linarith
    have hx3hi : y3 * y3 ≤ 6.3504 := by
      have hp1 : (0 : ℝ) ≤ 2.52 - y3 := by linarith
      have hp2 : (0 : ℝ) ≤ 2.52 + y3 := by linarith
      have hprod := mul_nonneg hp1 hp2
      have hexp : (2.52 - y3) * (2.52 + y3) = 6.3504 - y3 * y3 := by ring
      rw [hexp] at hprod; linarith
    have hx4ge : (3.915 : ℝ) * 3.915 ≤ y4 * y4 := by nlinarith [h4lt]
    have hid : deltaY y1 y2 y3 y4 y5 y6
        = (y4 * y4) * (-(y1 * y1) * (y1 * y1) + (y1 * y1) * (y2 * y2)
            + (y1 * y1) * (y3 * y3) + 8 * (y1 * y1) + 4 * (y2 * y2) + 4 * (y3 * y3)
            + (-(y2 * y2) * (y3 * y3) + (-16 : ℝ)) + (-(y1 * y1) * (y4 * y4)))
          + (-(4 : ℝ)) * (y2 * y2 - y3 * y3) ^ 2 := by
      rw [hy5, hy6]
      unfold deltaY deltaX
      ring
    have hx2sum : y2 * y2 + y3 * y3 ≤ 12.7008 := by linarith
    have hPlin : y2 * y2 + y3 * y3 - y1 * y1 - y4 * y4 + 4 ≤ (-(13 / 5) : ℝ) := by
      have hx4ge' : (15.3272 : ℝ) ≤ y4 * y4 := by linarith
      linarith
    have hP1 : (y1 * y1 - 4) * (y2 * y2 + y3 * y3 - y1 * y1 - y4 * y4 + 4) ≤ 0 := by
      nlinarith [hx1lo, hPlin]
    have hxx : (y2 * y2) * (y3 * y3)
        ≥ (6.3504 : ℝ) * (y2 * y2) + 6.3504 * (y3 * y3) - 40.32758016 := by
      nlinarith [hx2hi, hx3hi]
    have hP2 : (8 : ℝ) * (y2 * y2) + 8 * (y3 * y3) - (y2 * y2) * (y3 * y3)
        - 4 * (y4 * y4) ≤ (-(3 / 100) : ℝ) := by
      have hx4ge' : (15.327225 : ℝ) ≤ y4 * y4 := by linarith
      linarith
    have hP : (-(y1 * y1) * (y1 * y1) + (y1 * y1) * (y2 * y2)
        + (y1 * y1) * (y3 * y3) + 8 * (y1 * y1) + 4 * (y2 * y2) + 4 * (y3 * y3)
        + (-(y2 * y2) * (y3 * y3) + (-16 : ℝ)) + (-(y1 * y1) * (y4 * y4)))
        ≤ (-(3 / 100) : ℝ) := by
      have hsplit : (-(y1 * y1) * (y1 * y1) + (y1 * y1) * (y2 * y2)
          + (y1 * y1) * (y3 * y3) + 8 * (y1 * y1) + 4 * (y2 * y2) + 4 * (y3 * y3)
          + (-(y2 * y2) * (y3 * y3) + (-16 : ℝ)) + (-(y1 * y1) * (y4 * y4)))
          = ((8 : ℝ) * (y2 * y2) + 8 * (y3 * y3) - (y2 * y2) * (y3 * y3) - 4 * (y4 * y4))
            + ((y1 * y1 - 4) * (y2 * y2 + y3 * y3 - y1 * y1 - y4 * y4 + 4)) := by ring
      rw [hsplit]; linarith
    rw [hid]
    have hQ : (0 : ℝ) ≤ (4 : ℝ) * (y2 * y2 - y3 * y3) ^ 2 := by positivity
    have hx4pos : (0 : ℝ) < y4 * y4 := by nlinarith [h4]
    have hpneg := mul_pos hx4pos (show (0 : ℝ) < (3 / 100 : ℝ) by norm_num)
    have hpbound := mul_le_mul_of_nonneg_right hP hx4pos.le
    linarith

/-- mainEstimate 支 77/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1008824382 : mainEstimate_1008824382 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT1008824382.mainEstimate_1008824382_proved

/-- mainEstimate 支 78/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_8875146520 : mainEstimate_8875146520 :=
  Kepler.Nli.Slim.T11_8875146520.mainEstimate_8875146520_proved

/-- mainEstimate 支 79/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1586903463 : mainEstimate_1586903463 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_1586903463_proved

/-- mainEstimate 支 80/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1948775510 : mainEstimate_1948775510 :=
  Kepler.Nli.Slim.T11_5546_1948.mainEstimate_1948775510_proved

/-- mainEstimate 支 81/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5708641738 : mainEstimate_5708641738 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5708641738_proved

/-- mainEstimate 支 82/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2565248885 : mainEstimate_2565248885 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2565248885.mainEstimate_2565248885_proved

/-- mainEstimate 支 83/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5429238960 : mainEstimate_5429238960 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5429238960_proved

/-- mainEstimate 支 84/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2320951108 : mainEstimate_2320951108 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT2320951108.mainEstimate_2320951108_proved

/-- mainEstimate 支 85/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7997589055 : mainEstimate_7997589055 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT7997589055.mainEstimate_7997589055_proved

/-- mainEstimate 支 86/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5546286427 : mainEstimate_5546286427 :=
  Kepler.Nli.Slim.T11_5546_1948.mainEstimate_5546286427_proved

/-- mainEstimate 支 87/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7903347843 : mainEstimate_7903347843 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT7903347843.mainEstimate_7903347843_proved

/-- mainEstimate 支 88/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_3665919985 : mainEstimate_3665919985 :=
  Kepler.Nli.Slim.T11_3665919985.mainEstimate_3665919985_proved

/-- mainEstimate 支 89/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6601228004 : mainEstimate_6601228004 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.Taud660.mainEstimate_6601228004_proved

/-- Verbatim copy of goal 1 of `Kepler.Interval.Cases.C3078028960Goals`. -/
private def nliT11_glue_g_C3078028960_1 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.add (.add (.sub (.sub (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 4))) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))))

private def nliT11_glue_g_C3078028960_2 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.add (.mul (.const ⟨1, 0⟩) (.const ⟨20, 0⟩)) (.mul (.sub (.sub (.sub (.sub (.add (.add (.mul (.mul (.var 0) (.var 3)) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))) (.mul (.mul (.var 1) (.var 4)) (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 2) (.var 5)) (.sub (.add (.add (.sub (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.var 4))) (.mul (.mul (.var 0) (.var 1)) (.var 5))) (.mul (.mul (.var 3) (.var 4)) (.var 5))) (.neg (.const ⟨1, 0⟩)))))

private theorem nliT11_glue_goals_C3078028960 : Kepler.Interval.Cases.C3078028960Goals = [Kepler.Interval.DisjGoal.pos nliT11_glue_g_C3078028960_1, Kepler.Interval.DisjGoal.pos nliT11_glue_g_C3078028960_2] := rfl

private theorem nliT11_glue_eval_g_C3078028960_1v (y1 y2 y3 y4 y5 y6 : ℝ) :
    (nliT11_glue_g_C3078028960_1).evalReal ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = -Kepler.Text.deltaX1_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  dsimp only [nliT11_glue_g_C3078028960_1, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX1_t11, Kepler.Text.deltaX]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

private theorem nliT11_glue_eval_g_C3078028960_2v (y1 y2 y3 y4 y5 y6 : ℝ) :
    (nliT11_glue_g_C3078028960_2).evalReal ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) - (20 : ℝ) := by
  dsimp only [nliT11_glue_g_C3078028960_2, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX1_t11, Kepler.Text.deltaX]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

/-- mainEstimate 支 90/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_3078028960 : mainEstimate_3078028960 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C3078028960Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨16457482529, -30⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  obtain ⟨g, hg, hge⟩ := Kepler.Interval.Cases.C3078028960_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [nliT11_glue_goals_C3078028960] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_C3078028960_1v] at hge
    refine Or.inl ?_
    show Kepler.Text.deltaX1_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
    linarith
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_C3078028960_2v] at hge
    refine Or.inr ?_
    show (20 : ℝ) < Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    linarith

/-- mainEstimate 支 91/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1347067436 : mainEstimate_1347067436 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_1347067436_proved

/-- mainEstimate 支 92/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2314572187 : mainEstimate_2314572187 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_2314572187_proved

/-- mainEstimate 支 93/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7796879304 : mainEstimate_7796879304 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_7796879304_proved

/-- mainEstimate 支 94/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6789182745 : mainEstimate_6789182745 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT6789182745.mainEstimate_6789182745_proved

/-- mainEstimate 支 95/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4887115291 : mainEstimate_4887115291 :=
  Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT4887115291.mainEstimate_4887115291_proved

/-- mainEstimate 支 96/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7175074394 : mainEstimate_7175074394 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.GroupAT11.mainEstimate_7175074394_proved

/-- Verbatim copy of goal 1 of `Kepler.Interval.Cases.C2485876245bGoals`. -/
private def nliT11_glue_g_C2485876245b_1 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.mul (.add (.sub (.add (.add (.sub (.mul (.neg (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.mul (.var 4) (.var 5))) (.mul (.var 0) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.neg (.const ⟨1, 0⟩))))

private def nliT11_glue_g_C2485876245b_2 : Kepler.Interval.IExpr 6 := (.sub (.const ⟨0, 0⟩) (.sub (.sub (.sub (.sub (.add (.add (.mul (.mul (.var 0) (.var 3)) (.add (.add (.sub (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))) (.mul (.mul (.var 1) (.var 4)) (.add (.sub (.add (.add (.sub (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 2) (.var 5)) (.sub (.add (.add (.sub (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)))) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.var 4))) (.mul (.mul (.var 0) (.var 1)) (.var 5))) (.mul (.mul (.var 3) (.var 4)) (.var 5))))

private theorem nliT11_glue_goals_C2485876245b : Kepler.Interval.Cases.C2485876245bGoals = [Kepler.Interval.DisjGoal.pos nliT11_glue_g_C2485876245b_1, Kepler.Interval.DisjGoal.pos nliT11_glue_g_C2485876245b_2] := rfl

private theorem nliT11_glue_eval_g_C2485876245b_1v (y1 y2 y3 y4 y5 y6 : ℝ) :
    (nliT11_glue_g_C2485876245b_1).evalReal ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  dsimp only [nliT11_glue_g_C2485876245b_1, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4, Kepler.Text.deltaX]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

private theorem nliT11_glue_eval_g_C2485876245b_2v (y1 y2 y3 y4 y5 y6 : ℝ) :
    (nliT11_glue_g_C2485876245b_2).evalReal ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] = -Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  dsimp only [nliT11_glue_g_C2485876245b_2, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4, Kepler.Text.deltaX]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.empty_val']
  all_goals ring

/-- mainEstimate 支 97/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2485876245b : mainEstimate_2485876245b := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C2485876245bBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9728208299, -30⟩, ⟨27274760317, -30⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  obtain ⟨g, hg, hge⟩ := Kepler.Interval.Cases.C2485876245b_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [nliT11_glue_goals_C2485876245b] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_C2485876245b_1v] at hge
    refine Or.inl ?_
    exact hge
  · simp only [Kepler.Interval.DisjGoal.eval] at hge
    rw [nliT11_glue_eval_g_C2485876245b_2v] at hge
    refine Or.inr ?_
    show Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
    linarith

/-- mainEstimate 支 98/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2485876245a : mainEstimate_2485876245a := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C2485876245aExpr).evalReal ρ
        = Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C2485876245aExpr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C2485876245aBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨9, 0⟩, ⟨27274760317, -30⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C2485876245a_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  exact hpos

/-- mainEstimate 支 99/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4559601669b : mainEstimate_4559601669b := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C4559601669bExpr).evalReal ρ
        = -(Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C4559601669bExpr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C4559601669bBox ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C4559601669b_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- mainEstimate 支 100/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4559601669 : mainEstimate_4559601669 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C4559601669Expr).evalReal ρ
        = -(Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C4559601669Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C4559601669Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨16457482529, -30⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C4559601669_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

/-- mainEstimate 支 101/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1117202051 : mainEstimate_1117202051 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C1117202051Expr).evalReal ρ
        = -(Kepler.Text.deltaX4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C1117202051Expr, Kepler.Interval.IExpr.evalReal, Kepler.Text.deltaX4]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C1117202051Box ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] := by
    intro i
    fin_cases i
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y1 * y1)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h1l, h1h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y2 * y2)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h2l, h2h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y3 * y3)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h3l, h3h]
    · show (⟨⟨9728208299, -30⟩, ⟨2432052075, -28⟩⟩ : Kepler.Interval.DInterval).mem (y4 * y4)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h4l, h4h]
    · show (⟨⟨4, 0⟩, ⟨213084065, -25⟩⟩ : Kepler.Interval.DInterval).mem (y5 * y5)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h5l, h5h]
    · show (⟨⟨4, 0⟩, ⟨4, 0⟩⟩ : Kepler.Interval.DInterval).mem (y6 * y6)
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;> nlinarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C1117202051_pos ![y1 * y1, y2 * y2, y3 * y3, y4 * y4, y5 * y5, y6 * y6] hmem
  rw [heval] at hpos
  have hc : (0 : ℝ) < -Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := hpos
  show Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < (0 : ℝ)
  linarith

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 102/109（terminal.hl 清单序）；接口预留 MATH-REDUCE：num1 顶点极小 +52.512319（campaign §1.9 MATH-REDUCE）. -/
theorem nliT11_6843920790 : mainEstimate_6843920790 := by
  intro e1 e2 e3 a2 b2 c2 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have harc : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := by
    have ht : Real.cos (Real.pi / 2 - 0.32) = Real.sin 0.32 := by
      rw [Real.cos_pi_div_two_sub]
    have hsin : Real.sin 0.32 < (1 / 3 : ℝ) := by
      have h1s : Real.sin 0.32 < 0.32 := Real.sin_lt (by norm_num)
      linarith
    have harg : Real.cos (Real.pi / 2 - 0.32) < (1 / 3 : ℝ) := by rw [ht]; exact hsin
    have hlt : Real.arccos (1 / 3 : ℝ) < Real.arccos (Real.cos (Real.pi / 2 - 0.32)) :=
      Real.arccos_lt_arccos (Real.neg_one_le_cos _) harg (by norm_num)
    rwa [Real.arccos_cos (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_pos])] at hlt
  have hsol : sol0 / Real.pi < 1 / 5 := by
    have h1 : sol0 < 0.615 := by
      have h2 : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := harc
      unfold sol0
      linarith [Real.pi_lt_d2]
    have h3 : (0.615 : ℝ) / Real.pi < 1 / 5 := by
      rw [div_lt_iff₀ hpi0]
      nlinarith [Real.pi_gt_d2]
    exact lt_trans (div_lt_div_of_pos_right h1 hpi0) h3
  have h1u : e1 ≤ 1.2 := by linarith
  have h2u : e2 ≤ 1.2 := by linarith
  have h3u : e3 ≤ 1.2 := by linarith
  have h4lo : (2.5 : ℝ) ≤ a2 := by
    have hh : (2.5 : ℝ) ≤ ((2 : ℝ) / h0) ^ 2 := by norm_num [h0]
    linarith
  have h4hi : a2 ≤ 9.0601 := by
    have hh : (((3.01 : ℝ) ^ 2) : ℝ) = 9.0601 := by norm_num
    linarith
  have h5lo : (5.66 : ℝ) ≤ b2 := by
    have hh : (((2.38 : ℝ) ^ 2) : ℝ) = 5.6644 := by norm_num
    linarith
  have h6lo : (5.66 : ℝ) ≤ c2 := by
    have hh : (((2.38 : ℝ) ^ 2) : ℝ) = 5.6644 := by norm_num
    linarith
  set A : ℝ := a2 * (16 - a2) with hAdef
  set C : ℝ := a2 * (b2 + c2 - 16) with hCdef
  set D : ℝ := a2 * (b2 - 8) - 8 * (b2 - c2) with hDdef
  have hdecomp : num1 e1 e2 e3 a2 b2 c2
      = 4 * (A * e1 + C * e3 + D * (e2 - e3)) := by
    rw [hAdef, hCdef, hDdef]; unfold num1; ring
  have hA : 0 < A := by rw [hAdef]; nlinarith
  have hdlo : (-1 / 5 : ℝ) ≤ e2 - e3 := by linarith
  have hdhi : e2 - e3 ≤ 1 / 5 := by linarith
  have hq1 : 0 ≤ C → 0 < A + C - (1 / 5) * D := by
    intro hC
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  have hq2 : 0 ≤ C → D < 0 → 0 < A + C + (1 / 5) * D := by
    intro hC hD
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  have hq3 : C < 0 → 0 ≤ D → 0 < A + (6 / 5) * C - (1 / 5) * D := by
    intro hC hD
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  have hq4 : C < 0 → D < 0 → 0 < A + (6 / 5) * C + (1 / 5) * D := by
    intro hC hD
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  rw [hdecomp]
  by_cases hC : 0 ≤ C
  · by_cases hD : 0 ≤ D
    · have := hq1 hC; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD]
    · push_neg at hD
      have := hq2 hC hD; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD.le]
  · push_neg at hC
    by_cases hD : 0 ≤ D
    · have := hq3 hC hD; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD]
    · push_neg at hD
      have := hq4 hC hD; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD.le]

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 103/109（terminal.hl 清单序）；接口预留 MATH-REDUCE：num1 顶点极小 +11.734635（campaign §1.9 MATH-REDUCE）. -/
theorem nliT11_4828966562 : mainEstimate_4828966562 := by
  intro e1 e2 e3 a2 b2 c2 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have harc : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := by
    have ht : Real.cos (Real.pi / 2 - 0.32) = Real.sin 0.32 := by
      rw [Real.cos_pi_div_two_sub]
    have hsin : Real.sin 0.32 < (1 / 3 : ℝ) := by
      have h1s : Real.sin 0.32 < 0.32 := Real.sin_lt (by norm_num)
      linarith
    have harg : Real.cos (Real.pi / 2 - 0.32) < (1 / 3 : ℝ) := by rw [ht]; exact hsin
    have hlt : Real.arccos (1 / 3 : ℝ) < Real.arccos (Real.cos (Real.pi / 2 - 0.32)) :=
      Real.arccos_lt_arccos (Real.neg_one_le_cos _) harg (by norm_num)
    rwa [Real.arccos_cos (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_pos])] at hlt
  have hsol : sol0 / Real.pi < 1 / 5 := by
    have h1 : sol0 < 0.615 := by
      have h2 : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := harc
      unfold sol0
      linarith [Real.pi_lt_d2]
    have h3 : (0.615 : ℝ) / Real.pi < 1 / 5 := by
      rw [div_lt_iff₀ hpi0]
      nlinarith [Real.pi_gt_d2]
    exact lt_trans (div_lt_div_of_pos_right h1 hpi0) h3
  have h1u : e1 ≤ 1.2 := by linarith
  have h2u : e2 ≤ 1.2 := by linarith
  have h3u : e3 ≤ 1.2 := by linarith
  have h4lo : (2.5 : ℝ) ≤ a2 := by
    have hh : (2.5 : ℝ) ≤ ((2 : ℝ) / h0) ^ 2 := by norm_num [h0]
    linarith
  have h4hi : a2 ≤ 6.3504 := by
    have hh : (((2 : ℝ) * h0) ^ 2 : ℝ) = 6.3504 := by norm_num [h0]
    rw [hh] at h4'; exact h4'
  have h5lo : (2.5 : ℝ) ≤ b2 := by
    have hh : (2.5 : ℝ) ≤ ((2 : ℝ) / h0) ^ 2 := by norm_num [h0]
    linarith
  have h5hi : b2 ≤ 9.0601 := by
    have hh : (((3.01 : ℝ) ^ 2) : ℝ) = 9.0601 := by norm_num
    rw [hh] at h5'; exact h5'
  have h6lo : (5.6644 : ℝ) ≤ c2 := by
    have hh : (((2.38 : ℝ) ^ 2) : ℝ) = 5.6644 := by norm_num
    rw [hh] at h6; exact h6
  have h6hi : c2 ≤ (16.0 : ℝ) := h6'
  have hdecomp : num1 e1 e2 e3 a2 b2 c2
      = 4 * (a2 * (16 - a2) * e1
             + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
             + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3) := by
    unfold num1; ring
  have hA : 0 < a2 * (16 - a2) := by nlinarith
  -- G4 : A + (6/5)·C > 0 on the whole box (pure linear separation).
  have hG4 : (0 : ℝ) < a2 * (16 - a2) + (6 / 5) * (a2 * (b2 + c2 - 16)) := by
    have hinner : (0 : ℝ) < 6 * b2 + 6 * c2 - 5 * a2 - 16 := by linarith
    have hprod := mul_pos (show (0 : ℝ) < a2 by linarith) hinner
    have hconv : (5 : ℝ) * (a2 * (16 - a2) + (6 / 5) * (a2 * (b2 + c2 - 16)))
        = a2 * (6 * b2 + 6 * c2 - 5 * a2 - 16) := by ring
    linarith
  -- G2 : A + (6/5)·C − (1/5)·D > 0 on the whole box.
  have hG2 : (0 : ℝ) < a2 * (16 - a2) + (6 / 5) * (a2 * (b2 + c2 - 16))
      - (1 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by
    nlinarith [h4lo, h4hi, h5lo, h5hi, h6lo, h6hi]
  -- G3 : A + C + (1/5)·D > 0 on the whole box.
  have hG3 : (0 : ℝ) < a2 * (16 - a2) + (a2 * (b2 + c2 - 16))
      + (1 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by
    nlinarith [h4lo, h4hi, h5lo, h5hi, h6lo, h6hi]
  -- case split on sign of D, then on sign of (C − D); num1 is affine in the
  -- e's, so the e-box minimum sits at the case-appropriate vertex
  by_cases hD : (0 : ℝ) ≤ a2 * (b2 - 8) - 8 * (b2 - c2)
  · by_cases hDC : (a2 * (b2 - 8) - 8 * (b2 - c2)) ≤ (a2 * (b2 + c2 - 16))
    · -- D ≥ 0, C ≥ D: A·e1 ≥ A, D·e2 ≥ 0, (C−D)·e3 ≥ 0; sum ≥ A > 0
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2 ≥ 0 := by nlinarith [hD, h2]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 ≥ 0 := by
        nlinarith [hDC, h3]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith
    · -- D ≥ 0, C < D: A·e1 ≥ A, D·e2 ≥ D, (C−D)·e3 ≥ (6/5)(C−D); sum ≥ G2
      push_neg at hDC
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          ≥ a2 * (b2 - 8) - 8 * (b2 - c2) := by nlinarith [hD, h2]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3
          ≥ (6 / 5) * (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) := by
        nlinarith [hDC, h3u]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith
  · push_neg at hD
    by_cases hDC : (a2 * (b2 - 8) - 8 * (b2 - c2)) ≤ (a2 * (b2 + c2 - 16))
    · -- D < 0, C ≥ D: A·e1 ≥ A, D·e2 ≥ (6/5)D, (C−D)·e3 ≥ C−D; sum ≥ G3
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          ≥ (6 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by nlinarith [hD, h2u]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3
          ≥ a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2)) := by nlinarith [hDC, h3]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith
    · -- D < 0, C < D: A·e1 ≥ A, D·e2 ≥ (6/5)D, (C−D)·e3 ≥ (6/5)(C−D); sum ≥ G4
      push_neg at hDC
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          ≥ (6 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by nlinarith [hD, h2u]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3
          ≥ (6 / 5) * (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) := by
        nlinarith [hDC, h3u]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 104/109（terminal.hl 清单序）；纯代数真证（lane
`t11-poly-math2-w1`，2026-12-01）：`lt_trichotomy` 消去 `num1 = 0`——恒等式
`(x4 − a_lo)·dnum1 = (num1(x4) − num1(a_lo))/4 − e1·(x4 − a_lo)²` 配
`num1(a_lo) > 0`（`num1(a_lo)` 对 `x5,x6` 单调下降 + e-顶点界 5.508，
保守 `e ≤ 1.2`）⇒ `dnum1 < 0`. -/
theorem nliT11_1834976363 : mainEstimate_1834976363 := by
  intro x1 x2 x3 x4 x5 x6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  rcases lt_trichotomy (num1 x1 x2 x3 x4 x5 x6) 0 with hn | hz | hp
  · exact Or.inr (Or.inl hn)
  · right; right
    set A : ℝ := ((2 : ℝ) / h0) ^ 2 with hAdef
    -- sol0 / π < 1/5（同文件 nliT11_6843920790 已证模板，逐字复用）
    have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
    have harc : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := by
      have ht : Real.cos (Real.pi / 2 - 0.32) = Real.sin 0.32 := by
        rw [Real.cos_pi_div_two_sub]
      have hsin : Real.sin 0.32 < (1 / 3 : ℝ) := by
        have h1s : Real.sin 0.32 < 0.32 := Real.sin_lt (by norm_num)
        linarith
      have harg : Real.cos (Real.pi / 2 - 0.32) < (1 / 3 : ℝ) := by rw [ht]; exact hsin
      have hlt : Real.arccos (1 / 3 : ℝ) < Real.arccos (Real.cos (Real.pi / 2 - 0.32)) :=
        Real.arccos_lt_arccos (Real.neg_one_le_cos _) harg (by norm_num)
      rwa [Real.arccos_cos (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_pos])] at hlt
    have hsol : sol0 / Real.pi < 1 / 5 := by
      have h1 : sol0 < 0.615 := by
        have h2 : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := harc
        unfold sol0
        linarith [Real.pi_lt_d2]
      have h3 : (0.615 : ℝ) / Real.pi < 1 / 5 := by
        rw [div_lt_iff₀ hpi0]
        nlinarith [Real.pi_gt_d2]
      exact lt_trans (div_lt_div_of_pos_right h1 hpi0) h3
    have h1u : x1 ≤ 1.2 := by linarith
    have h2u : x2 ≤ 1.2 := by linarith
    have h3u : x3 ≤ 1.2 := by linarith
    -- (i) num1 在 a_lo 处恒正：对 (x5,x6) 偏差单调下降 + e-顶点负常数
    have hApos : (0 : ℝ) < num1 x1 x2 x3 A x5 x6 := by
      have hdec : num1 x1 x2 x3 A x5 x6
          = -4 * (x1 * (A * A - 16 * A)
            + x2 * (x5 * (8 - A) - 8 * x6 + 8 * A)
            + x3 * (-8 * x5 + (8 - A) * x6 + 8 * A)) := by
        unfold num1; ring
      have hmono : x1 * (A * A - 16 * A)
            + x2 * (x5 * (8 - A) - 8 * x6 + 8 * A)
            + x3 * (-8 * x5 + (8 - A) * x6 + 8 * A)
          = x1 * (A * A - 16 * A) + A * (8 - A) * (x2 + x3)
            + (x5 - A) * (x2 * (8 - A) - 8 * x3)
            + (x6 - A) * ((8 - A) * x3 - 8 * x2) := by
        ring
      have hA8nn : (0 : ℝ) ≤ 8 - A := by rw [hAdef]; norm_num [h0]
      have hA16p : (0 : ℝ) < 16 * A - A * A := by rw [hAdef]; norm_num [h0]
      have hA8p : (0 : ℝ) < A * (8 - A) := by rw [hAdef]; norm_num [h0]
      have habr : (8 - A) * 1.2 - 8 < 0 := by rw [hAdef]; norm_num [h0]
      have hfin : A * A - 16 * A + A * (8 - A) * 2.4 < 0 := by
        rw [hAdef]; norm_num [h0]
      have hb5 : x2 * (8 - A) - 8 * x3 ≤ 0 := by
        have m2 : x2 * (8 - A) ≤ 1.2 * (8 - A) :=
          mul_le_mul_of_nonneg_right h2u hA8nn
        linarith
      have hb6 : (8 - A) * x3 - 8 * x2 ≤ 0 := by
        have m3 : (8 - A) * x3 ≤ (8 - A) * 1.2 :=
          mul_le_mul_of_nonneg_left h3u hA8nn
        linarith
      have hp5 : (x5 - A) * (x2 * (8 - A) - 8 * x3) ≤ 0 := by
        have n5 : (0 : ℝ) ≤ x5 - A := sub_nonneg.mpr h5
        have n6 : (0 : ℝ) ≤ -(x2 * (8 - A) - 8 * x3) := by linarith [hb5]
        have hmul := mul_nonneg n5 n6
        nlinarith [hmul]
      have hp6 : (x6 - A) * ((8 - A) * x3 - 8 * x2) ≤ 0 := by
        have n5 : (0 : ℝ) ≤ x6 - A := sub_nonneg.mpr h6
        have n6 : (0 : ℝ) ≤ -((8 - A) * x3 - 8 * x2) := by linarith [hb6]
        have hmul := mul_nonneg n5 n6
        nlinarith [hmul]
      have p1 : x1 * (A * A - 16 * A) ≤ A * A - 16 * A := by
        have hp0 : (0 : ℝ) ≤ (x1 - 1) * (16 * A - A * A) :=
          mul_nonneg (sub_nonneg.mpr h1) (le_of_lt hA16p)
        linarith [hp0]
      have h23 : x2 + x3 ≤ 2.4 := by linarith
      have p2 : A * (8 - A) * (x2 + x3) ≤ A * (8 - A) * 2.4 :=
        mul_le_mul_of_nonneg_left h23 (le_of_lt hA8p)
      have hneg : x1 * (A * A - 16 * A)
          + x2 * (x5 * (8 - A) - 8 * x6 + 8 * A)
          + x3 * (-8 * x5 + (8 - A) * x6 + 8 * A) < 0 := by
        rw [hmono]
        linarith [p1, p2, hp5, hp6, hfin]
      rw [hdec]
      linarith
    -- (ii) 恒等式 + num1(a_lo) > 0 ⇒ num1 = 0 时 dnum1 < 0
    have hid : (x4 - A) * dnum1 x1 x2 x3 x4 x5 x6
        = (num1 x1 x2 x3 x4 x5 x6 - num1 x1 x2 x3 A x5 x6) / 4
          - x1 * (x4 - A) ^ 2 := by
      unfold num1 dnum1; ring
    rw [hz] at hid
    have hU : (0 : ℝ) ≤ x1 * (x4 - A) ^ 2 := by
      have h1p : (0 : ℝ) ≤ x1 := by linarith
      exact mul_nonneg h1p (sq_nonneg (x4 - A))
    have hprod : (x4 - A) * dnum1 x1 x2 x3 x4 x5 x6 < 0 := by
      linarith [hid, hApos, hU]
    have hxgt : (0 : ℝ) < x4 - A := by
      rcases lt_trichotomy (x4 - A) 0 with hc | hc0 | hc
      · exact absurd hc (by linarith)
      · exact absurd hc0 (by intro he; rw [he] at hprod; linarith)
      · exact hc
    rcases lt_trichotomy (dnum1 x1 x2 x3 x4 x5 x6) 0 with hd1 | hd0 | hd2
    · exact hd1
    · exfalso
      rw [hd0, mul_zero] at hprod
      linarith
    · exfalso
      have hpnn : (0 : ℝ) ≤ (x4 - A) * dnum1 x1 x2 x3 x4 x5 x6 :=
        mul_nonneg (le_of_lt hxgt) (le_of_lt hd2)
      linarith
  · exact Or.inl hp

/-- mainEstimate 支 105/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_9563139965_f : mainEstimate_9563139965_f :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_f_proved

/-- mainEstimate 支 106/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_9563139965_e : mainEstimate_9563139965_e :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_e_proved

/-- mainEstimate 支 107/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_9563139965_d : mainEstimate_9563139965_d :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_d_proved

/-- mainEstimate 支 108/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_5691615370 : mainEstimate_5691615370 :=
  Kepler.Nli5691615370.mainEstimate_5691615370_proved

/-- mainEstimate 支 109/109（terminal.hl 清单序）；接口预留 补粘：证书在库 Cases.C4717061266（补粘合引理）. -/
theorem nliT11_4717061266 : mainEstimate_4717061266 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h0v : (2 : ℝ) * h0 = (2.52 : ℝ) := by norm_num [h0]
  simp only [h0v] at h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have heval : ∀ ρ : Fin 6 → ℝ,
      (Kepler.Interval.Cases.C4717061266Expr).evalReal ρ
        = deltaY (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
    intro ρ
    dsimp only [Kepler.Interval.Cases.C4717061266Expr, Kepler.Interval.IExpr.evalReal,
      deltaY, deltaX]
    simp only [Kepler.Interval.Dyadic.toReal_int]
    ring
  have hmem : Kepler.Interval.boxMem Kepler.Interval.Cases.C4717061266Box
      ![y1, y2, y3, y4, y5, y6] := by
    intro i
    fin_cases i
    · show (⟨⟨2, 0⟩, ⟨2705829397, -30⟩⟩ : Kepler.Interval.DInterval).mem y1
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        linarith [h1l, h1h]
    · show (⟨⟨2, 0⟩, ⟨2705829397, -30⟩⟩ : Kepler.Interval.DInterval).mem y2
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        linarith [h2l, h2h]
    · show (⟨⟨2, 0⟩, ⟨2705829397, -30⟩⟩ : Kepler.Interval.DInterval).mem y3
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        linarith [h3l, h3h]
    · show (⟨⟨2, 0⟩, ⟨2705829397, -30⟩⟩ : Kepler.Interval.DInterval).mem y4
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        linarith [h4l, h4h]
    · show (⟨⟨2, 0⟩, ⟨2705829397, -30⟩⟩ : Kepler.Interval.DInterval).mem y5
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        linarith [h5l, h5h]
    · show (⟨⟨2, 0⟩, ⟨2705829397, -30⟩⟩ : Kepler.Interval.DInterval).mem y6
      constructor <;> rw [Kepler.Interval.Dyadic.toReal_def] <;> norm_num <;>
        linarith [h6l, h6h]
  have hpos := Kepler.Interval.Cases.C4717061266_pos ![y1, y2, y3, y4, y5, y6] hmem
  rw [heval] at hpos
  exact hpos

/-- 中层骨架 3：HOL `main_nonlinear_terminal_v11`（terminal.hl:24-44；
LocalAuto1.lean:975 `sorry` 型 opaque def）接口分量本体。
可见盒形锚 = `LocalAnchors.MainNonlinearTerminalV11`（`2 ≤ y1..y3 ≤ 2*h0 ∧
cstab ≤ y4 ≤ 3.915 ∧ y5 = y6 = 2`）；消费链 `JEJTVGB_p16_discharged`（装配层出口）→
`lp_main_estimate`（LocalAuto16.lean:180-195）已就位。
资产状态：**真缺口（语句级）** + deferred-compute（证书级）——155 定义
闭包 B=112/124 为展开式资产。
-- NEEDS: ①terminal.hl 本体按 109 条清单展开（取代 LA1 opaque def）；
②109 条逐条证书（`4717061266` 在库 Cases.C4717061266，补粘合）。 -/
theorem nliMainNonlinearTerminalV11 : main_nonlinear_terminal_v11 := by
  intro id hid
  unfold mainNonlinearTerminalV11Ids_t11 at hid
  simp only [List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact nliT11_2125338128
  rcases hid with rfl | hid
  · exact nliT11_2445657182
  rcases hid with rfl | hid
  · exact nliT11_9096461391
  rcases hid with rfl | hid
  · exact nliT11_8495326405
  rcases hid with rfl | hid
  · exact nliT11_OMKYNLT_3336871894
  rcases hid with rfl | hid
  · exact nliT11_5541487347
  rcases hid with rfl | hid
  · exact nliT11_6833979866
  rcases hid with rfl | hid
  · exact nliT11_4010906068
  rcases hid with rfl | hid
  · exact nliT11_7881254908
  rcases hid with rfl | hid
  · exact nliT11_5026777310a
  rcases hid with rfl | hid
  · exact nliT11_5405130650
  rcases hid with rfl | hid
  · exact nliT11_3603097872
  rcases hid with rfl | hid
  · exact nliT11_2468307358
  rcases hid with rfl | hid
  · exact nliT11_2171548893
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_top_issue
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_issue_cayleyR
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_issue_cayleytr
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_issue_cayleytr0
  rcases hid with rfl | hid
  · exact nliT11_4680581274_2x
  rcases hid with rfl | hid
  · exact nliT11_4680581274_1x
  rcases hid with rfl | hid
  · exact nliT11_5550839403_delta
  rcases hid with rfl | hid
  · exact nliT11_5550839403
  rcases hid with rfl | hid
  · exact nliT11_8405387449
  rcases hid with rfl | hid
  · exact nliT11_9368433105
  rcases hid with rfl | hid
  · exact nliT11_5557288534_delta
  rcases hid with rfl | hid
  · exact nliT11_5557288534
  rcases hid with rfl | hid
  · exact nliT11_1348932091_delta
  rcases hid with rfl | hid
  · exact nliT11_1348932091
  rcases hid with rfl | hid
  · exact nliT11_2073661826
  rcases hid with rfl | hid
  · exact nliT11_6184614449
  rcases hid with rfl | hid
  · exact nliT11_5202826650_a
  rcases hid with rfl | hid
  · exact nliT11_4821120729
  rcases hid with rfl | hid
  · exact nliT11_8631418063
  rcases hid with rfl | hid
  · exact nliT11_8346775862
  rcases hid with rfl | hid
  · exact nliT11_6762190381
  rcases hid with rfl | hid
  · exact nliT11_7550003505_4_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_3_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_3_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_3_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_2_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_2_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_2_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_2_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_2_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_2_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_1
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_2_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_2_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_2_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_1
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_1
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_0
  rcases hid with rfl | hid
  · exact nliT11_5744538693
  rcases hid with rfl | hid
  · exact nliT11_7823243247
  rcases hid with rfl | hid
  · exact nliT11_9692636487
  rcases hid with rfl | hid
  · exact nliT11_6877738680
  rcases hid with rfl | hid
  · exact nliT11_7439076204
  rcases hid with rfl | hid
  · exact nliT11_6459846571
  rcases hid with rfl | hid
  · exact nliT11_1008824382
  rcases hid with rfl | hid
  · exact nliT11_8875146520
  rcases hid with rfl | hid
  · exact nliT11_1586903463
  rcases hid with rfl | hid
  · exact nliT11_1948775510
  rcases hid with rfl | hid
  · exact nliT11_5708641738
  rcases hid with rfl | hid
  · exact nliT11_2565248885
  rcases hid with rfl | hid
  · exact nliT11_5429238960
  rcases hid with rfl | hid
  · exact nliT11_2320951108
  rcases hid with rfl | hid
  · exact nliT11_7997589055
  rcases hid with rfl | hid
  · exact nliT11_5546286427
  rcases hid with rfl | hid
  · exact nliT11_7903347843
  rcases hid with rfl | hid
  · exact nliT11_3665919985
  rcases hid with rfl | hid
  · exact nliT11_6601228004
  rcases hid with rfl | hid
  · exact nliT11_3078028960
  rcases hid with rfl | hid
  · exact nliT11_1347067436
  rcases hid with rfl | hid
  · exact nliT11_2314572187
  rcases hid with rfl | hid
  · exact nliT11_7796879304
  rcases hid with rfl | hid
  · exact nliT11_6789182745
  rcases hid with rfl | hid
  · exact nliT11_4887115291
  rcases hid with rfl | hid
  · exact nliT11_7175074394
  rcases hid with rfl | hid
  · exact nliT11_2485876245b
  rcases hid with rfl | hid
  · exact nliT11_2485876245a
  rcases hid with rfl | hid
  · exact nliT11_4559601669b
  rcases hid with rfl | hid
  · exact nliT11_4559601669
  rcases hid with rfl | hid
  · exact nliT11_1117202051
  rcases hid with rfl | hid
  · exact nliT11_6843920790
  rcases hid with rfl | hid
  · exact nliT11_4828966562
  rcases hid with rfl | hid
  · exact nliT11_1834976363
  rcases hid with rfl | hid
  · exact nliT11_9563139965_f
  rcases hid with rfl | hid
  · exact nliT11_9563139965_e
  rcases hid with rfl | hid
  · exact nliT11_9563139965_d
  rcases hid with rfl | hid
  · exact nliT11_5691615370
  rcases hid with rfl | hid
  · exact nliT11_4717061266
  cases hid

/-! #### 分量 4/6 `LpIneqs`（127 条；the_main_statement.hl:29-45） -/

/-! **直挂债拆条（direct-split-w1，2026-11-30）——分量 4/6 `nliLpIneqs` 的
127 条 per-id 子债。陈述 = `CertifiedIneqHolds "<id>"`（= `lpIneqProp`，查表
`lpIneqTable`（LpIneqProps.lean:1471，127 键 rfl 钉死）命中键；
`lpIneqs_domain_covered` 真证 `False` 回落对 LP 域不可达——每条都是注册表真实
语句，禁 True 占位）。id 顺序 = `lpIneqsIds`（IdLists.lean:484-611）。28 条
kcblrqc 共享 id（IdLists.lean:680-684）亦在本块内逐键具名。 -/
/-- lpIneqTable 键 "<id>"（lpIneqsIds[0]）。 -/
theorem nliLp_6184614449 : CertifiedIneqHolds "6184614449" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6184614449" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact nliT11_6184614449 y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[1]）。T11 同 id 共享证明（`nliT11_4821120729`，
盒/结论逐字同；2026-12-01 义务图 `existing_proof_candidate` 落地）。 -/
theorem nliLp_4821120729 : CertifiedIneqHolds "4821120729" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4821120729" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact nliT11_4821120729 y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[2]）。T11 同 id 共享证明（`nliT11_8631418063`）。 -/
theorem nliLp_8631418063 : CertifiedIneqHolds "8631418063" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8631418063" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact nliT11_8631418063 y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[3]）。T11 同 id 共享证明（`nliT11_8346775862`）。 -/
theorem nliLp_8346775862 : CertifiedIneqHolds "8346775862" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8346775862" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact nliT11_8346775862 y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[4]）。T11 同 id 共享证明（`nliT11_6762190381`，lp-t11-shared 模板）。 -/
theorem nliLp_6762190381 : CertifiedIneqHolds "6762190381" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6762190381" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact nliT11_6762190381 y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[5]）。 -/
theorem nliLp_3137600529 : CertifiedIneqHolds "3137600529" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3137600529

/-- lpIneqTable 键 "<id>"（lpIneqsIds[6]）。 -/
theorem nliLp_6284721194 : CertifiedIneqHolds "6284721194" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6284721194

/-- lpIneqTable 键 "<id>"（lpIneqsIds[7]）。 -/
theorem nliLp_9185711902 : CertifiedIneqHolds "9185711902" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9185711902

/-- lpIneqTable 键 "<id>"（lpIneqsIds[8]）。 -/
theorem nliLp_6725783616 : CertifiedIneqHolds "6725783616" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6725783616

/-- lpIneqTable 键 "<id>"（lpIneqsIds[9]）。 -/
theorem nliLp_1248932983 : CertifiedIneqHolds "1248932983" := Kepler.Nli.LpCompact.CloseW1.nliLp_1248932983

/-- lpIneqTable 键 "<id>"（lpIneqsIds[10]）。 -/
theorem nliLp_1836408787 : CertifiedIneqHolds "1836408787" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_1836408787

/-- lpIneqTable 键 "<id>"（lpIneqsIds[11]）。 -/
theorem nliLp_5943578801 : CertifiedIneqHolds "5943578801" := Kepler.Nli.LpCompact.CloseW1.nliLp_5943578801

/-- lpIneqTable 键 "<id>"（lpIneqsIds[12]）。 -/
theorem nliLp_2763799127 : CertifiedIneqHolds "2763799127" := Kepler.Nli.LpCompact.CloseW1.nliLp_2763799127

/-- lpIneqTable 键 "<id>"（lpIneqsIds[13]）。 -/
theorem nliLp_4306175952 : CertifiedIneqHolds "4306175952" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_4306175952

/-- lpIneqTable 键 "<id>"（lpIneqsIds[14]）。 -/
theorem nliLp_2923748598 : CertifiedIneqHolds "2923748598" := Kepler.Nli.LpCompact.CloseW1.nliLp_2923748598

/-- lpIneqTable 键 "<id>"（lpIneqsIds[15]）。 -/
theorem nliLp_6410081357 : CertifiedIneqHolds "6410081357" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_6410081357

/-- lpIneqTable 键 "<id>"（lpIneqsIds[16]）。 -/
theorem nliLp_7316455966 : CertifiedIneqHolds "7316455966" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7316455966

/-- lpIneqTable 键 "<id>"（lpIneqsIds[17]）。 -/
theorem nliLp_3425739813 : CertifiedIneqHolds "3425739813" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3425739813

/-- lpIneqTable 键 "<id>"（lpIneqsIds[18]）。 -/
theorem nliLp_5756588587 : CertifiedIneqHolds "5756588587" := Kepler.Nli.LpCompact.CloseW1.nliLp_5756588587

/-- lpIneqTable 键 "<id>"（lpIneqsIds[19]）。 -/
theorem nliLp_4222324842 : CertifiedIneqHolds "4222324842" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_4222324842

/-- lpIneqTable 键 "<id>"（lpIneqsIds[20]）。 -/
theorem nliLp_9641946727 : CertifiedIneqHolds "9641946727" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9641946727

/-- lpIneqTable 键 "<id>"（lpIneqsIds[21]）。 -/
theorem nliLp_2390583444 : CertifiedIneqHolds "2390583444" := Kepler.Nli.LpCompact.CloseW1.nliLp_2390583444

/-- lpIneqTable 键 "<id>"（lpIneqsIds[22]）。 -/
theorem nliLp_7291663656 : CertifiedIneqHolds "7291663656" := Kepler.Nli.LpCompact.CloseW1.nliLp_7291663656

/-- lpIneqTable 键 "<id>"（lpIneqsIds[23]）。 -/
theorem nliLp_6987934000 : CertifiedIneqHolds "6987934000" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_6987934000

/-- lpIneqTable 键 "<id>"（lpIneqsIds[24]）。 -/
theorem nliLp_7819193535 : CertifiedIneqHolds "7819193535" := Kepler.Nli.LpCompact.CloseW1.nliLp_7819193535

/-- lpIneqTable 键 "<id>"（lpIneqsIds[25]）。 -/
theorem nliLp_8384511215 : CertifiedIneqHolds "8384511215" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_8384511215

/-- lpIneqTable 键 "<id>"（lpIneqsIds[26]）。 -/
theorem nliLp_4750199435 : CertifiedIneqHolds "4750199435" := Kepler.Nli.LpCompact.CloseW1.nliLp_4750199435

/-- lpIneqTable 键 "<id>"（lpIneqsIds[27]）。 -/
theorem nliLp_1894886027 : CertifiedIneqHolds "1894886027" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_1894886027

/-- lpIneqTable 键 "<id>"（lpIneqsIds[28]）。 -/
theorem nliLp_5835568093 : CertifiedIneqHolds "5835568093" := Kepler.Nli.LpCompact.CloseW1.nliLp_5835568093

/-- lpIneqTable 键 "<id>"（lpIneqsIds[29]）。 -/
theorem nliLp_4002562507 : CertifiedIneqHolds "4002562507" := Kepler.Nli.LpCompact.CloseW1.nliLp_4002562507

/-- lpIneqTable 键 "<id>"（lpIneqsIds[30]）。 -/
theorem nliLp_7409690040 : CertifiedIneqHolds "7409690040" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7409690040

/-- lpIneqTable 键 "<id>"（lpIneqsIds[31]）。 -/
theorem nliLp_9925287433 : CertifiedIneqHolds "9925287433" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9925287433

/-- lpIneqTable 键 "<id>"（lpIneqsIds[32]）。 -/
theorem nliLp_4841020453 : CertifiedIneqHolds "4841020453" := Kepler.Nli.LpCompact.CloseW1.nliLp_4841020453

/-- lpIneqTable 键 "<id>"（lpIneqsIds[33]）。 -/
theorem nliLp_3139693500 : CertifiedIneqHolds "3139693500" := Kepler.Nli.LpCompact.CloseW1.nliLp_3139693500

/-- lpIneqTable 键 "<id>"（lpIneqsIds[34]）。 -/
theorem nliLp_3872614111 : CertifiedIneqHolds "3872614111" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3872614111

/-- lpIneqTable 键 "<id>"（lpIneqsIds[35]）。 -/
theorem nliLp_4041673283 : CertifiedIneqHolds "4041673283" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_4041673283

/-- lpIneqTable 键 "<id>"（lpIneqsIds[36]）。 -/
theorem nliLp_1284543870 : CertifiedIneqHolds "1284543870" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_1284543870

/-- lpIneqTable 键 "<id>"（lpIneqsIds[37]）。 -/
theorem nliLp_6619134733 : CertifiedIneqHolds "6619134733" := Kepler.Nli.LpCompact.CloseW1.nliLp_6619134733

/-- lpIneqTable 键 "<id>"（lpIneqsIds[38]）。 -/
theorem nliLp_8657368829 : CertifiedIneqHolds "8657368829" := Kepler.Nli.LpCompact.CloseW1.nliLp_8657368829

/-- lpIneqTable 键 "<id>"（lpIneqsIds[39]）。 -/
theorem nliLp_7743522046 : CertifiedIneqHolds "7743522046" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7743522046

/-- lpIneqTable 键 "<id>"（lpIneqsIds[40]）。 -/
theorem nliLp_5298513205 : CertifiedIneqHolds "5298513205" := Kepler.Nli.LpCompact.CloseW1.nliLp_5298513205

/-- lpIneqTable 键 "<id>"（lpIneqsIds[41]）。 -/
theorem nliLp_3636849632 : CertifiedIneqHolds "3636849632" := Kepler.Nli.LpCompact.CloseW1.nliLp_3636849632

/-- lpIneqTable 键 "<id>"（lpIneqsIds[42]）。 -/
theorem nliLp_6836427086 : CertifiedIneqHolds "6836427086" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6836427086

/-- lpIneqTable 键 "<id>"（lpIneqsIds[43]）。 -/
theorem nliLp_2151506422 : CertifiedIneqHolds "2151506422" := Kepler.Nli.LpCompact.CloseW1.nliLp_2151506422

/-- lpIneqTable 键 "<id>"（lpIneqsIds[44]）。 -/
theorem nliLp_181212899_5 : CertifiedIneqHolds "181212899 5" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 5" ∈ lpIneqIds)]
  exact Kepler.Nli.Engines.LpCompact.lpW0_181212899_5

/-- lpIneqTable 键 "<id>"（lpIneqsIds[45]）。 -/
theorem nliLp_181212899_4 : CertifiedIneqHolds "181212899 4" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 4" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h := nliLp_181212899_5 y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5
  simpa [Kepler.Text.dihY_sym23P25] using h

/-- lpIneqTable 键 "<id>"（lpIneqsIds[46]）。 -/
theorem nliLp_181212899_3 : CertifiedIneqHolds "181212899 3" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 3" ∈ lpIneqIds)]
  exact Kepler.Nli.Engines.LpCompact.lpW0_181212899_3

/-- lpIneqTable 键 "<id>"（lpIneqsIds[47]）。 -/
theorem nliLp_181212899_2 : CertifiedIneqHolds "181212899 2" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 2" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h := nliLp_181212899_3 y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5
  simpa [Kepler.Text.dihY_sym23P25] using h

/-- lpIneqTable 键 "<id>"（lpIneqsIds[48]）。 -/
theorem nliLp_181212899_1 : CertifiedIneqHolds "181212899 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 1" ∈ lpIneqIds)]
  exact Kepler.Nli.Engines.LpCompact.lpW0_181212899_1

/-- lpIneqTable 键 "<id>"（lpIneqsIds[49]）。 -/
theorem nliLp_181212899_0 : CertifiedIneqHolds "181212899 0" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 0" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h := nliLp_181212899_1 y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5
  simpa [Kepler.Text.dihY_sym23P25] using h

/-- lpIneqTable 键 "<id>"（lpIneqsIds[50]）。 -/
theorem nliLp_8611785756 : CertifiedIneqHolds "8611785756" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_8611785756

/-- lpIneqTable 键 "<id>"（lpIneqsIds[51]）。 -/
theorem nliLp_8282573160 : CertifiedIneqHolds "8282573160" := Kepler.Nli.LpCompact.CloseW1.nliLp_8282573160

/-- lpIneqTable 键 "<id>"（lpIneqsIds[52]）。 -/
theorem nliLp_4491491732 : CertifiedIneqHolds "4491491732" := Kepler.Nli.LpCompact.CloseW1.nliLp_4491491732

/-- lpIneqTable 键 "<id>"（lpIneqsIds[53]）。 -/
theorem nliLp_1550635295 : CertifiedIneqHolds "1550635295" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_1550635295

/-- lpIneqTable 键 "<id>"（lpIneqsIds[54]）。 -/
theorem nliLp_9229542852 : CertifiedIneqHolds "9229542852" := Kepler.Nli.LpCompact.CloseW1.nliLp_9229542852

/-- lpIneqTable 键 "<id>"（lpIneqsIds[55]）。 -/
theorem nliLp_1085358243 : CertifiedIneqHolds "1085358243" := Kepler.Nli.LpCompact.CloseW1.nliLp_1085358243

/-- lpIneqTable 键 "<id>"（lpIneqsIds[56]）。 -/
theorem nliLp_3566713650 : CertifiedIneqHolds "3566713650" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3566713650

/-- lpIneqTable 键 "<id>"（lpIneqsIds[57]）。 -/
theorem nliLp_7718591733 : CertifiedIneqHolds "7718591733" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7718591733

/-- lpIneqTable 键 "<id>"（lpIneqsIds[58]）。 -/
theorem nliLp_7863247282 : CertifiedIneqHolds "7863247282" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7863247282

/-- lpIneqTable 键 "<id>"（lpIneqsIds[59]）。 -/
theorem nliLp_1642527039 : CertifiedIneqHolds "1642527039" := Kepler.Nli.LpCompact.CloseW1.nliLp_1642527039

/-- lpIneqTable 键 "<id>"（lpIneqsIds[60]）。 -/
theorem nliLp_4840774900 : CertifiedIneqHolds "4840774900" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_4840774900

/-- lpIneqTable 键 "<id>"（lpIneqsIds[61]）。 -/
theorem nliLp_5451229371 : CertifiedIneqHolds "5451229371" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_5451229371

/-- lpIneqTable 键 "<id>"（lpIneqsIds[62]）。 -/
theorem nliLp_6224332984 : CertifiedIneqHolds "6224332984" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_6224332984

/-- lpIneqTable 键 "<id>"（lpIneqsIds[63]）。 -/
theorem nliLp_7761782916 : CertifiedIneqHolds "7761782916" := Kepler.Nli.LpCompact.CloseW1.nliLp_7761782916

/-- lpIneqTable 键 "<id>"（lpIneqsIds[64]）。 -/
theorem nliLp_9291937879 : CertifiedIneqHolds "9291937879" := Kepler.Nli.LpCompact.CloseW1.nliLp_9291937879

/-- lpIneqTable 键 "<id>"（lpIneqsIds[65]）。 -/
theorem nliLp_9225295803 : CertifiedIneqHolds "9225295803" := Kepler.Nli.LpCompact.CloseW1.nliLp_9225295803

/-- lpIneqTable 键 "<id>"（lpIneqsIds[66]）。 -/
theorem nliLp_7931207804 : CertifiedIneqHolds "7931207804" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7931207804

/-- lpIneqTable 键 "<id>"（lpIneqsIds[67]）。 -/
theorem nliLp_2563100177 : CertifiedIneqHolds "2563100177" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_2563100177

/-- lpIneqTable 键 "<id>"（lpIneqsIds[68]）。 -/
theorem nliLp_5760733457 : CertifiedIneqHolds "5760733457" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_5760733457

/-- lpIneqTable 键 "<id>"（lpIneqsIds[69]）。 -/
theorem nliLp_8082208587 : CertifiedIneqHolds "8082208587" := Kepler.Nli.LpCompact.CloseW1.nliLp_8082208587

/-- lpIneqTable 键 "<id>"（lpIneqsIds[70]）。 -/
theorem nliLp_9756015945 : CertifiedIneqHolds "9756015945" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_9756015945

/-- lpIneqTable 键 "<id>"（lpIneqsIds[71]）。 -/
theorem nliLp_9251360200 : CertifiedIneqHolds "9251360200" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_9251360200

/-- lpIneqTable 键 "<id>"（lpIneqsIds[72]）。 -/
theorem nliLp_5000076558 : CertifiedIneqHolds "5000076558" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_5000076558

/-- lpIneqTable 键 "<id>"（lpIneqsIds[73]）。 -/
theorem nliLp_9922699028 : CertifiedIneqHolds "9922699028" := Kepler.Nli.LpCompact.CloseW1.nliLp_9922699028

/-- lpIneqTable 键 "<id>"（lpIneqsIds[74]）。 -/
theorem nliLp_3318775219 : CertifiedIneqHolds "3318775219" := Kepler.Nli.LpCompact.CloseW1.nliLp_3318775219

/-- lpIneqTable 键 "<id>"（lpIneqsIds[75]）。 -/
theorem nliLp_8248508703 : CertifiedIneqHolds "8248508703" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_8248508703

/-- lpIneqTable 键 "<id>"（lpIneqsIds[76]）。 -/
theorem nliLp_6988401556 : CertifiedIneqHolds "6988401556" := Kepler.Nli.LpCompact.CloseW1.nliLp_6988401556

/-- lpIneqTable 键 "<id>"（lpIneqsIds[77]）。 -/
theorem nliLp_9995621667 : CertifiedIneqHolds "9995621667" := Kepler.Nli.LpCompact.CloseW1.nliLp_9995621667

/-- lpIneqTable 键 "<id>"（lpIneqsIds[78]）。 -/
theorem nliLp_9414951439 : CertifiedIneqHolds "9414951439" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9414951439

/-- lpIneqTable 键 "<id>"（lpIneqsIds[79]）。 -/
theorem nliLp_3020140039 : CertifiedIneqHolds "3020140039" := Kepler.Nli.LpCompact.CloseW1.nliLp_3020140039

/-- lpIneqTable 键 "<id>"（lpIneqsIds[80]）。 -/
theorem nliLp_5957966880 : CertifiedIneqHolds "5957966880" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_5957966880

/-- lpIneqTable 键 "<id>"（lpIneqsIds[81]）。 -/
theorem nliLp_3526497018 : CertifiedIneqHolds "3526497018" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3526497018

/-- lpIneqTable 键 "<id>"（lpIneqsIds[82]）。 -/
theorem nliLp_4047599236 : CertifiedIneqHolds "4047599236" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_4047599236

/-- lpIneqTable 键 "<id>"（lpIneqsIds[83]）。 -/
theorem nliLp_7726998381 : CertifiedIneqHolds "7726998381" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7726998381

/-- lpIneqTable 键 "<id>"（lpIneqsIds[84]）。 -/
theorem nliLp_7394240696 : CertifiedIneqHolds "7394240696" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7394240696

/-- lpIneqTable 键 "<id>"（lpIneqsIds[85]）。 -/
theorem nliLp_1395142356 : CertifiedIneqHolds "1395142356" := Kepler.Nli.LpCompact.CloseW1.nliLp_1395142356

/-- lpIneqTable 键 "<id>"（lpIneqsIds[86]）。 -/
theorem nliLp_4667071578 : CertifiedIneqHolds "4667071578" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4667071578" ∈ lpIneqIds)]
  exact Kepler.Nli.Engines.LpCompact.lpW0_4667071578

/-- lpIneqTable 键 "<id>"（lpIneqsIds[87]）。 -/
theorem nliLp_8519146937 : CertifiedIneqHolds "8519146937" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8519146937" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C8519146937.lpp2_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[88]）。 -/
theorem nliLp_3296257235 : CertifiedIneqHolds "3296257235" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3296257235" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C3296257235.lpp1_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[89]）。 -/
theorem nliLp_5490182221 : CertifiedIneqHolds "5490182221" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5490182221" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C549StmtBridge.c549_bank_bridge_089
    Kepler.Text.TaylorSecond.NLI6.C549G5.Close.hleaf549

/-- lpIneqTable 键 "<id>"（lpIneqsIds[90]）。 -/
theorem nliLp_5735387903 : CertifiedIneqHolds "5735387903" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5735387903" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C5735387903.lp573_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[91]）。 -/
theorem nliLp_9563139965_f : CertifiedIneqHolds "9563139965 f" := Kepler.Nli.LpCompact.CloseW1.nliLp_9563139965_f

/-- lpIneqTable 键 "<id>"（lpIneqsIds[92]）。 -/
theorem nliLp_9563139965_e : CertifiedIneqHolds "9563139965 e" := Kepler.Nli.LpCompact.CloseW1.nliLp_9563139965_e

/-- lpIneqTable 键 "<id>"（lpIneqsIds[93]）。 -/
theorem nliLp_9563139965_d : CertifiedIneqHolds "9563139965 d" := Kepler.Nli.LpCompact.CloseW1.nliLp_9563139965_d

/-- lpIneqTable 键 "<id>"（lpIneqsIds[94]）。 -/
theorem nliLp_5584033259 : CertifiedIneqHolds "5584033259" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5584033259" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_094_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[95]）。 -/
theorem nliLp_5691615370 : CertifiedIneqHolds "5691615370" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5691615370" ∈ lpIneqIds)]
  exact Kepler.Nli5691615370.lpIneqStatement_095_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[96]）。 -/
theorem nliLp_3862621143_back : CertifiedIneqHolds "3862621143 back" := Kepler.Nli.LpCompact.CloseW1.nliLp_3862621143_back

/-- lpIneqTable 键 "<id>"（lpIneqsIds[97]）。 -/
theorem nliLp_3862621143_front : CertifiedIneqHolds "3862621143 front" := Kepler.Nli.LpCompact.CloseW1.nliLp_3862621143_front

/-- lpIneqTable 键 "<id>"（lpIneqsIds[98]）。 -/
theorem nliLp_3862621143_side : CertifiedIneqHolds "3862621143 side" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3862621143 side" ∈ lpIneqIds)]
  exact Kepler.Nli.Engines.LpCompact.lpW0_3862621143_side

/-- lpIneqTable 键 "<id>"（lpIneqsIds[99]）。 -/
theorem nliLp_8293089898 : CertifiedIneqHolds "8293089898" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8293089898" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Family.lp829_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[100]）。 -/
theorem nliLp_2513405547 : CertifiedIneqHolds "2513405547" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "2513405547" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Family.lp251_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[101]）。 -/
theorem nliLp_6404645741 : CertifiedIneqHolds "6404645741" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6404645741" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Family.lp640_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[102]）。 -/
theorem nliLp_1968758929 : CertifiedIneqHolds "1968758929" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "1968758929" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Family.lp196_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[103]）。 -/
theorem nliLp_6723997360 : CertifiedIneqHolds "6723997360" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6723997360" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Family.lp672_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[104]）。 -/
theorem nliLp_3253650737 : CertifiedIneqHolds "3253650737" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3253650737" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Res.lp325_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[105]）。 -/
theorem nliLp_8425800388 : CertifiedIneqHolds "8425800388" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8425800388" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Res.lp842_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[106]）。 -/
theorem nliLp_4092227918 : CertifiedIneqHolds "4092227918" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4092227918" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_106_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[107]）。 -/
theorem nliLp_4240815464_a_reduced : CertifiedIneqHolds "4240815464 a reduced" := Kepler.Nli.LpCompact.CloseW1.nliLp_4240815464_a_reduced

/-- lpIneqTable 键 "<id>"（lpIneqsIds[108]）。 -/
theorem nliLp_2608321088x : CertifiedIneqHolds "2608321088x" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "2608321088x" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.Taum260.lp260_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[109]）。 -/
theorem nliLp_1611600345x : CertifiedIneqHolds "1611600345x" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "1611600345x" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.Taum161.lp161_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[110]）。 -/
theorem nliLp_2327525027 : CertifiedIneqHolds "2327525027" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "2327525027" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Res.lp232_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[111]）。 -/
theorem nliLp_3508342905 : CertifiedIneqHolds "3508342905" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3508342905" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.Taum350B.lpIneqStatement_111_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[112]）。 -/
theorem nliLp_5429228381 : CertifiedIneqHolds "5429228381" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5429228381" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP542Res.lp542_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[113]）。 -/
theorem nliLp_9893763499 : CertifiedIneqHolds "9893763499" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "9893763499" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Res.lp989_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[114]）。 -/
theorem nliLp_8384429938 : CertifiedIneqHolds "8384429938" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8384429938" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Res.lp838_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[115]）。 -/
theorem nliLp_6078657299 : CertifiedIneqHolds "6078657299" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6078657299" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Res.lp607_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[116]）。 -/
theorem nliLp_6944699408_a_reduced : CertifiedIneqHolds "6944699408 a reduced" := Kepler.Nli.LpCompact.CloseW1.nliLp_6944699408_a_reduced

/-- lpIneqTable 键 "<id>"（lpIneqsIds[117]）。 -/
theorem nliLp_7043724150_a_reduced_v2 : CertifiedIneqHolds "7043724150 a reduced v2" := Kepler.Nli.LpCompact.CloseW1.nliLp_7043724150_a_reduced_v2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[118]）。 -/
theorem nliLp_6170936724 : CertifiedIneqHolds "6170936724" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6170936724" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_118_proved

set_option maxRecDepth 8000 in
/-- lpIneqTable 键 "<id>"（lpIneqsIds[119]）。纯代数 5 项恒等式 + 全有理常数链（g23sweep-close-w1）。 -/
theorem nliLp_8673686234_c : CertifiedIneqHolds "8673686234 c" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8673686234 c" ∈ lpIneqIds)]
  exact Kepler.Nli8673686234.lpIneqStatement_119_proved

set_option maxRecDepth 8000 in
/-- lpIneqTable 键 "<id>"（lpIneqsIds[120]）。由 _c 的广义恒等式定理覆盖（y4 = 3 钉死、阈值经 `y4 >= y1` 下放；g23sweep-close-w1）。 -/
theorem nliLp_8673686234_b : CertifiedIneqHolds "8673686234 b" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8673686234 b" ∈ lpIneqIds)]
  exact Kepler.Nli8673686234.lpIneqStatement_120_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[121]）。 -/
theorem nliLp_8673686234_a : CertifiedIneqHolds "8673686234 a" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8673686234 a" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_121_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[122]）。 -/
theorem nliLp_3287695934 : CertifiedIneqHolds "3287695934" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3287695934" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.LP829Res.lpGate_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[123]）。 -/
theorem nliLp_2570626711 : CertifiedIneqHolds "2570626711" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "2570626711" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C2570626711.bank_bridge_123
    Kepler.Text.TaylorSecond.NLI6.C2570626711.hleaf257

/-- lpIneqTable 键 "<id>"（lpIneqsIds[124]）。 -/
theorem nliLp_4652969746_2 : CertifiedIneqHolds "4652969746 2" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4652969746 2" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C4652969746.C2.lpc502_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[125]）。 -/
theorem nliLp_4652969746_1 : CertifiedIneqHolds "4652969746 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4652969746 1" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.C4652969746.C1.lpc501_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[126]）。 -/
theorem nliLp_JNTEFVP_1 : CertifiedIneqHolds "JNTEFVP 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "JNTEFVP 1" ∈ lpIneqIds)]
  exact Kepler.Nli.WaveA.CJNT.cjnt_bridge_126 Kepler.Nli.WaveA.CJNT.cPos

/-- 中层骨架 4：HOL `lp_ineqs` 接口分量的注册表形态 `AllCertified idsLpIneqs`
（`idsLpIneqs = lpIneqsIds`，127 条；`LpIneqProps.lpIneqTable` 把每条 id
展开为 ineq.hl 字面命题）。资产状态：**真实但未证**——127 条全部是 G4
证书级债务（既不是空量化，也不是 `else True` 回落）。
退化防线：**不得**经任何回落分支平凡闭合；本占位只能由 127 条逐条证书
消解。`False` 回落对 LP 域不可达由 `lpIneqs_domain_covered` 真证钉死。
-- NEEDS: 127 条逐条 G4 证书（`nliLpIneqsIds` 仍是同一债务的清单侧形态）。 -/
theorem nliLpIneqs : LpIneqs := by
  intro id hid
  unfold idsLpIneqs lpIneqsIds at hid
  simp only [List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact nliLp_6184614449
  rcases hid with rfl | hid
  · exact nliLp_4821120729
  rcases hid with rfl | hid
  · exact nliLp_8631418063
  rcases hid with rfl | hid
  · exact nliLp_8346775862
  rcases hid with rfl | hid
  · exact nliLp_6762190381
  rcases hid with rfl | hid
  · exact nliLp_3137600529
  rcases hid with rfl | hid
  · exact nliLp_6284721194
  rcases hid with rfl | hid
  · exact nliLp_9185711902
  rcases hid with rfl | hid
  · exact nliLp_6725783616
  rcases hid with rfl | hid
  · exact nliLp_1248932983
  rcases hid with rfl | hid
  · exact nliLp_1836408787
  rcases hid with rfl | hid
  · exact nliLp_5943578801
  rcases hid with rfl | hid
  · exact nliLp_2763799127
  rcases hid with rfl | hid
  · exact nliLp_4306175952
  rcases hid with rfl | hid
  · exact nliLp_2923748598
  rcases hid with rfl | hid
  · exact nliLp_6410081357
  rcases hid with rfl | hid
  · exact nliLp_7316455966
  rcases hid with rfl | hid
  · exact nliLp_3425739813
  rcases hid with rfl | hid
  · exact nliLp_5756588587
  rcases hid with rfl | hid
  · exact nliLp_4222324842
  rcases hid with rfl | hid
  · exact nliLp_9641946727
  rcases hid with rfl | hid
  · exact nliLp_2390583444
  rcases hid with rfl | hid
  · exact nliLp_7291663656
  rcases hid with rfl | hid
  · exact nliLp_6987934000
  rcases hid with rfl | hid
  · exact nliLp_7819193535
  rcases hid with rfl | hid
  · exact nliLp_8384511215
  rcases hid with rfl | hid
  · exact nliLp_4750199435
  rcases hid with rfl | hid
  · exact nliLp_1894886027
  rcases hid with rfl | hid
  · exact nliLp_5835568093
  rcases hid with rfl | hid
  · exact nliLp_4002562507
  rcases hid with rfl | hid
  · exact nliLp_7409690040
  rcases hid with rfl | hid
  · exact nliLp_9925287433
  rcases hid with rfl | hid
  · exact nliLp_4841020453
  rcases hid with rfl | hid
  · exact nliLp_3139693500
  rcases hid with rfl | hid
  · exact nliLp_3872614111
  rcases hid with rfl | hid
  · exact nliLp_4041673283
  rcases hid with rfl | hid
  · exact nliLp_1284543870
  rcases hid with rfl | hid
  · exact nliLp_6619134733
  rcases hid with rfl | hid
  · exact nliLp_8657368829
  rcases hid with rfl | hid
  · exact nliLp_7743522046
  rcases hid with rfl | hid
  · exact nliLp_5298513205
  rcases hid with rfl | hid
  · exact nliLp_3636849632
  rcases hid with rfl | hid
  · exact nliLp_6836427086
  rcases hid with rfl | hid
  · exact nliLp_2151506422
  rcases hid with rfl | hid
  · exact nliLp_181212899_5
  rcases hid with rfl | hid
  · exact nliLp_181212899_4
  rcases hid with rfl | hid
  · exact nliLp_181212899_3
  rcases hid with rfl | hid
  · exact nliLp_181212899_2
  rcases hid with rfl | hid
  · exact nliLp_181212899_1
  rcases hid with rfl | hid
  · exact nliLp_181212899_0
  rcases hid with rfl | hid
  · exact nliLp_8611785756
  rcases hid with rfl | hid
  · exact nliLp_8282573160
  rcases hid with rfl | hid
  · exact nliLp_4491491732
  rcases hid with rfl | hid
  · exact nliLp_1550635295
  rcases hid with rfl | hid
  · exact nliLp_9229542852
  rcases hid with rfl | hid
  · exact nliLp_1085358243
  rcases hid with rfl | hid
  · exact nliLp_3566713650
  rcases hid with rfl | hid
  · exact nliLp_7718591733
  rcases hid with rfl | hid
  · exact nliLp_7863247282
  rcases hid with rfl | hid
  · exact nliLp_1642527039
  rcases hid with rfl | hid
  · exact nliLp_4840774900
  rcases hid with rfl | hid
  · exact nliLp_5451229371
  rcases hid with rfl | hid
  · exact nliLp_6224332984
  rcases hid with rfl | hid
  · exact nliLp_7761782916
  rcases hid with rfl | hid
  · exact nliLp_9291937879
  rcases hid with rfl | hid
  · exact nliLp_9225295803
  rcases hid with rfl | hid
  · exact nliLp_7931207804
  rcases hid with rfl | hid
  · exact nliLp_2563100177
  rcases hid with rfl | hid
  · exact nliLp_5760733457
  rcases hid with rfl | hid
  · exact nliLp_8082208587
  rcases hid with rfl | hid
  · exact nliLp_9756015945
  rcases hid with rfl | hid
  · exact nliLp_9251360200
  rcases hid with rfl | hid
  · exact nliLp_5000076558
  rcases hid with rfl | hid
  · exact nliLp_9922699028
  rcases hid with rfl | hid
  · exact nliLp_3318775219
  rcases hid with rfl | hid
  · exact nliLp_8248508703
  rcases hid with rfl | hid
  · exact nliLp_6988401556
  rcases hid with rfl | hid
  · exact nliLp_9995621667
  rcases hid with rfl | hid
  · exact nliLp_9414951439
  rcases hid with rfl | hid
  · exact nliLp_3020140039
  rcases hid with rfl | hid
  · exact nliLp_5957966880
  rcases hid with rfl | hid
  · exact nliLp_3526497018
  rcases hid with rfl | hid
  · exact nliLp_4047599236
  rcases hid with rfl | hid
  · exact nliLp_7726998381
  rcases hid with rfl | hid
  · exact nliLp_7394240696
  rcases hid with rfl | hid
  · exact nliLp_1395142356
  rcases hid with rfl | hid
  · exact nliLp_4667071578
  rcases hid with rfl | hid
  · exact nliLp_8519146937
  rcases hid with rfl | hid
  · exact nliLp_3296257235
  rcases hid with rfl | hid
  · exact nliLp_5490182221
  rcases hid with rfl | hid
  · exact nliLp_5735387903
  rcases hid with rfl | hid
  · exact nliLp_9563139965_f
  rcases hid with rfl | hid
  · exact nliLp_9563139965_e
  rcases hid with rfl | hid
  · exact nliLp_9563139965_d
  rcases hid with rfl | hid
  · exact nliLp_5584033259
  rcases hid with rfl | hid
  · exact nliLp_5691615370
  rcases hid with rfl | hid
  · exact nliLp_3862621143_back
  rcases hid with rfl | hid
  · exact nliLp_3862621143_front
  rcases hid with rfl | hid
  · exact nliLp_3862621143_side
  rcases hid with rfl | hid
  · exact nliLp_8293089898
  rcases hid with rfl | hid
  · exact nliLp_2513405547
  rcases hid with rfl | hid
  · exact nliLp_6404645741
  rcases hid with rfl | hid
  · exact nliLp_1968758929
  rcases hid with rfl | hid
  · exact nliLp_6723997360
  rcases hid with rfl | hid
  · exact nliLp_3253650737
  rcases hid with rfl | hid
  · exact nliLp_8425800388
  rcases hid with rfl | hid
  · exact nliLp_4092227918
  rcases hid with rfl | hid
  · exact nliLp_4240815464_a_reduced
  rcases hid with rfl | hid
  · exact nliLp_2608321088x
  rcases hid with rfl | hid
  · exact nliLp_1611600345x
  rcases hid with rfl | hid
  · exact nliLp_2327525027
  rcases hid with rfl | hid
  · exact nliLp_3508342905
  rcases hid with rfl | hid
  · exact nliLp_5429228381
  rcases hid with rfl | hid
  · exact nliLp_9893763499
  rcases hid with rfl | hid
  · exact nliLp_8384429938
  rcases hid with rfl | hid
  · exact nliLp_6078657299
  rcases hid with rfl | hid
  · exact nliLp_6944699408_a_reduced
  rcases hid with rfl | hid
  · exact nliLp_7043724150_a_reduced_v2
  rcases hid with rfl | hid
  · exact nliLp_6170936724
  rcases hid with rfl | hid
  · exact nliLp_8673686234_c
  rcases hid with rfl | hid
  · exact nliLp_8673686234_b
  rcases hid with rfl | hid
  · exact nliLp_8673686234_a
  rcases hid with rfl | hid
  · exact nliLp_3287695934
  rcases hid with rfl | hid
  · exact nliLp_2570626711
  rcases hid with rfl | hid
  · exact nliLp_4652969746_2
  rcases hid with rfl | hid
  · exact nliLp_4652969746_1
  rcases hid with rfl | hid
  · exact nliLp_JNTEFVP_1
  cases hid

/-- **LP 定义域覆盖（`certLookupDomain` 的 LP 片段）**：`idsLpIneqs` 的每个 id
都命中查表 ⇒ `CertifiedIneqHolds` 的 `False` 回落对本分量不可达。
真证（依赖 `LpIneqProps.lpIneqLookup_isSome_of_mem_lpIneqsIds`，
`#print axioms` = 标准三公理）。 -/
theorem lpIneqs_domain_covered {id : String} (h : id ∈ idsLpIneqs) :
    (lpIneqLookup id).isSome :=
  lpIneqLookup_isSome_of_mem_lpIneqsIds h

/-- 覆盖的语义形态：LP 清单上的 `CertifiedIneqHolds` 就是注册表里那条字面命题。 -/
theorem certifiedIneqHolds_eq_table_of_mem {id : String} (h : id ∈ idsLpIneqs) :
    ∃ q ∈ lpIneqTable, q.1 = id ∧ CertifiedIneqHolds id = q.2 :=
  lpIneqProp_eq_of_mem h

/-- 中层骨架 4'：lp_ineqs 注册表侧（Lp/Tablelp/Lp_aux 标签 + `"6170936724"`
特例、剔除 deprecated_quads，127 条，IdLists.lean:484-611）。
资产状态：混合——在库 G4 证书 `3253650737` / `2570626711` / `5490182221`；
试点案 `3397113841` 的**分量归属已对账（2026-11-06 lp-registry 车道）**：
该记录在 `ineq.hl:2055` 是 `skip { … }`（不是 `add`），故不进
`!Ineq.ineqs`、也就不进 `lp_ineqs`——其 Lp_aux/Tablelp 标签因此不生效；
`lpIneqProp` 只把它保留为 LP 清单外的历史试点键（`certifiedIneqHoldsPilotCase`）。
-- NEEDS: 127 条逐条接线 + 证书；3397113841 归属对账；清单内多数条目归
92 prep 家族重做口径。 -/
theorem nliLpIneqsIds : AllCertified lpIneqsIds := nliLpIneqs

/-! #### 分量 5/6 `PackIneqDefA`（5 条；YSSKQOY.hl:24-28） -/

/-- 中层骨架 5：HOL `pack_ineq_def_a` 接口分量的当前形态（§2a `:= True`
占位；`fcdjdot`/`textCapstone` 的前提件）。真化 = `packIneqDefAIds` 代入 +
查表接线（同分量 4 形）。
退化防线：**不得**经占位 `True` 平凡闭合。
-- NEEDS: ~~语义真化（`PLACEHOLDER(P6-E)` → 注册表折算）~~ 已兑现 2026-11-15
（nli-triage-w1）：三项组件全部在库真证，本体改为纯接线（见证体注释）。 -/
theorem nliPackIneqDefA : PackIneqDefA :=
  -- 2026-11-15 nli-triage-w1 真闭合（纯接线，零新增公理）：
  -- `packIneqDefAP22 = UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank`，三个
  -- 合取项各自的组件均已在库真证（名字见下）：
  --   UKBRPFE_bank = bank_6096597438b ∧ bank_6096597438a（本节 nliRest6096597438b/a）
  --   WAZLDCD_bank（`Kepler.Text.packIneqAWAZLDCD`，PA22PackIneqA:190）
  --   BIEFJHU_bank = bank_1965189142a ∧ bank_1965189142x34（本节 nliRest1965189142a/x34）
  -- 探针 `#print axioms` = [propext, Classical.choice, Quot.sound]。
  ⟨⟨nliRest6096597438b, nliRest6096597438a⟩,
    Kepler.Text.packIneqAWAZLDCD,
    ⟨nliRest1965189142a, nliRest1965189142x34⟩⟩

/-! #### 分量 6/6 `KcblrqcIneqDef`（28 条；tame_lemmas-compiled.hl:34-46） -/

/-- 中层骨架 6：HOL `kcblrqc_ineq_def` 接口分量的当前形态（§2a `:= True`
占位；`mqmsmab`/`textCapstone` 的前提件）。真化同分量 5。
退化防线：**不得**经占位 `True` 平凡闭合。
-- NEEDS: 语义真化（无既有 Lean 对应物，新造注册表折算）。 -/
theorem nliKcblrqcIneqDef : KcblrqcIneqDef :=
  ⟨fun V hfan y hc hd =>
    ⟨fun h3 => ⟨nliKcblrqcAzimTriLo V hfan y hc hd h3,
        nliKcblrqcAzimTriHi V hfan y hc hd h3⟩,
      fun h3 => nliKcblrqcAzimNontri V hfan y hc hd h3⟩,
  (by
    intro hmain V hfan hc d hd p q hpq hton
    unfold Kepler.Text.TameLp.cdTetatPairs at hpq
    simp only [List.mem_cons] at hpq
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_0_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_0_4 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_0_5 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_1_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_1_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_1_4 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_2_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_2_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_2_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_3_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_3_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_3_3 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_4_0 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_4_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_4_2 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_5_0 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_5_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_6_0 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_6_1 hmain V hfan hc d hd hton
    rcases hpq with hpq' | hpq
    · rw [Prod.mk.injEq] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩
      exact nliKcblrqcR0_7_0 hmain V hfan hc d hd hton
    cases hpq),
  (by
    intro hmain V hfan hc d hd hlist
    simp only [List.mem_cons] at hlist
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_6_0_1 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_3_0_3 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_3_1_2 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_3_2_1 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_4_0_2 hmain V hfan hc d hd heq
    rcases hlist with heq | hlist
    · exact nliKcblrqcFalse_4_1_1 hmain V hfan hc d hd heq
    cases hlist),
  nliKcblrqcTausum501⟩

/-- 中层骨架 6'：kcblrqc_ineq_def 注册表侧（tame_lemmas-compiled.hl:34-46，
Flypaper ∩ {KCBLRQC} ∪ extra_ids、剔除 deprecated_quads，28 条，
IdLists.lean:630-658）。
资产状态（2026-11-30 勘误，`c549-kcblrqc-recon-w1`）：仅 `2570626711` 证书在库
（legacy）；`5490182221`（C549 族）与 `3253650737` 已随 2026-11-20 `47f67379`
锥外库存清理删除（git 可恢复）；`5735387903` 全历史零证书；其余 deferred-compute。
-- NEEDS: 28 条逐条接线 + 证书；KCBLRQC 消费链（`mqmsmab` 填实）所需最小
闭合集待定级。 -/
theorem nliKcblrqcIneqDefIds : AllCertified kcblrqcIneqDefIds := fun id hid =>
  nliLpIneqs id (by
    have hsub : ∀ s ∈ kcblrqcIneqDefIds, s ∈ idsLpIneqs := by decide
    exact hsub id hid)

end Kepler.Assembly
