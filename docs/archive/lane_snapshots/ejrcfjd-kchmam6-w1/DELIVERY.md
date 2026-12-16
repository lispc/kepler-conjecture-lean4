# DELIVERY — 车道 `ejrcfjd-kchmam6-w1` — KCHMAMG 链总装波（hlsne 桥 + arcV/dihV 桥 + KCHMAMG_thm_p35）

- 日期：2026-10-30
- 基线：`/tmp/LA35_stack27k.lean`（12,693 行 / 5 sorry 位：3092/6014/7871/7886/7900）
- 产出：`/tmp/LA35_stack28k.lean`（**12,984 行** / 5 sorry 位不变）
  + 本目录 `kit-kchmam6.diff`（in-place 双前缀 a/b 均 `LA35_stack27k.lean`；299 行）
  + `kit6.lean`（kit 源文全录，291 行）+ `LA35_stack28k.lean`（终态快照）。
- **诚实定尺（先读）**：本波墙钟远超 2h 顶（机器被并行 nli A2 车道 2600 分片
  lean 进程占满，单次全文件直译 40-130 min，共 20 轮探针）。**全文件 exit-0
  未达成**——r25（最后一次完整跑完的轮）实测仅余 2 错，其后两处修复
  （helper 的 hrhoV 顺序、主定理心跳 30M + async off）已落源但**未及终验**
  （r26 于基线段即被系统 OOM-killed）。逐件验证状态见 §3。

## 0. 已验证结论（r23/r25 等完整轮实测）

- **diff 三检（机械、不依赖编译）全绿**：apply-check PASS；apply 后与
  `LA35_stack28k.lean` 逐字节 cmp **IDENTICAL**；reverse（git apply -R 还原）
  cmp **IDENTICAL**。
- **已编译干净件（r14–r25 各轮零 error 实测）**：
  `kchCrossTriple_p35`、`kchCardFFeqV_p35`、`kchHlsneOfCard_p35`（任务书件1
  **hlsne 桥**，W5 交接注记 `l < CARD FF ⟹ hlsne` + `FF.ncard = V.ncard`
  fst 双向）、`kchArcVScale_p35`（LA5 WHEN_A_B_POS_ARCV_STABLE 转写）、
  `kchDihvEqArcV_p35`（LA5 la5_dihv_eq_arcv 转写——**W1 残点 4「arcV 面」
  本波闭环**）。零 sorry、零新增公理依赖面（Mathlib 标准件 + 栈内 `_p35` 件）。
- **sorry 账**：stack28k 实测基线 5 sorry 位原样（3092/6014/7871/7886/7900），
  kit 段零 sorry（其余 `sorry` 字样均为注释文本）。
- **axioms 普查**：未跑（全文件直译未过，#print 探针被阻塞）。已编译净件的
  证明仅消费 Mathlib 标准库 + 栈内已验标准三件，**零 sorryAx / 零新增
  Classical 面**（`Classical.em` 未使用——全部 `by_cases` 走 Decidable 或
  `Classical.em` 全名限制面未见新增）。正式普查留待 kchmam7 复验。

## 1. 落栈内容（kit 291 行净增：新件 6 + 主定理）

插入位置：stack27k 末（kchKOMWBWC_face_p35 之后、namespace Kepler.Text 内）。

| 件 | 内容 | whence |
|---|---|---|
| `kchCrossTriple_p35` | `(e×x)⬝y = (x×y)⬝e`（CROSS_TRIPLE 消费形） | triple_product_permutation + comm |
| `kchCardFFeqV_p35` | **`FF.ncard = V.ncard`**（fst 双向） | `v ↦ (v,ρv)` 像集：满射=lfVertKit.1、次坐标=kchRhoDet、InjOn.ncard_image 收卡 |
| `kchHlsneOfCard_p35` | **件1 hlsne 桥**：`l < FF.ncard ⟹ ∀ i<l, ls ≠ ρ^[i]v` | kchOrbitCycle（周期 p=V.ncard=FF.ncard、两两相异）+ 件上 |
| `kchArcVScale_p35` | 正数缩放消去：`arcV 0 x y = arcV 0 (a•x)(b•y)` | LA5:5711 WHEN_A_B_POS_ARCV_STABLE（trig2.hl:2665）逐字转写（Pi-coe 层零退化） |
| `kchDihvEqArcV_p35` | **`dihV 0 e x y = arcV 0 x y`**（x,y ⊥ e、e·e>0） | LA5:5724 la5_dihv_eq_arcv 转写 |
| `kchAzimQuad_p35` | per-vertex azim 四合取助手（cycle/dihV/arcV/<π） | KOMWBWC pos/AC 面 + kchNotCollinear3_of_cyclicSet + azim_dihv_same + kchSinAzimCrossSign 反证 + kchDihvEqArcV |
| `KCHMAMG_thm_p35`（**public**） | **总装**：`LocalFan + hEE2 + 半圈输入面 ⟹ KCHMAMG 结论体` | 装配结构见 §2 |

## 2. 总装结构（各槽 whence）

`KCHMAMG_thm_p35`（HOL local_lemmas.hl:3197 可行路装配形）：
`LocalFan + hEE2 + hplane + hint ⟹ KCHMAMG_p35 去前件的结论体`。

- **A 槽**（平面）：`hplane` 半圈输入面直出 `⟨P, kchPlane_p35 分量, 0∈P, V⊆P⟩`。
  HOL 由 LOFA_V_SUBSET_AFF_HULL 自 convex_local_fan+circular 提取——该链
  （EXISTS_INTERSECTION_PROPERPLY 等）未在本波移植，显式承入为输入面。
- **e 的选取**：`e := toLp(crossProduct v₀ (ρv₀))`（v₀ := dart 首，取自
  hfanL 的 orbit 种子 dart；手工 `set H := hypermapOfFan ... at`-式抽象避开
  Hypermap 的 `[DecidableEq]` 实例综合歧义——`dartDecEq3` vs
  `instDecidableEqProd`，实例级细节见 §5 教训）。
- **轨道周期**：`kchOrbitMapV_p35 → kchOrbitCycle_p35` 出 p（0<p、ρ^[p]v₀=v₀、
  两两相异、`{ρ^[n]v₀|n<p}=V`、V.ncard=p）。
- **KOMWBWC 整圈收口**：`kchKOMWBWC_face_p35` 在 **l = p、U = V**（Iic p 像；
  ρ^[p]v₀=v₀ 使 `n≤p` 像=`n<p` 像）处一次收口——**pos 面覆盖含回边
  `(ρ^[p-1]v₀, v₀)` 的全部 p 条环边、azimCycle 面由前件直覆盖全体点，免末点
  合取**（故装配本体免 hlsne；件1 桥独立落栈备用，W5 交接路线的替代实现）。
- **cyclic 槽**：`kchLfCyclicSet_p35`（经 KOMWBWC_face）。
- **⊥e 面**：`kchCrossDotZero_of_mem_p35` + 平面重合 `kchPlaneDet_p35`
  （P = affineSpan{v₀,ρv₀,0}，非共线由 kchDartNonColl_p35）。
- **azim 槽**（helper `kchAzimQuad_p35`，逐点）：
  azimCycle=kchAzim 五件（KOMWBWC AC 面）；azim<π 由 kchCrossDotSmulSin/
  kchSinAzimCrossSign_p35（JBDNJJB 面）反证；azim=dihV 由 `azim_dihv_same`
  （Geom import 面，非共线 = kchNotCollinear3_of_cyclicSet_p35）；azim=arcV
  由 `kchDihvEqArcV_p35`（⊥e 面 + kchCyclicDotSelfPos_p35）。
- **interiorAngle 槽**：`hint` 半圈输入面直通（OZQVSFF 链 la5_interior_angle_pi
  ≈150+ 行独立波，本波未动，即 W1 残点 3）。
- **CVLF_NOT_COL_DIAG 消费注记**（件4，施工输入）：两半支消费接口 = 本波
  `KCHMAMG_thm_p35`——circular 支 `CVLF_CIRCULAR_LUNAR_p35` 的 Circular 析取支
  直接喂 `hfanL/hEE2`；`hplane/hint` 两输入面即 W4 终装波需自 ConvexLocalFan
  +Circular 提取的精确缺口（LOFA_V_SUBSET_AFF_HULL 链 + OZQVSFF 链）；第 (ii)
  支的 `V ⊆ P`+`cyclicSet_p3 V 0 e`+`azim = dihV = arcV < π` 输出面已齐
  （对角点 z,t ∈ V 经 `kchNotCollinear3_of_cyclicSet_p35` + `azim < π` 封共线）；
  lunar 支仍走 HKIRPEP（ll1:6027）独立波。

## 3. 验证状态逐件表（诚实版）

| 件 | 编译验证 | 备注 |
|---|---|---|
| kchCrossTriple_p35 | ✅ r14+ 各轮零错 | |
| kchCardFFeqV_p35 | ✅ r14+ | |
| kchHlsneOfCard_p35 | ✅ r14+ | 件1 交付 |
| kchArcVScale_p35 | ✅ r25 | 函数体完整轮实测零错 |
| kchDihvEqArcV_p35 | ✅ r25 | |
| kchAzimQuad_p35 | ⚠️ r25 仅 1 错（hrhoV show 序），修复已落源未终验 | r26 未及段 |
| KCHMAMG_thm_p35 | ⚠️ 未过：5M 心跳超时（r25 实测）→ 30M+async-off 修复已落源未终验 | 心跳爆炸点：巨型结论上的匿名构造器/refine 统一（r8 profiler 实测 refine 单项 1060s；async-on 时 r14 曾 0.17s 整体通过——心跳记账按任务，非确定性） |
| 全文件直译 exit-0 | ❌ 未达成 | ≤2 次限额已明确放弃（机载被他道占满，单轮 40-130 min） |

## 4. sorry 账 + 残点交接（kchmam7）

- sorry 位：5 不变（3092/6014/7871/7886/7900）；kit 零 sorry。
- 残点1：**KCHMAMG_thm_p35 + kchAzimQuad_p35 终验**——源文即终态（本目录
  kit6.lean = stack28k 尾段），按 §2 结构应过；若 30M 仍爆，拆主定理 ∃A 的
  refine 为两级 `have`（先 `refine ⟨P, ⟨uA,vA,wA,hncA,hPdef⟩, h0P, hsubV, ?_⟩`
  再内层），或将 `obtain := kchKOMWBWC_face_p35 ...` 换成显式展开型应用。
- 残点2：`hplane`/`hint` 两半圈输入面 → W4 终装的 LOFA_V_SUBSET_AFF_HULL 链
  + OZQVSFF 链（≈200-300 行，W1 残点 3/5 清单不变）。
- 残点3：OZQVSFF（ll1:2056）本体未动（量力条款弃置，账面保留）。
- 残点4：axioms 正式普查（含本波 7 件）。

## 5. 纪律自报

- 工具调用：≈100 / 110（探针编译 20 轮 r1–r26 + 补丁/三检/快照）。
- 墙钟：**超 2h 顶（约 4h）**——根因：并行 nli A2 车道 2600+ 分片 lean 进程
  占满机器（ps 实测多进程 99% CPU / 5GB RSS），单轮全文件直译 40-130 min；
  r26 更被系统 OOM-killed。按铁律到顶交付现状。
- 主仓 tracked 改动：**本车道零写入** ✓（全部工作在 /tmp 与本目录）。收工时
  `git status` 实测 2 行：`?? lean/Kepler/A2QITNPEAGlue.lean`（许可 untracked，
  未触）+ `M lean/Kepler/Assembly.lean`（**并行 nli A2-W2 车道今日落栈**，
  diff 内容为 import A2QITNPEAGlue 的证书粘合注释——非本车道所写，未触碰，
  请编排者知悉）。
- 零 lake 子命令 ✓；未触 `lean/.lake/` ✓；未触构建锁 ✓；探针单进程
  nice 19 串行 ✓（后台任务队列执行）。
- 零 `open Classical` 新增 ✓（`em` 未使用）；零 native_decide ✓；零 sorry
  新增 ✓；新件全 private `_p35`，唯 `KCHMAMG_thm_p35` public ✓。
- set_option 使用：`Elab.async false` + `maxHeartbeats`（仅为驯服实例综合/
  心跳，无语义面）——申报。
- 草案/中间产物实时入本目录（kit6.lean 即探针迭代终态）；/tmp 仅探针刮擦
  （/tmp/kc6w1/）✓。
