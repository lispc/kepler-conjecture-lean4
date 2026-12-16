# Lane AW 交付 — ykit11（perimeter 精确降债波：WSEWPCH 核收敛桥）2026-10-23

## 0. 闭合结论（本波未全闭，降债形态交付）

`fully_surrounded_perimeter_bound`（:840-848 原位）**本波未闭合**——侦察结论：
其唯一实质缺口 = HOL `WSEWPCH`（polar_fan.hl:2213）核心，属极扇/局部扇深章
（CIZMRRH 三分 + 良基归纳三分支），树内依赖全数落桩，非单波机械件，按纪律
不立桩、停手如实降债。

本波落地（纯追加 +38 行，:10482-10519，§9m 块，全 yk11_* 前缀）：

- **`yk11_perimeterBound_of_core`**（private，假设索取形，自身完全证明，
  axiom 审计 = 标准三）：把 `PerimeterBound` 收敛为**单锚**
  `hcore : ∀ U E' g, ConvexLocalFan U E' g → setSum g (fun d => arcV 0 d.1 d.2) ≤ 2π`
  （WSEWPCH 的 Lean 渲染）。下一波真证该锚（建议命名 `yk11_WSEWPCH_core`，
  陈述逐字同 hcore）后，原位 sorry 行单行替换为
  `exact yk11_perimeterBound_of_core V hlpfan yk11_WSEWPCH_core` 即全文件归零。

动手前 md5 核对一致（2880b822…，10,483 行）；交付 md5 = 90255bee…，10,555 行。
锁定构建 → **EXIT=0，"Build completed successfully (8747 jobs)"**。

## 1. 侦察要点（对 tamelp6 NEEDS 的三处修正）

原 NEEDS 注记（:843-847）说三桥齐备后按 HOL 五步机械装配。本波精读
lp_main_estimate-compiled.hl §PerimeterBound（:1473-1543）五步后**修正依赖图**：

1. **步 2/3 整体免除**：HOL 步 2/3（lemma_face_representation 的 local_fan
   消费 + sum_face_rho_node1 + Polar_fan.FAN_PERIMETER）的唯一作用是把面-和
   重表达成 rho_node1 轨道和（fanPerimeter），以便套 WSEWPCH。Lean 侧
   ykit10 的 `yk10_convexLocalFan` 已对每个 face 给出
   `ConvexLocalFan (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f`，面-和
   `setSum f (fun d => arcV 0 d.1 d.2)` 直接就是 WSEWPCH 的内容对象——
   **lemma_face_representation（local_fan 版）/ sum_face_rho_node1 /
   FAN_PERIMETER 三件自此不在依赖图上**（原三桥中的两桥半消失）。
2. **f_surr_localization_convex_local 已消**：= ykit10 `yk10_convexLocalFan`
   同一内容（FullySurrounded → 每 face 凸局部扇），无需另移植。
3. **face 表示步在树内已有**：= `Hypermap.face_representation`
   （Hypermap.lean:2794，hypermap.hl:2737 同名折算，真证）。

于是残余依赖**只剩一件**：WSEWPCH 核。

## 2. WSEWPCH 核依赖树现状（给下一波的接线图）

HOL 证明（polar_fan.hl:2213-2560）= CIZMRRH 三分（generic/circular/lunar，
WRGCVDR.hl:3056）+ CARD V 良基归纳，三分支：

- **circular 分支**：KCHMAMG（local_lemmas.hl:3197）⟹ 全顶点共面于过 0 平面
  + azim_cycle = rho_node1 + 逐点 azim = arcV（AZIM_ARCV 型）+ cyclical 求和
  = 2π。**求和引擎已在树内真证**：PackingAuto25:8921 `ORDER_AZIM_SUM2Pi0`
  （2026-10-12 转真）、PackingAuto22:7562 `ORDER_AZIM_SUM2Pi`。缺：
  KCHMAMG 本身（LocalAuto5:5018 同名件为桩；LA5 与 PackingAuto18 的
  AFF_GE_MONO_TRANS 重名**不可 import**，需本地重装或另择源）、
  cyclicSet 词表桥、CYCLIC_SET_IMP_NOT_COLLINEAR。
- **lunar 分支**（∃ 共线对）：共线对把 fan 劈两片平面扇，周长和 = 两片
  azim 望远镜和，收口 `≤ π + π ≤ 2π`（COLLINEAR_AZIM_0_OR_PI 型，逐项
  azim ∈ {0, π}）。缺：HKIRPEP、CARD_IS_LEAST_CYCLE、
  RHO_NODE1_MONO_WITH_AZIM（local_lemmas 章未移植）+ ITER 轨道 kit
  （LocalAuto7:424-476 桩组：RHO_NODE1_INJECTIVE / LOCAL_FAN_ORBIT_MAP_EXPLICIT /
  ITER_*_IDD / LOFA_IMP_ITER_*）。
- **generic 分支**：内角全 < π 走**极扇路线**（polar_fan(V,E,FF) 构造 +
  BGMIFTE；polarFan 在树内无定义、BGMIFTE 在 LocalAuto7:642 为桩）；存在
  平角（interior_angle1 = π）顶点时直 dart 分裂两小扇用归纳。缺：
  GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE 等 LocalAuto7 桩组 + interiorAngle1/
  polarFan 词表。
- **三分前提**：CIZMRRH（LocalAuto3:1881 同名件为桩，且是 `_p3` 词表副本）。

**工作量定性**：= LocalAuto7 头注 DISCHARGES 契约本体（极扇章整章，LA7 内
约 30 桩），建议专职 lane 多波推进；circular 分支的 2π 求和引擎已就位是
本波侦察的唯一好消息。

## 3. 纪律执行

- **纯追加**：diff（对 ykit10 基线 2880b822）= 仅 `10481a10482,10519`
  单段新增；零删除、零行内改写。无搬迁（本波未撞声明序墙）。
- 新增行禁词机检（sorry/admit/native_decide 连注释）= **0**。
- statements 冻结：原位 `fully_surrounded_perimeter_bound` 陈述、NEEDS 注记
  按"非闭合不动"纪律保持原样（:835-848 逐字节未动）。
- import 变更：**无**。
- 本波无新增 axiom、无 native_decide；新件 yk11_perimeterBound_of_core 为
  假设索取形（hcore 是显式前提，非隐藏债）。

## 4. 三分类统计

- **机械已填**：1 件 = yk11_perimeterBound_of_core（自身完全证明，标准三）。
- **卡桥外部锚**：1 枚 = WSEWPCH 核（yk11_WSEWPCH_core，陈述 = hcore）；
  其子依赖树见 §2（CIZMRRH/KCHMAMG/lunar 轨道 kit/polarFan/BGMIFTE 全落桩；
  ORDER_AZIM_SUM2Pi0/2Pi 已真证可复用）。
- **疑似假陈述**：0。

## 5. 验证状态

- 探针：/tmp/probe_yk11.lean（桥形状独立验证：face_representation 消去、
  dartsTl_mem/CARD_FACE_GE_3_TL/SURROUNDED_IMP 供给链、末端 hcore 统一；
  其中 yk10_convexLocalFan 消费以临时 axiom 替身，落地版已换真消费）。
- 全文件直编（lake env lean）：EXIT=0（仅 ykit10 既有 linter 警告）。
- 锁定构建：source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.TameLp → **EXIT=0（8747 jobs）**。
- **axiom 审计**（模内探针跑后即删）：
  - yk11_perimeterBound_of_core：[propext, Classical.choice, Quot.sound]
    = **标准三** ✓
  - CRTTXAT：标准三 ✓（回归确认）
  - MQMSMAB：[propext, sorryAx, choice, Quot.sound]——经既有
    fully_surrounded_perimeter_bound 债（本波未动，债不变）。
- 文件级 statement-sorry：**1 → 1**（:848 原位未动）。
- md5：交付 = 工作区 = 90255bee6467a75b4c9ac436b28a0832（10,555 行）。

## 6. 给编排者/下一波笔记

1. perimeter 债的实际形态已从"三桥 + 2 件未移植"收敛为**单锚 WSEWPCH 核**；
   tamelp6/ykit10 两波 NEEDS 注记的桥清单已过时（本波按纪律未改原注记，
   请以本 DELIVERY §1 为准）。
2. 原位闭合动作（下一波）= 真证 `yk11_WSEWPCH_core` 后单行替换 :848；
   替换后可顺带删 :843-847 NEEDS 注记与 §9m 的 yk11_perimeterBound_of_core
   （或保留消费）。届时文件级 statement-sorry 归零，MQMSMAB 审计转标准三。
3. WSEWPCH 核若走 LocalAuto7 DISCHARGES 路线（填 LA7 全部桩），注意 LA5/LA3
   不可 import 的重名地雷（AFF_GE_MONO_TRANS；localFan_p3/circular_p3 词表
   副本不同味）；更省力路线可能是以 yk10 凸性件 + PA25 求和引擎在 TameLp
   内直接重装三分支（绕开 fanPerimeter 表达后，lunar/circular 两分支均不需要
   rho_node1 轨道 kit 的 ITER 恒等式，generic 分支的极扇路线待评估）。
4. 探针替身法再验证有效：private 件消费用 axiom 替身做形状迭代，
   落地版换真消费（本次一轮通过）。
