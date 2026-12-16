# DELIVERY — 车道 `la35-mat-scout`（LA35 物化侦察，§2-14 提级次席）

- 日期：2026-11-03 深夜 · 车道：**纯侦察波（零证明、主仓 tracked 零改动）**
- 基线 HEAD：`2dea72f0`（起测）→ 测量窗内编排者落库 `43b98758`（viz 文档，无代码；
  其页面基线 E `K_REACH 2,079,707 / 135 债源` 与本车道 CALIB 逐位一致 = 双重仪器校准）
- 交付：本件 + `Evidence.md`（file:line 证据链）+ `logs/`（探针全输出 + 741 孤儿全名单
  + 297 不可达名单 + 88 种子名单）
- 工作区：`/tmp/la35scout/`（3 件探针脚本，未跟踪）；主仓 `git status --porcelain` 干净
- 纪律：地图/探针单进程串行 + `nice -n 19` + `LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt)`；
  开跑前 `ps` 实测 lean 进程 1–3 个（< 6 闸值）；未用 lake；未跑农场/G4；未做 2M DUMP_TREE

## 0. 一句话结论

**推荐根形状 = S1 复刻**：在 `LocalConcl.lean` 新增一具聚合 capstone
`la35_wire_capstone_w1`（88 个 LA35 公开出口的逐字合取，体 = 出口常量装配，零新证明义务），
Assembly `textCapstone` 一行消费（`la35_wire_capstone_w1` 或经 `localconcl_wire_capstone_w2`
保型转发，`.1` 语义不变）；**实测增量 = e2e K_REACH +453（444 LA35 + 9 LA23）、
K_SORRIED +0（新增闭包全净）、K_AXIOM 624 不变**；1 个机械波可落，~0.5–1 agent 时；
**任务书的「+741」须修正为 +453**——741 = 444 可物化 + 297 结构性不可达（268 私有件
+ 29 个 simp/eq 派生件，任何外部消费者在数学上都吃不到，见 §2/§4）。

## 1. 岛内结构（侦察问题 1）

### 1.1 体量

| 项 | 值 | 来源 |
|---|---|---|
| `LocalAuto35.lean` 行数 | **41,149**（2026-10-28 recon 时 33,755，一周内 +7,394） | `wc -l` |
| 源级声明（顶层 theorem/def/lemma） | **982**（private 718 + public 263 + 少量重复可见性） | 探针 regex 扫描 `logs/` |
| 模块内 Kepler 常数（含 aux：`._proof*`/`._simp_*`/`.eq_1`/内部 `have` 件） | **2,608** | probe1 `LA35_TOTAL` |
| 孤儿（157 根 union 外） | **741**（= 88 顶层公开 + 653 aux；kind 构成 735 theorem + 6 def，与 orphan-scout 直方图逐位一致） | probe1 `LA35_ORPHANS` |
| 已在 e2e 锥内 | **1,867** | probe1 `LA35_IN_CONE` |
| union-only（在 union 不在 e2e 锥） | **0**（S1 `ebe0d0b7` + `7b3d7465` 落库后 LocalConcl discharged 全部进锥，union ≈ cone，仅差 187 个非 LA35 节点） | probe1 `LA35_IN_UNION_ONLY` |

### 1.2 内部声明图：hub 与叶子

- **出口级 hub（全部已在锥内，probe1 CAND `fresh 0`）**：`QKNVMLB1/2/3_p35`（taustar
  超可加三联）、`SCS_HALF_SLICE_IS_A_SCS_p35`、`SCS_SLICE_SYM_p35`、V/E/F_PRIME 三件、
  `TECOXBMv2_p35`、`EJRCFJD_p35`、`VV_SUC_EQ_RHO_NODE_p35`、`DIAG_IS_NOT_EAR_p35` 等。
  消费边 = LocalConcl `QKNVMLB1/2/3_discharged`（wb1 落库）+ LA27 `LKGRQUI_p27`（LA29/LA33
  slice 箭头消费）。**LA35 的主干（planemiss 塔、kchmam、EJRCFJD 链、HKIRPEP）全部经
  QKNVMLB1_p35 → QKNVMLB1_LE4F_p35 → {TECOXBMv2, EJRCFJD} 的体引用在锥内。**
- **叶子 = 孤儿本体**：741 个孤儿没有「内部深塔」结构——88 个顶层孤儿的闭包彼此基本独立
  （共享依赖全在锥内），R1 组合探针 88 种子只带来 **+453**，说明每个孤儿的子树极浅
  （自身 + 自家 `._proof*` 私助件 + 少量私有 kit）。
- **章节聚合**：文件自带 **171 个 `/-!` 节**（`sections.tsv`），章节结构与 HOL 对应良好
  （QKNVMLB.hl 源序段 305-9059 / TECOXBM.hl / planemiss 17 波 / kchmam 6 波 / EJRCFJD
  dw-* 深水波 / HKIRPEP 链 / eq4-w3 窗口件）；**没有现成的单章 capstone 聚合定理**——
  LA35 的既有出口全部是单个 `theorem`，聚合只在 LocalConcl 侧发生。

### 1.3 孤儿三簇（88 顶层的分区）

| 簇 | 顶层件数 | 代表件（全部**已证、零 sorry**） | 语义归属 |
|---|---:|---|---|
| **Q2 窗口/计数余件**（QKNVMLB 章尾） | ~29 | `SUM_AZIM_EQ_ANGLE_LE4_p35`（HOL QKNVMLB.hl:8089）、`SUM_AZIM_EQ_ANGLE_EQ4(_HS)_p35`、`CARD_FF_EQ_CARD_SLICE_FF_p35`、`CARD_FF_EQ_SCS_K_3_p35`、`CARD_SLICE_FF_LE_3_p35`、`VV_INJ_p35`、`CARD_V_EQ_SCS_K_p35`、`VV_SUC_EQ_RHO_NODE_PRIME_p35`、`DIAGE_VAL_P_Q_p35`、`DIST_DIAG_LE_CSTAB_p35`、`TECOXBM2_p35`、`TECOXBMv2_step01-06_p35`、numseg/mod 零星 | scsgeneric w5c 塔的**直供件**（TAUSTAR_WW_DEFOR_p31 组装路线点名 SUM_AZIM_LE4 + VV_SUC_PRIME，scsgeneric-w5cC DELIVERY §2） |
| **EJRCFJD 尾件**（dw-* 深水波遗留） | ~50 | `KCHMAMG_thm_p35`、`WEDGE_IN_FAN_LOFA_DETER2_p35`、`HAFL2_RED_p35`、`HVISIT_HALF_CIRCLE_p35`、`COVEX_OF_LOFA_HALF_CIRCLE2_p35`、`MONO_AZIM_AS_BTA_I_p35`、`EJRCFJD_W4_SKELETON/ASSEMBLY(_SGNFREE/OF_RESIDUE)_p35`、`ncSliceNoncollinear_p35`、dw-D-kch 5 件、lane_J 4 件、GATE-A w1* 桥 6 件 | 被最终装配**改道绕开**的备选路线件（EJRCFJD_p35_CLOSED_p35 在锥内但不消费它们）+ 未来渲染的储备 kit |
| 派生件 | 653 | `._proof*`（170）/`._simp_*`/`.eq_1`（41 个基件） | 引用可达性跟随其基件 |

关键反直觉发现：**cardff×2 与 EQ4 都已闭**（`CARD_FF_EQ_CARD_SLICE_FF_p35` 体真证、
`SUM_AZIM_EQ_ANGLE_EQ4_p35` 已带 `hHS : IsHypE_p35 …` 载体假设并 `exact …_HS_p35`），
LA35 全文件 **bare sorry = 0**（`grep -E "by sorry|:= sorry|sorry$"` 排注释后 0 命中；
文件尾 census 注记「expected 5 = the five LA35 roots」为陈旧文档）。orphan ≠ sorried。

## 2. 锥内外关系（侦察问题 1 后半）

- **谁在锥内**：1,867 个 LA35 声明，通路 = Assembly→LocalConcl（`7b3d7465` 唯一 import 边
  + `ebe0d0b7` S1 capstone 消费）→ `QKNVMLB{1,2,3}_discharged` → LA35 主干。
- **谁在锥外（741）与谁「本该」消费**：
  1. **Q2 窗口/计数余件**：正主 = **scsgeneric 程序的 w5c 塔**（LA31 `TAUSTAR_WW_DEFOR_p31`
     → `ODXLSTCv2_p31`，现仍 sorry——LA31 塔未闭所以没有落地消费边；scsgeneric-w5cC
     DELIVERY §2 明记 SUM_AZIM_LE4「闭包内直引，零成本」但塔体未落）。次选 = LocalConcl
     appendix 注册表 v3 sweep（LA1 registry 无这些名字的 `*_concl` 槽，需新开槽）。
  2. **EJRCFJD 尾件**：正主 = 队列 §2-1（`EJRCFJD_ALT2`（LA2:1589）+ `NKEZBFC`（LA2:1606）
     一行装配波）或未来 EJRCFJD 家族渲染（W4 装配骨架 4 件 + hsgn 残件是同一族）。
     现状 = 最终装配 `EJRCFJD_p35_CLOSED_p35` 改道后无人回头消费。
  3. **268 个私有件 + 29 个派生件**：**无诚实消费边可言**——私有可见性外部不可引；
     派生件（simp/eq lemma）只有 `rw/simp` 显式引用才可达。物化它们需要 LA35 文件内波
     （私有件公开包装/去可见性，LA35Pre 接力协议先例：49 个 private 去可见性），
     纯接线波做不到。
- 与姊妹车道 `hypermap-mat-scout` 的方法论交叉：同型结论 = 「整文件孤儿岛里，可纯接线
  物化的只是顶层公开出口闭包；派生件与私有件是结构性不可达的长尾」。其 Hypermap 岛
  1,299 的分区数待该车道的同口径探针（本车道 `la35_scout2.lean` 可直接复用，
  改模块名一行）。

## 3. 候选根设计（核心交付）

### R1（推荐）— `la35_wire_capstone_w1`：88 出口聚合 capstone（S1 复刻）

- **名/位置**：`Kepler.Text.la35_wire_capstone_w1`，落 `lean/Kepler/Text/LocalConcl.lean`
  （S1 capstone 节后、`#print axioms` 页脚前；LocalConcl 已 `import Kepler.Text.LocalAuto35`
  = wb1 落库，零 import 变更）。
- **陈述骨架**（合取次序 = probe1 CAND fresh 降序，逐字取各 LA35 定理的带假设全型）：
  ```lean
  /-- LA35 materialization capstone (lane la35-mat-scout design, wave L2).
  The 88 public top-level LocalAuto35 exits unreachable from every root
  (orphan-scout 741 account; this lane: 88 top-level + 653 aux; 88-seed
  closure = +453 nodes, sorried-0). Anchors: every conjunct asserted in the
  verbatim wording of its LA35 theorem (HOL anchors per the LA35 file map:
  QKNVMLB.hl / TECOXBM.hl / local_lemmas1.hl EJRCFJD chain / planemiss waves);
  body = the assembly of the theorem constants — zero new proof obligations,
  zero new imports; debt face measured sorried-0 (logs/la35_group_r1.out). -/
  theorem la35_wire_capstone_w1 :
      (∀ (s : ScsV39) (p q : ℕ) (u : V3) (V : Set V3) (E : Set (Set V3))
         (FF : Set (V3 × V3)) (vv : ℕ → V3), … →
         setSum {i | i < s.k} (fun i => rhoFun (norm (vv (i + p % s.k))) *
           interiorAngle1 0 FF ((rhoNode1 FF)^[i] u)) =
         setSum FF (fun e => rhoFun (norm e.1) * azimInFan e E)) ∧   -- SUM_AZIM_EQ_ANGLE_LE4_p35
      (∀ … CARD_FF_EQ_CARD_SLICE_FF_p35 …) ∧
      …  -- 88 conjuncts, statement text = the LA35 signatures verbatim
      := ⟨SUM_AZIM_EQ_ANGLE_LE4_p35, CARD_FF_EQ_CARD_SLICE_FF_p35, …⟩
  ```
  全 88 名单：`logs/la35_orphan_seeds_88.txt`（逐件 HOL 锚 = LA35 文件内 docstring 的
  `HOL \`\`` 行 + `sections.tsv` 节题）。
- **下游 rewire 点（二选一，均一行）**：
  - **w2 保型转发（推荐，S1 同款）**：LocalConcl 内再落
    `localconcl_wire_capstone_w2 : (p16 switch) ∧ la35bundle ∧ (w1 其余 46 合取支)`，
    体 = `⟨localconcl_wire_capstone_w1.1 hmnt 同款, la35_wire_capstone_w1,
    localconcl_wire_capstone_w1.2.1, …⟩`；Assembly `textCapstone` 的
    `localconcl_wire_capstone_w1` 改指 `_w2`，`.1` 投影语义逐字不变
    （先例 = `ebe0d0b7` 的「conjunct 1 = p16 switch，re-point 语义不变」）。
  - **Assembly 一行消费**：`textCapstone` 体内在 `have hcap := …` 后加
    `have hla35 := la35_wire_capstone_w1`（项中出现即入锥；简洁但不如 w2 正）。
- **实测锥大小**：probe2（`logs/la35_group_r1.out`）：**88 种子 FOUND 88/88；
  GROUP_FRESH_VS_CONE 453（= K_REACH +453）；GROUP_SORRIED 0（K_SORRIED +0）；
  GROUP_FRESH_LA35 444；未覆盖 297（268 私有 + 29 派生）**；非 LA35 fresh 仅
  `LocalAuto23` 9 件（TECOXBMv2_step04/05 的 LA23 p4-件链）。
- **每条边的数学锚**：合取型边的锚 = 各出口定理自身（陈述逐字 + LA35 docstring 的
  HOL 行号 + 节题归属），零造边——与 `localconcl_wire_capstone_w1`（47 支）完全同构，
  该形状已经过 `ebe0d0b7` 落库 + REWIRE 闸 + 用户验收。

### R2（次选，小步版）— `la35_qknvlb_window_capstone`：仅 Q2 簇 29 出口

- 同形合取，种子 = probe3 名单（QKNVMLB 章尾 29 件，见 `logs/la35_probe3_r2.out`）。
- **实测**：GROUP_FRESH_VS_CONE **+280**（LA35 +271、LA23 +9）；GROUP_SORRIED **0**；
  SEEDS FOUND 29/29。
- 适用：编排者要「一次一簇」分两波落（R2 先、R3 后），或想让 scsgeneric 塔波自己消费
  Q2 簇（见 §5 时序）。

### R3（记录在案，不单独成波）— EJRCFJD 尾件簇

- **推导值 = R1 − R2 = +173**（444 = 271 + 173 逐位吻合，两簇共享依赖全在锥内、零重叠；
  probe2/probe3 的 LA23 9 件全在 R2 簇）。形 = 同款合取；正主消费方（§2-1 EJRCFJD_ALT2 波）
  在队列里，先由 R1 一次性物化即可，不必单独立根。

## 4. 公理面预判（侦察问题 3）

- **新增闭包全净**：probe2 GROUP_SORRIED = **0**、probe3 GROUP_SORRIED = **0**；
  probe1 CAND 逐件 `sorried 0`；axprobe 31 件出口级 `#print axioms` 逐条实测
  **全为标准三 `[propext, Classical.choice, Quot.sound]`**（两件纯算术件
  `DIAGE_VAL_P_Q_p35`/`MOD_EQ_IMP_MOD_EQ_0_p35` 连 choice 都不依赖）——
  含历史上被 pmPlaneCrowding 污染的 `TECOXBMv2_p35`：**pmPlaneCrowding_p35 已在
  pm12-feedfree 路线闭死，LA35 主干污染链已不存在**（对照组
  `nonlinear_imp_lp_main_estimate_p16_discharged` 仍 `[propext, sorryAx, choice,
  Quot.sound]` = 既有锥内债，行为正常）。
  ⇒ **K_SORRIED 135 不变**（本候选连 K_SORRIED 信息项都不动）。
- **K_AXIOM 624 不变**：候选闭包只含已证定理/私助件/派生件，无新 Kepler axiom 常数、
  无 `native_decide` 包装件（LA35 全文件无 `_native_decide`）。
- **任务书勘误 ①**：「LA35 有三大目标 `SUB_LUNAR_DEFORM_LEMMA_p37` / `MHAEYJN_*`
  未闭」——实测两者**在 `LocalAuto37.lean`**（`SUB_LUNAR_DEFORM_LEMMA_p37` LA37:1581
  sorry giant、`MHAEYJN_p37` LA37:2395 sorry giant；w5cB3/B4 kit 同在 LA37:956/1310，
  w5cB4 恰 9 件 `private theorem` 条件引理在库 ✓）。LA35 自身三大根（TECOXBMv2 /
  EJRCFJD / EQ4+CARD_FF×2）**全部已闭**，741 孤儿里 **0 个 sorried**。
  LA37 是另一座岛（lunar_deform.hl 5,039 行的移植，LA37.lean 2,398 行；其孤儿数在
  orphan-scout 长尾 11-30 名），
  其物化侦察应另立车道；LA35 的 741 与 LA37 的 SUB_LUNAR/MHAEYJN 塔无消费关系
  （LA37 只 import LA1/LA4，连 LA35 都不引）。
- **任务书勘误 ②**：「w5c 塔、scsgeneric 程序的宿主文件 = LA35」——w5cB3/B4 塔体在
  LA37、w5cC 塔（TAUSTAR/ODXLSTCv2）在 LA31；LA35 只是其 toolkit 供体（SUM_AZIM_LE4、
  VV_SUC_PRIME 两件）。

## 5. 落库工单（侦察问题 4）

| 项 | 建议 |
|---|---|
| 波数 | **1 个机械波（L2）**：LocalConcl +88 合取 capstone + w2 转发 + Assembly 一行 re-point。可选 L3（**不推荐现在做**）：LA35 文件内波公开 268 私有件——是「改可见性」非「接线」，需逐件数学锚，且大半是被改道绕开的死 kit，留待 EJRCFJD_ALT2/塔波自然复活 |
| LANE_FILES | `Kepler/Text/LocalConcl.lean` + `Kepler/Assembly.lean`（两文件，均文本锚） |
| 闸 | ① LocalConcl standalone `lean` 编译 EXIT=0（sorry warning 计数不变 = 21 HOLD + 2 注入锚）；② REWIRE 闸 `THM=localconcl_wire_capstone_w2`（或 Assembly standalone 等价手核，先例 `ebe0d0b7`/`7b3d7465`：Assembly 级 lake 闸触发 shard 全量重编，改走等价手核）；③ `#print axioms la35_wire_capstone_w1`（期望标准三）+ 页脚追加；④ 落库后 `REACH_ROOT=Kepler.Text.la35_wire_capstone_w1 lean scripts/e2e_reach_map.lean` 复测，预期 K_REACH = 2,079,707 + 453 = **2,080,160**、K_SORRIED 135、K_AXIOM 624 |
| agent 时 | **~0.5–1 车道时**（88 支陈述誊写 + 编译两文件；体是常量装配零证明风险；最大工时在 88 条陈述逐字誊写与编译错误循环——建议生成器脚本从 LA35 签名机械抽出，`slice-wiring-w1/drafts/gen_items.py` 先例） |
| 与 w5c 塔时序 | **无硬依赖，可先行**。scsgeneric 波 2 闭塔（TAUSTAR_WW_DEFOR_p31 → ODXLSTCv2_p31，路线在 scsgeneric-w5cC DELIVERY §2/§3 + w5cB4 9 件条件引理在库）本身会消费 Q2 簇两件（SUM_AZIM_LE4/VV_SUC_PRIME）——若塔先落，R1 的 +453 收窄几十节点（K_REACH 单计不重复）；若 R1 先落，塔闭时的 e2e 增益归零但塔的 sorried 直源仍减。建议 **R1 机械波即刻落、塔波 2 按原计划**，互不阻塞 |

## 6. 诚实边界

1. **+453 ≠ +741**：任务书预期 K_REACH +741 按直方图口径全额计；实测 88 公开出口的
   闭包只覆盖 444 个 LA35 孤儿 + 9 个 LA23。其余 297（268 私有 + 29 派生）在「零仓库
   结构改动」约束下无诚实消费边——这是结构事实，不是测量误差（`logs/la35_uncovered_297.txt`）。
2. **R3（+173）为推导值**（R1 − R2；两簇共享依赖全在锥内、444 = 271 + 173 逐位吻合）。
3. axprobe 逐件公理面为 LocalConcl import 面（= Kepler 全树减 packing 尾）实测；
   `#print axioms` 的闭包口径与 e2e_reach_map 的 `value? true` 一致。
4. LA35 文件尾 census 注记（「five LA35 roots」）与多处波注为陈旧文档；本车道未改
   （零改动纪律）。顺带清理属 L2 波的免费项。
5. 孤儿名单里 41 个 aux 基件中，`ePrime_p3.eq_1`/`scsSliceV39.eq_1` 等的**基件在 LA3/LA1
   （锥内），派生件因模块归属计数到 LA35**——属直方图口径的已知名人堂，不影响结论。

## 7. 预算自报

- 工具调用 ~67 / 上限 120；墙钟 ~3h / 上限 3h。
- 进程账：probe1（全 union 口径 + 55 件 CAND 逐件 fresh，含 2 次语法修复重启）、
  probe2（R1 组 88 种子，2 次修复重启 + 1 次成功）、probe3（R2 组 29 种子，1 次 env
  前缀失误重启 + 1 次成功）、axprobe（31 件公理面，1 次）；全程单进程串行、
  nice -n 19、ps 闸实测 ≤3 lean 进程（< 6 闸值）。
- 仪器说明：候选根是**尚不存在的新定理**，无法字面跑
  `REACH_ROOT=Kepler.Text.<新名>`；本车道的增量口径 = 探针 BFS（与
  `e2e_reach_map.lean` 同一 BFS 核心/同宇宙 import）对 **e2e 锥 preload** 取 fresh 差集，
  且每次运行自带 CALIB 校准线——probe1/probe2/probe3 三次 CALIB K_REACH
  **2,079,707 / K_SORRIED 135 逐位一致**，并与编排者 viz 基线 E（`43b98758` 提交词）
  及 queue 续 261 预期（+23 → 135）三方吻合，即仪器交叉验证。落库后请按 §5 闸 ④
  用官方仪器对 `la35_wire_capstone_w1` 复测收口（预期 2,080,160 / 135 / 624）。
