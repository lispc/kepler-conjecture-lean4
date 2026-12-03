# 主定理 e2e 可达性地图（v2，树指标）

> **GENERATED + 叙事** — TSV 为仪器原样输出（勿手改）；本 md 是指标定义与基线叙事。
>
> **2026-12-02 更新**：`ox-derive-72-w1` 落库后 SORRIED **370**、文件桩 **367**，
> 但本图仪器仍是 **2026-11-27 基线 AR**（K_REACH 315,346 / SORRIED 48 / AXIOM 585 /
> UNIVERSE 387,267）；W1 后**未重跑**，本页及 TSV 的债务轴数字为 stale，
> 勿引用为当前值——实时以 `docs/priority-queue.md` 文件头为准。

> **v2（2026-11-03）**：验收口径改为「树优先」（DECISIONS 2026-11-03「树越大越好」）：
> 主指标 = **K-REACH / COVERAGE / SHIMS / ORPHANS**；`K-SORRIED` 为信息项（不设单调目标）；
> `K-AXIOM` 为护栏。旧版地图（下方「归档：v1」起的 §0–§4）保留作审计，
> 其中「可达 Kepler 声明 218,326」等读数用的是已废弃计数，不可与 v2 的 K-REACH 直接比较。
>
> **树只认 proof-term 可达，不认 import 闭包。** 地图是静态常量依赖遍历：从根出发，
> 只展开 `ConstantInfo.value? true`（theorem/opaque 的值），子节点只收
> `Kepler.*` / `_private.Kepler.*`。`import` 进来但不在任何根证明项里的声明**不计入**
> K-REACH——它们正是 ORPHANS。

> **口径 II（2026-11-04 用户裁）：说指标一律剔除机器证书 shard 树
> `Kepler.Interval.Cases.*`**——头部行 = `K_REACH_XCASES` / `K_SORRIED_XCASES` /
> `K_AXIOM_XCASES` / `K_UNIVERSE_XCASES`（仪器 `e2e_reach_map.lean` 已原生输出，
> `isCasesModule` 判定）。理由（2026-11-04 逐模块直方图实测）：Cases.* 单树
> 2,060,423 节点 = 全锥 **99.0%**（其中 CQITNPEAx3725403817 单根 2,777 shard
> = 1,853,539），其增长是证书量产的机械副产品而非证明进展；ex-Cases 才反映
> 人工数学树（Text.*）与 Graphs/Assembly 证书轴的真实增长。全口径行保留输出
> 不废（审计对照）。**分布表（基线 J 实测）**：Cases.* 2,060,423（3,387 模块）/
> Text.* 16,718（121）/ Graphs.* 3,369（627）/ Kepler 其余顶层 504（36）/
> Interval 非 Cases 490（12）/ Assembly 202（1）。**基线 J ex-Cases = K_REACH
> 21,283 / SORRIED 134 / AXIOM 624 / K_UNIVERSE 32,488**（同轮校验：全口径
> 四指标与基线 J 逐位一致）。**基线 K ex-Cases = K_REACH 22,428（+1,145）/
> SORRIED 134 / AXIOM 624 / K_UNIVERSE 32,792（+304）**（LV 二期 442 支 +
> lv-wire-w3 接线；SORRIED/AXIOMS 清单与基线 J 逐行一致）。

## v2.0 指标定义

| 指标 | 定义 | 用途 |
|---|---|---|
| **K_REACH** | 根 proof-term 闭包内 distinct Kepler 声明数（树节点；含 axiom/opaque） | 主指标：树越大越好 |
| **K_REACH_XCASES** | K_REACH 剔除 `Kepler.Interval.Cases.*` 模块（口径 II） | **汇报头部指标** |
| **K_SORRIED** | 根闭包内**值里直接含** `sorryAx` 的声明数 | 信息项，不设单调目标 |
| **K_SORRIED_XCASES** | K_SORRIED 剔除 Cases.*（口径 II；Cases 内实测 0） | 汇报头部指标 |
| **K_AXIOM** | 根闭包内 Kepler 公理数（含 `native_decide` 的 `*_native_decide.ax_*`） | 护栏：不得增长 |
| **K_MODULES** | K_REACH 声明所在的不同模块数 | 树广度 |
| **K_UNIVERSE** | 当前 env（= `import` 闭包）内 `Kepler.*` / `_private.Kepler.*` 声明总数 | COVERAGE 分母 |
| **COVERAGE** | K_REACH / K_UNIVERSE | 树覆盖率 |
| **TOTAL**（legacy） | **有值**的可达声明数（旧 `TOTAL_REACHABLE_KEPLER_DECLS`） | 仅历史对照 |
| **ORPHANS** | K_UNIVERSE − K_REACH（import 闭包有、树里没有） | 主指标之一 |
| **SHIMS** | 树内 `Kepler.Text.*_concl` 且存在同名 `*_concl_discharged` / `*_discharged` | 主指标之一 |

> **COVERAGE 分母口径**：`K_UNIVERSE` = 当前 `env.constants` 中根分量为 `Kepler` 或
> `_private.Kepler` 的全部声明（即本脚本 `import` 闭包载入的 Kepler 声明总数），不是整个
> Mathlib/全局宇宙。e2e 脚本的 import 闭包 = `Kepler.Assembly` 的传递 import。

### 旧 `TOTAL_REACHABLE_KEPLER_DECLS` 的口径 bug（2026-11-03 记录）

1. **名字与定义不符**：它只统计 `ConstantInfo.value? true` 有值的节点，因此**漏掉**
   axiom/opaque 等无值声明。HEAD `5384f11d` 实测差 702 = 624 条可达公理 + 78 条其它无值声明。
2. **历史文档混用两种计数**：2026-10-26 文档写「可达 Kepler 声明 218,326」，而 TSV 的
   `TOTAL_REACHABLE_KEPLER_DECLS` 是 2,077,226（约 10×），两个数不是同一个仪器产物；
   v2 起只保留一个定义（K_REACH），旧名不再使用（仅输出兼容行）。
3. **工单所说「total 把 Mathlib 也算进去」在本 HEAD 仪器上不可复现**：遍历栈只收
   `isKeplerName` 子节点，且 `TOTAL 2,077,393 < K_UNIVERSE 2,093,836`，远小于任何含
   Mathlib 的量级。真实缺陷是命名误导 + 「只算有值节点」，不是 Mathlib 泄漏。

## v2.1 当前基线（仪器校准后）

### 基线 A：HEAD `5384f11d`（c1 Stage 1 之前）

| 指标 | 值 |
|---|---:|
| K_REACH | **2,078,095** |
| K_SORRIED | **123** |
| K_AXIOM | 624 |
| K_MODULES | 4,168 |
| K_UNIVERSE | 2,093,836 |
| COVERAGE | 99.25%（2,078,095 / 2,093,836） |
| TOTAL (legacy) | 2,077,393 |
| ORPHANS | 15,741 |

- `SORRIED` 的 123 行源清单与 [`docs/e2e-reachability-map.tsv`](e2e-reachability-map.tsv)
  **逐行一致**（`comm -3` 无输出）：仪器校准通过。
- `K_SORRIED` 与 v1 的 `SORRIED` 定义相同，因此数值可直接衔接。

### 基线 B：c1 Stage 1 `a31177c9`（PackingConcl 进 e2e）

| 指标 | 值 |
|---|---:|
| K_REACH | 2,078,302 |
| K_SORRIED | **129** |
| K_AXIOM | 624 |
| K_MODULES | 4,171 |
| K_UNIVERSE | 2,094,054 |
| COVERAGE | 99.25%（2,078,302 / 2,094,054） |
| TOTAL (legacy) | 2,077,600 |
| ORPHANS | 15,752 |

**129 是真实债显形，不是回归**：c1 新增 `PACKING_CHAPTER_MAIN_CONCLUSION_discharged`、
把假 `RDWKARC_concl_discharged`（`:= RDWKARC`，而 PA19 `RDWKARC` 是 sorry）改为真 donor
`rdwkarcConcl_pc`，Assembly 加一行 rewire；e2e 根由此进入 packing chapter。旧假债
`PackingAuto2.UPFZBZM_concl` 出列（−1），PA15×5 / PA16 `QZYZMJC` / PA2 `GRUTOTI1_concl`
七个真源显形（+7），净 +6。`K_AXIOM` 624 不变。

### 基线 C：批 1 收官 `a522078c`（PA15 五源闭合 + terminal11-T0 陈述物化）

| 指标 | 值 |
|---|---:|
| K_REACH | **2,078,505**（较基线 B **+203**） |
| K_SORRIED | **123**（−6 = PA15×5 + LA1 terminal 黑盒撤源） |
| K_AXIOM | 624 |
| K_MODULES | 4,171 |
| K_UNIVERSE | 2,094,279 |
| COVERAGE | 99.25%（2,078,505 / 2,094,279） |
| TOTAL (legacy) | 2,077,803 |

- **PA15**（`f8b3e46f`）：`SUM_PAIR_2_SET` / `MCELL_SUBSET_BALL_4` / `PACKING_BALL_BOUNDARY` /
  `BOUNDS_VGEN_klemma` / `CARD_MCELL_CONTAINS_POINT_klemma` 五源全闭，公理面标准三；
  另闭 bonus `BOUNDARY_VOLUME`（非源）。
- **terminal11-T0**（`a522078c`）：`main_nonlinear_terminal_v11` 从 `def … := sorry`（任意
  Prop，贡献 1 个 sorry 源节点）物化为 109 条具名 `mainEstimate_*` 陈述 + 词表/访问器
  （零证明风险）；黑盒源出列，树 +~200 条陈述节点，109 条子债在树里可数、可派工。
  证书 glue（T1）未做，`Kepler.Assembly.nliMainNonlinearTerminalV11` 仍是 sorry 源。
- 剩余 123 源构成（本基线实测）：Assembly 77 / **PA25 30** / LA32/33/20 各 3 /
  PA16 `QZYZMJC` 1 / PA2 `GRUTOTI1_concl` 1 / LocalConcl 1 / 其余 LA 单条若干。
  在飞批 2 直接瞄准其中 QZYZMJC 与 GRUTOTI1_concl。

### 基线 D：批 2 首笔落库 `ed6b5a1e`（PA25 B0 replay）

| 指标 | 值 |
|---|---:|
| K_REACH | **2,078,646**（较基线 C +141） |
| K_SORRIED | **112**（−11 = PA25 B0 的 11 直源） |
| K_AXIOM | 624 |
| K_UNIVERSE | 2,094,306 |
| COVERAGE | 99.25%（2,078,646 / 2,094,306） |

- PA25 `real_model_*` 直源 30 → 19；poolc-w4/w5/w6 的 11 条重放件 + 5 条 kit 件全标准三
  （验证车道 `pa25-b0-replay` 判决 GO，编排者过闸）。批 2 另两条（PA16 `QZYZMJC` /
  PA2 `GRUTOTI1_concl`）在飞，落库后预计 112 → 110。

### 基线 E：S1 接线波 + QZYZMJC 闭合（`ebe0d0b7` + `2dea72f0`）

| 指标 | 值 |
|---|---:|
| K_REACH | **2,079,707**（较基线 D **+1,061**） |
| K_SORRIED | **135**（wiring 显形 +24 真实债；QZYZMJC 闭合 −1） |
| K_AXIOM | **624（护栏不动）** |
| K_MODULES | 4,179（+8，树广度） |
| K_UNIVERSE | 2,094,333 |
| COVERAGE | 99.29%（2,079,707 / 2,094,333） |

- **S1 `localconcl-wiring-w1`**（`ebe0d0b7`）：LocalConcl 新增聚合 capstone
  `localconcl_wire_capstone_w1`（47 条 twin-body `*_discharged` 根逐字合取，top3
  GSXRFWM/JKQEWGV2/JKQEWGV3 全接入；21 条裸 sorry HOLD 桩按 LEDGER 留下）+ Assembly
  `textCapstone` 一行 rewire。**SORRIED 112 → 135 是设计内收益**（树越大越好口径）：24 条
  锥外 discharged 债显形为锥内直源，逐根新直源表在 lane DELIVERY §4，锚 = 各出口
  docstring + LocalConcl LEDGER (c)/(d)。
- **`pa16-qzyzmjc`**（`2dea72f0`）：`QZYZMJC` 真证出列（连带私有巨件 `mcellSetNotEmpty`
  翻绿标准三）；axiom 面如实带 sorryAx（继承锥内既有链）。`GRUTOTI1_concl` 未闭合
  （Lane-draft 归档，见 `docs/archive/lane-archives/pa2-grutoti1-concl/`）。
- **仪器事故与修复**（queue 续 261 详载）：Assembly 级模块闸 `lake build Kepler.Assembly`
  会触发 Interval.Cases shard 全量重编（几千文件）——闸被掐后遗留 12 个 shard olean 缺失；
  修复 = 6 路并行独立 `lean -o` 重编（0 error）+ Assembly.olean 独立重建（c1 等价手核路线）。
  **纪律新增：Assembly 级模块闸永久禁用。**

### 基线 F：hypermap 章结论根物化 `5bf11a82`（cone 不动，union 账本移动）

| 指标 | 值 |
|---|---:|
| K_REACH（e2e 锥） | **2,079,707（较基线 E ±0，仪器重跑逐位）** |
| K_SORRIED | **135（±0）** |
| K_AXIOM | **624（护栏不动）** |
| K_MODULES | 4,179（±0——HypermapConcl 不在 Assembly 闭包） |
| K_UNIVERSE | 2,094,333 |
| union 根 ROOTS | **157 → 162**（+5 章根） |
| ORPHANS_TOTAL（union 账本） | **13,580**（Hypermap 模块 1,299 → 156，出榜） |

- 落库内容（`hypermap-root-w1`，闸 GATE-PASS）：新文件 `Kepler/Text/HypermapConcl.lean`
  68 行——HOL `more_tame_concl.hl` 五章别名 verbatim 正名（陈述逐字取 Hypermap.lean
  原签名，体 = 原常数应用，零 sorry 纯 Mathlib）+ `Kepler.lean` +1 import + 两脚本
  手工根清单 +5。五根 `#print axioms` 全标准三零 sorryAx。
- **★ 记账勘误（仪器事实，续 266 详载）**：官方 K_REACH 仪器
  `e2e_reach_map.lean` 只 import `Kepler.Assembly`、单根 e2e，量的是**锥**；侦察的
  "+1,143" 是 **union 口径**（章根账本）增量。编排者此前（续 264 与落库 commit
  message）把它记成 cone 预期——勘误：**本波 cone +0（设计内：无消费边不造边，真
  消费点 = §2-16 TameSpine 接入 discharge），union 账本 ORPHANS −1,143**（Hypermap
  模块 1,299→156 之差逐位吻合）。union 侧读数：五根逐根 SORRIED/AXIOM 全 0；WIRE
  逐根 AQIUNPP1 1,046 / QRDYXYJ 886 / STKBEPH 203；UNION K_SORRIED_TOTAL 171
  （锥 135 + shim 36，与 la35 侦察参考线一致）。孤儿榜新 #1 = LA35 741（下一发
  `la35-root-w1` 在飞），#2 CertTM 618（根候选归档待重锚，续 265）。
- TSV（锥口径）内容与基线 E 相同，未重生。
- GATE_ROOTS 分层实例：本 kit 动了 `Kepler.lean` → 宇宙根 olean 过期，
  `lake build Kepler` 3.3 s 重建（全缓存，非重型）；成规则待办。

### 基线 G：island-wire-w1 `d607cf48`（PA23 入两宇宙，锥不动）

| 指标 | 值 |
|---|---:|
| K_REACH（e2e 锥） | **2,079,707（较基线 F ±0）** |
| K_SORRIED / K_AXIOM | **135 / 624（±0）** |
| K_MODULES | 4,179（±0） |
| K_UNIVERSE | 2,094,648（+315 = PA23 自身声明入宇宙） |
| union `GRUTOTI1_concl_discharged` 根闭包 | 58 → **2,149**（+2,092；direct-sorry 1→0） |
| ORPHANS_TOTAL（union） | 13,580 → **13,559（−21）** |

- 落库 = REWIRE：`GRUTOTI1_concl_discharged` 体 `GRUTOTI1_concl_p24_pub` → `PA23.GRUTOTI`
  （三方在库锚；2026-10-12 起只差项层执行的「直接改名」）。8 文件诚实 NO-GO
  （Text.LP 项层化被显式排期 = Assembly:6915 NEEDS；PA19 的 scout 锚过时被勘误——
  09-29 已经 `PackingJGXZYGW` discharge）。axiom 面 `[propext, sorryAx, choice,
  Quot.sound]` 新旧 footprint 逐位同（taint 来源 PA2 接口 → PA23 上游链）；
  UNION K_SORRIED_TOTAL 171 不变。
- 诚实注记：根闭包 +2,092 但孤儿账只 −21——闭包新增大半本就经其他根可达；
  PA23 入宇宙 376 件（61 件余孤儿）。事故记录：车道 farm 符号链接回填时 `cp`
  两次短暂写穿共享 `PackingConcl.olean`，落库闸 rule 4 lake 重编自愈，读数无漂移。

### 基线 H：la35 71 出口入锥 + pa15 五源闭（`a8e35ccf` + `38aa0981`）

| 指标 | 值 |
|---|---:|
| K_REACH（e2e 锥） | **2,079,940（+233，归 la35）** |
| K_SORRIED | **135（±0——pa15 所闭 5 件不在锥直源之列，诚实修正车道预期）** |
| K_AXIOM | **624（护栏不动）** |
| K_MODULES | 4,179（±0） |
| K_UNIVERSE | 2,094,451（★ 较 G **−197 异常**，仪器待查，见下） |
| ORPHANS_TOTAL（union） | 13,559 → **13,129（−430）** |
| LA35 模块孤儿 | 741 → **353** |
| 孤儿榜新 #1 | `Interval.CertTM` 618（根候选待重锚，续 265） |

- **la35-root-w1**：`la35_wire_capstone_w1` 71 出口逐字合取（生成器机械抽签名，每支带
  LA35 行号 + HOL 锚注释）+ `localconcl_wire_capstone_w2` 保型转发 + Assembly
  `textCapstone` 一行 re-point（`.1` 投影语义不变）。**cone 实增 +233**（侦察上界
  +453 对应 88 支；差 = 17 支诚实机械剔除：12 支引 LA35 `private def`、2 支
  def-Prop、3 支宇宙多态）。w1 恰标准三；w2 结构性带既有 cone sorryAx（引 S1
  capstone 所致，零新增债，Assembly warning 82/82 逐位）。
- **pa15-residual-w1**：PA15 own-sorry 5→0（`CARD_BOUNDARY_INT_BALL_BOUND_1` 新短证
  ~95 行、`_1` 版 25 行推论、`MCELL_ID_MXI` self-copy、`CARD_EDGEX_LE_16` /
  `BOUND_GAMMA_X_lmfun` self-copy PA18 真证 kit——p18 private 件以 PA15 自有已证件
  替代，未改 PA18 一字），删除面恰 5 行裸 sorry，5 件全标准三。**cone SORRIED ±0**：
  这 5 件本就不在 135 直源之列（与车道「下游不引 PA15 源」的消费者链分析互证）——
  真债已闭但记模块/union 账。
- **★ 仪器待查**：K_UNIVERSE 2,094,648（G）→ 2,094,451（H）呈 −197，与单调预期
  矛盾（期间应只增不减；E/F 期该数曾跨运行稳定 2,094,333）。cone 主指标
  （K_REACH/SORRIED/AXIOM）干净且双仪器一致（union 仪器 e2e 根行逐位同）。疑点
  指向 PA23 入宇宙窗口的 olean 版次——列入仪器随访。
- 落库过程注记：Assembly.olean 独立重建回灌主 `.lake`（18:24 版本未含 re-point，
  不重建则地图看不到 la35 增量——实测证实，c1 等价手核先例）；pa15 闸级联
  LocalConcl 重编通过；rule 1 一次撞「apply→gate 与并行 commit 的时序竞态」，
  commit 后重跑 PASS。

### 基线 I：grutoti1-d-w1 `e561b60e`（GRUTOTI1 路线 (d)，cone +334 / SORRIED −1）

| 指标 | 值 |
|---|---:|
| K_REACH（e2e 锥） | **2,080,274（较基线 H +334）** |
| K_SORRIED | **134（−1：`GRUTOTI1_concl` 出锥）** |
| K_AXIOM | **624（护栏不动）** |
| K_MODULES | **4,180（+1：PA23 成为树可达模块）** |
| K_UNIVERSE | 2,094,451（与 H 持平——基线 H 的 −197 异常未复现，仪器随访降级为观察项） |
| UNION K_SORRIED_TOTAL | 171 → **170** |
| ORPHANS_TOTAL | 13,129 → **13,130（+1 = `GRUTOTI1_concl` 本尊出锥后入孤儿账）** |

- 落库（REWIRE 双闸：PA16 THM=`KIZHLTL4`、PA24 THM=`GRUTOTI1_concl_p24_pub`）：
  PA2 `GRUTOTI1_concl`（PA2:5843，SORRIED 135 成员）的两处 term 消费者 re-point →
  PA23 已证 capstone `GRUTOTI`——PA16:2229（KIZHLTL4 内，+1 import）+ PA24:13332
  （shim，+1 import，NEEDS→DONE）。**KIZHLTL4 与 p24_pub 公理面 sorryAx → 恰标准三**
  （其唯一 sorryAx 通路即 GRUTOTI1_concl，taint 源清空）；消费者清零验证；p24_pub
  零消费者零触碰；PA2 零改动。PA24.olean 单独回灌（闸只编 $FILE 模块，不回灌则
  地图读旧 shim——la35 课再验）。
- **诚实修正**：预测 "~2,0xx 入锥" 实际 **+334**——GRUTOTI 子树大半闭包本就在锥内
  （与基线 G 根闭包 2,149 的 union-fresh 口径差异同源）。+334 仍为今日最大单笔
  （> la35 +233）。GRUTOTI1 saga 终章：PA2 路线 (a) 的 28K 行复制 kit 未走通的路，
  消费者改线一行走通（PA24:13316 NEEDS 原文 "the parallel Auto23 lane owns the
  proof (already proved)" 自证的等待）。
- 遗留卫生项：PA2 的 `GRUTOTI1_concl` 死债声明（无消费者、SORRIED 账外）可由
  卫生波删除（rule 2 裸 sorry 删除合法）；低优先。
- viz 同代重建：17,452 节点（+334 逐位）/ 204 模块 / sorry=134。

### 基线 J：LV1-LV8 程序全额兑现（lv12 `20a26066` / lv8 `a90d292e` / lv-wire-w2 `8f4dab35`）

| 指标 | 值 |
|---|---:|
| K_REACH（e2e 锥） | **2,081,706（较基线 I +1,432 = LV 程序总账）** |
| K_SORRIED | **134（±0——只收编零 sorry 干净出口，设计内）** |
| K_AXIOM | **624（护栏不动）** |
| K_MODULES | **4,184（+4：LA36/LA38/LA13/LA9 等成为树可达模块）** |
| K_UNIVERSE | 2,094,462（+11） |
| ORPHANS_TOTAL（union） | 13,130 → **11,710（−1,420）** |

- 落库链：lv7（LA22 87 支）→ lv56（LA18+LA34 78 支）→ lv34（LA13+LA9 136 支）→
  lv12（LA36 131 支 + LA38 62 支，自带接线）→ lv8（PA21 110 支，自带接线，重探零
  缩水）→ lv-wire-w2（textCapstone +5 have 统一接线五 capstone）。合计七 capstone、
  630 干净出口收编。
- **总账 vs 侦察：+1,432 vs +1,438，诚实差 −6**（剔除支折损 + 微重叠）——侦察的
  cone 口径纪律（续 266）经受住了整程序级别的检验。
- 落库工程记录：四 LocalConcl kit 锚互距远 hunk 不相交、按序 apply 全净；lv8/lv12
  的 Assembly have 行同锚撞上下文 → PackingConcl hunk `--include` 单独套用 +
  Assembly have 行编排者机械合并（终态 8 行 have 全为已交付 kit 声明行）；lv-wire
  裁决采纳 (a)：la13/la9 capstone 自动宇宙泛化 → `.{0}`/`.{0,0}` 实例化（同一 Prop）。
  Assembly.olean 回灌后 RC=0 0 error。
- 车道事故两起如实记录（lv7 apply 误打主仓即时还原 cmp 复原；lv-wire 同款一次性
  套入后自行还原重交正规 kit）。
- TameSpine 状态实测（用户问询，2026-11-04）：75 文件零外部 importer、bare sorry
  全岛仅 7（集中 TameList16）、`transformAssumptionSpine` 为显式假设参数（HOL 原文
  "done modulo AQ assumption"）、**5 岛内文件 import Kepler.Assembly → 岛挂下游，
  Assembly 链永远不能 import 岛（成环）**——§2b 体逐字 twin 模式的成因；接入通路 =
  LocalConcl/PackingConcl 侧消费边（实测岛零引用两 Concl）。波 3 架构裁决材料齐备。

### 基线 K：LV9-LV15 程序 + 接线波（lv910 `56436b12` / lv1112 `b178666a` / lv1314 `672e36b8` / lv15 `a4d2afa1` / lv-wire-w3 `7d5d9699`）

| 指标 | 值 |
|---|---:|
| K_REACH（e2e 锥） | **2,082,851（较基线 J +1,145）** |
| K_SORRIED | **134（±0；SORRIED 清单与基线 J 逐行 diff 空）** |
| K_AXIOM | **624（护栏不动；AXIOMS 清单与基线 J 逐行一致——仅尾部 histogram 分隔行差异）** |
| K_MODULES | 4,184（±0——capstone 均落在既有可达模块 LocalConcl / PackingConcl） |
| K_UNIVERSE | 2,094,772（较 J +310 = LV13-15 三 capstone + 期间塔波/TameSpine 入宇宙声明累积） |
| 口径 II | **K_REACH_XCASES 22,428（+1,145）/ SORRIED_XCASES 134 / AXIOM_XCASES 624 / K_UNIVERSE_XCASES 32,792（+304）** |

- 落库链：lv910（PA15 31/31 + PA4 41/71）→ lv1112（PA25 60 + LA19 110）→ lv1314
  （LA5 78 + PA18 80）→ lv15（LA28 42）→ lv-wire-w3（textCapstone +7 have 统一接线
  pa15/pa4/pa25/la19/la5/pa18/la28）。LV 二期合计 **442 支**干净出口收编。
- **实测 +1,145 vs 名义 +1,060（侦察界）**，诚实差 +85：PA4 41 支实落组闭包高于按
  71 支比例折算的侦察值；不修不预设，按实测记账。
- 宇宙实例化（lv-wire-w2 裁例延伸）：`levelParams` 探针实测 pa15=16 / pa4=1 / pa25=6 /
  la19=0 / la5=17 / pa18=8 / la28=1，逐件显式 `.{0,…}` 实例化；la5 陈述带 section
  变量隐式参数（`{V E FF v w}`），以一行 lambda 全称闭包 + 体内显式实例化消费（语义
  未特化）。
- Assembly 等价手核：standalone `lean -o` **RC=0 / 0 error / 132 warnings**（与 HEAD
  基线逐条一致）；meta 探针实证 textCapstone 证明项直接引用 7/7 capstone（负对照 0/7）；
  e2e 公理面 628 条与基线 **ALL_SAME**（含既有 `sorryAx` 接口债与 624 native_decide
  ax_*，非本波新增）；`Assembly.olean` 已回灌 `.lake`。
- 仪器：standalone（LEAN_PATH=`/tmp/lfainteg/asm_check/leanpath.txt`），本轮 wall ≈26 min
  （机器并行负载下 `K_UNIVERSE` 环境扫描明显慢于文档标定的 7 min，读数本身正常）。



### 基线 L：w6align 入宇宙 + 塔波余量（w6align `218fa8fe` / V3Coe `4c5a19a8` / la14 `b433a95f`+`6fbff571` / la34 `4ffbb13a` / T11Glue `66b40092` / la37 B9 `1acb2339` / LA28 `2fed904f`）

| 指标 | 值 |
|---|---:|
| K_REACH（e2e 锥） | **2,082,851（±0——w6align 无消费边、塔波均不在锥内，符合设计）** |
| K_SORRIED | **134（±0）** |
| K_AXIOM | **624（±0）** |
| K_MODULES | 4,184（±0） |
| K_UNIVERSE（锥 env） | 2,094,886（+114 = 塔波新声明：la34 45 私助件+11 thm、la14 5+7、la37 B9、LA28 6、LV capstones 等） |
| 口径 II（锥） | **K_REACH_XCASES 22,428 / SORRIED_XCASES 134 / AXIOM_XCASES 624 / K_UNIVERSE_XCASES 32,906（+114）** |
| **UNION K_REACH** | **2,084,238**（ROOTS 163；manual 8/8） |
| UNION SORRIED / AXIOM / MODULES | 170 / 624 / 4,207 |
| UNION K_UNIVERSE | **2,118,771**（W6Align 岛 ~19.7k + TameSpine 899 + 塔波 114 等入宇宙） |
| UNION COVERAGE | **98.37%**（2,084,238 / 2,118,771） |
| UNION ORPHANS_TOTAL | **34,533**（public 30,844 / private 3,689）——**w6align 入宇宙的预期副作用**，见下 |

- **W6Align 入宇宙（`218fa8fe`）**：`Kepler.lean` +1 `import Kepler.LP.W6Align`；24 文件 / 19,715 逐图对齐定理 / 零 sorry；根公理面 `[propext]`（严格强于标准三）。**但 `w6align` 值闭包只消费 4 条根文件定理 + 两数据表**（orphan 仪器 WIRE 实测 increment 仅 **55**），19,715 条 `align_*` 全游离 → ORPHANS 净增约 +19.7k。**处置**：块级补根波 `w6align-roots-w2` 在飞（20 条块级根 + 1 收拢根，目标覆盖 ≥19,700/19,715；落地后 ORPHANS 应回到 ~14.8k 量级）。
- **塔波余量**：本轮两塔攻破——la14 波5/波6（33→29→26，四连续性目标全闭 + 3 件）、la34 W1（60→49，11/11 全闭）、la37 B9（12→10，iter 双闭 + wedge 接口）、LA28 W1（63→58，5 件）；均不在锥（塔件未接线），故 cone ±0；声明面 +114 进宇宙。
- **T11Glue（`66b40092`）**：新模块 `Kepler/T11Glue.lean`（20/20 支 mainEstimate 债转真证，553 分片受控建成）未 import 进 `Kepler.lean` → 不入宇宙/锥（消费接线另波）。
- 仪器账单：本轮三仪器同跑（cone ≈26 min / union + orphan ≈1h+，并发 3 进程 nice 19）；orphan 仪器 CALIB K_REACH 2,082,851 与 cone 逐位一致（校准通过）；`ROOTS_NOT_IN_CONE 89/163`。
- **口径提醒**：union 的 K_UNIVERSE 含 `Kepler.lean` 闭包（W6Align/TameSpine），锥的 K_UNIVERSE 只含 `Kepler.Assembly` 闭包——两口径的分母差在 ORPHANS 对账时必须分开看。



### 基线 M：w6align 块级补根落库（w6align-roots-w2 `7eca6658`）+ la14 波7（`7077facb`）

| 指标 | 值 |
|---|---:|
| UNION K_REACH | **2,103,998（较基线 L +19,760）** |
| UNION SORRIED_TOTAL | **170（±0：cone 134 + fresh 36）** |
| UNION K_UNIVERSE | 2,118,801 |
| UNION COVERAGE | **99.30%**（2,103,998 / 2,118,801） |
| **ORPHANS_TOTAL** | **14,803（较基线 L 的 34,533 回落 −19,730）** |
| ROOTS | 164（manual 9/9） |
| CALIB（orphan 仪器） | K_REACH 2,082,851 与 cone 逐位一致 ✓ |
| cone（未复跑） | K_REACH 2,082,851（±0）/ SORRIED 134 / AXIOM 624 / K_MODULES 4,184；la14 波7 后 K_UNIVERSE 将 +~22（私助件），K_REACH 不变 |

- **补根生效**：`W6AlignRoots.lean`（20 块级根 + 1 收拢根，覆盖 19,715/19,715）登记为 union 根后，WIRE 实测 increment **19,803**（含 align_* 传递闭包 + `CertOf`/`listAt` 等支撑件）；`w6align` 原根 increment 仍 55（保留，不删）。
- **ORPHANS 回落核对**：34,533 → 14,803，与「净增 ~19.7k 补根后消失」的预测一致（差 −19,730 vs 预测 −19,715，差 15 为补根传递带出的支撑件计入 reach）。相对基线 J 的 11,710 仍有 +3,093：TameSpine 899 入宇宙 + w6align 岛残余（Basic/Table/私有件 ≈12）+ la14 塔波私助件与其余新增声明的差值——属结构可达性余项，非新债。
- 仪器：本轮 `orphan_histogram` 复跑 ≈1h（nice 19）；**`global_reach_map` 复核完成，与 orphan 逐位一致**：UNION K_REACH 2,103,998 / SORRIED 170 / AXIOM 624 / **K_MODULES 4,229** / K_UNIVERSE 2,118,801 / ORPHANS_TOTAL 14,803（public 11,108 + private 3,695）——双仪器交叉验证通过。
- la14 波7（`7077facb`）同批落库：扇词汇表桥 21 私助件 + 10 件闭（own-sorry 26→16，含 `zlz_generic_p14` 巨人），全部标准三；不在锥（塔件未接线），cone ±0。



### 基线 N：全库重跑 @ `7c59149c`（2026-11-05，AGENTS.md 落库时点）

> **这是 2026-11-05 的实测值，TSV 已按本轮 cone 输出重写。**
> 测量时点 = `7c59149c`；其后同日的 LA16（5 件）、LA6（ARCV 3 件）、PA22（2 件 +
> 2 DEF-FIX）三笔落库**未计入**本轮数字。

| 指标 | cone（e2e 锥） | union（多根） |
|---|---:|---:|
| K_REACH | **2,085,951（较 L +3,100）** | **2,107,089（较 M +3,091）** |
| K_SORRIED | **119（较 L −15）** | **155（较 M −15）** |
| K_AXIOM | 624（±0） | 624（±0） |
| K_MODULES | 4,194（+10） | 4,239（+10） |
| K_UNIVERSE | 2,097,682（+2,796） | 2,121,588（+2,787） |
| COVERAGE | **99.458%** | **99.316%** |
| 口径 II | XCASES 25,528 / 119 / 624 / 35,702 | — |
| ORPHANS_TOTAL | — | **14,499（public 10,794 / private 3,705；较 M −304）** |
| ROOTS | 1 | 164（PackingConcl 62 + LocalConcl 92 + manual 9/9 + e2e） |
| SHIMS | — | 22（sorried 2） |

- **SORRIED 首破 120**：cone 135（TSV E）→ 134（L）→ **119**。−15 来自塔群与 registry
  的连续闭合（LA37 2、LA14 塔、LA34 registry、LA28 registry、LA31 三件等，逐件不再
  在值里含 `sorryAx`）。这与 `docs/priority-queue.md` 的塔群账本方向一致。
- **K_REACH +3,100 的来源**：不是单个大波，是 L 之后多笔落库的累积（删/改证明项同时
  改变可达闭包）；K_MODULES +10 = 新增可达模块（PA23、W6Align 等已入宇宙）。
- **K_UNIVERSE +2,796 主要是 `.lake` 覆盖面变化**：本轮闸把七个 Text 根与
  LocalAuto6/16/22/28/36/37 重新编过，`import` 闭包内可枚举的 Kepler 声明比旧
  olean 状态多。**这个数对 olean 新鲜度敏感，跨基线比较要谨慎**。
- 仪器：cone（`e2e_reach_map.lean`）+ union（`global_reach_map.lean`）并跑，`nice 19`；
  跑前先岛协议重建 `Kepler.Assembly.olean`（1:04）并回灌 `.lake`，否则仪器读 11-05
  07:29 的旧 Assembly。cone 输出 4,956 行（**新增 `--- MODULE HISTOGRAM ---` 节**，
  旧 TSV 无此节），已整体写入 `docs/e2e-reachability-map.tsv`；union 原始输出存
  `docs/assets/instruments/union-reach-2026-11-05.out`。
- **口径提醒**：TSV 现在是基线 N（不再停在 E）。任何引用「SORRIED 135 / K_REACH
  2,079,707」的文档都是旧账。


### 基线 P：十六笔落库 @ `f5e988c8`（2026-11-06）

> **测量时点**：`04:10` 用 `lake env lean -o` 重建 `Kepler.Assembly.olean`
> （**RC=0 / 0 error / `declaration uses sorry` 64**，40.7 s；岛协议的
> `/tmp/lfainteg/asm_check/leanpath.txt` 已被系统清掉，改用 `lake env lean` 等价路径），
> 随后 `04:11–04:24` 跑 cone 仪器（`nice 19`）。**本轮只跑 cone**，union 未重测。

| 指标 | cone（e2e 锥） | 较基线 O |
|---|---:|---|
| K_REACH | **2,086,774** | +618 |
| **K_SORRIED** | **82** | **−17（O 补测 99）** |
| K_AXIOM | **624** | **±0（全期不变）** |
| K_MODULES | 4,238 | +43 |
| K_UNIVERSE | 2,099,883 | +873 |
| COVERAGE | **99.3752%**（2,086,774 / 2,099,883） | — |

口径 II（剔除 `Kepler.Interval.Cases.*`）：
**K_REACH_XCASES 26,351 / SORRIED_XCASES 82 / AXIOM_XCASES 624 / K_UNIVERSE_XCASES 37,903**。

**SORRIED 119（基线 N 的 TSV）→ 82 的逐笔归因**（−37；用 `--- SORRIED ---` 清单逐行 diff，
**新增 0 条**）：

| 笔 | 数量 | 依据 |
|---|---:|---|
| 窗口前 N→O 的旧账（`real_model_*`×15 / `pkLeafRankAzimPointwise` / `AURSIPD_p18` / `NUXCOEAv2_p28` / `PQCSXWG2_WITHINREAL_p11` / `cc_prep_model_data`） | −19 | 旧账 |
| 本窗口的接线：15 `nliRest*` + 2 `nliTsk*`（`RIBCYXUsharp`/`TADIAMB`）+ `tameCorrespondenceIso` | −18 | 下详 |

本窗口 18 条逐条：`nliRestBIXPCGWb`(adm3) / `BIXPCGW1738910218a2,6652007036a2,7080972881a2`(NB2) /
`QITNPEA1_2_1,1_2_2,MKFKQWU`(NB3) / `ZTGIJCF4_1_0_1_0,1_0_1_1,1_1_0_1,1_1_1_0,1_1_1_1`(NB4) /
`GCKBQEA,MKFKQWUhalfwt,ZTGIJCF4_0_1_1_1`(w3) / `nliTskRIBCYXUsharp`(gamma4-w4) / `nliTskTADIAMB` /
`tameCorrespondenceIso`。

**两处更正（实测推翻我的派生账）**：
① **`#9 polyhedron_edge_sum` 闭了但不在锥内**——`PackingAuto22` 的 5 条 sorry 在
`--- SORRIED ---` 里**一条都没有**（PA22 尚未被根 reach 到，属"材料先于接线"的孤儿）。
所以它不贡献锥内数字；我此前"派生 83、差 1 = #9"的说法**作废**。
② **`Assembly.lean` 64 条 `declaration uses sorry`，锥内只数到 59**——差的 5 条正是五个
无消费者的 `nli*Ids` 死声明（`nliOx3q1hIds` / `nliMainNonlinearTerminalV11Ids` /
`nliLpIneqsIds` / `nliPackIneqDefAIds` / `nliKcblrqcIneqDefIds`），从未被 reach 到。

**K_AXIOM 624 全期不变**仍是硬约束：本基线新增的 872 个 universe 声明、618 个 reach 声明
全是证明项/私助，零新公理。

### 基线 O：八笔落库 @ `7c120676`（2026-11-06）

> **测量时点**：cone 16:48 / union 17:04（均早于 `b07a1722` 的 Assembly 重建）；
> `17:22`–`17:25` 两轮岛协议重建 Assembly（Adm3 realify + NliBanks）后，
> `18:20` 又跑了一次 `orphan_histogram` 直方图（= 本表的**补测列**）。
> 直方图与 union 是同一仪器口径（164 根），可直接对账。

| 指标 | cone（e2e 锥） | union（多根） |
|---|---:|---:|
| K_REACH | **2,086,156（较 N +205）** | **2,107,294（较 N +205）** |
| K_SORRIED | **100（较 N −19）；补测 99** | **136（较 N −19）；补测 135** |
| K_AXIOM | 624（±0） | 624（±0） |
| K_MODULES | 4,195（+1） | 4,240（+1） |
| K_UNIVERSE | 2,099,010（+1,328） | 2,122,916（+1,328） |
| COVERAGE | **99.388%** | **99.264%** |
| 口径 II | XCASES 25,733（+205）/ 100 / 624 / 37,030（+1,328） | — |
| ORPHANS_TOTAL | — | **15,622（public 11,297 / private 4,325；较 N +1,123）；补测 15,624** |
| ROOTS | 1 | 164（未变） |
| SHIMS | — | 22（sorried 2，未变） |

- **口径 II 逐位对齐**：XCASES 的 ΔK_REACH = +205 = 全口径 ΔK_REACH，
  ΔK_UNIVERSE = +1,328 = 全口径 ΔK_UNIVERSE ⇒ **本轮增长 100% 在 Cases 之外**，
  `Kepler.Interval.Cases.*` 一个声明没动（证书层未触碰）。
- **SORRIED 100 → 99**：`b07a1722`（Adm3 realify + `NliBanks.nliRestBIXPCGWb`）把
  `nliRestBIXPCGWb` 从 `sorry` 转标准三；补测（直方图跑）实测
  `UNION K_SORRIED_E2E_CONE 99` / `UNION K_SORRIED_TOTAL 135`，与预期逐位一致。
- **K_REACH +205 的来源**：`NliBanks`（211 行，全被 `nliRestBIXPCGWb` 引用）+
  PA22/PA25/LA6/LA28 的接线件 + 岛去 Assembly 化后的 `TameSpine` 折转。
  **K_MODULES +1 = `PackingAuto22` 首次进 env**（Assembly `04db48c7` 新增
  `import Kepler.Text.PackingAuto22`）。
- **本轮 TSV 未重写**：`docs/e2e-reachability-map.tsv` 仍停基线 N；本表 =
  cone 输出 `/tmp/baseline_e2e_2026-11-06.txt`（277 KB）+
  union `/tmp/baseline_global_2026-11-06.txt`（89 KB）+
  直方图 `/tmp/orphan_hist_now.out`（259 KB）。

#### ORPHANS +1,123 的归因（已闭环，非回归）

**先看恒等式**：ΔORPHANS = ΔK_UNIVERSE − ΔK_REACH = 1,328 − 205 = **1,123**。
孤儿增长不是独立现象，就是「宇宙涨得比树快」的差。

**直方图两点对账**（K3 `orphan_hist_K3.out` 2026-11-04 19:34 → 本轮
`orphan_hist_now.out` 2026-11-06 18:20，同仪器同 164 根）：

| 节 | K3 | 本轮 | Δ |
|---|---:|---:|---:|
| HIST（非生成层，逐模块） | 13,231 | 14,052 | +821 |
| GENERATED（证书层，单列） | 1,572 | 1,572 | **0** |
| 合计 = ORPHANS_TOTAL | 14,803 | 15,624 | +821 |

**主因单点可证**：`Kepler.Text.PackingAuto22` 孤儿 **983**，全库 TOP1，而
K3 时该模块**根本不在 env**（`MODULE Kepler.Text.PackingAuto22` 0 命中）。
它是在 N→O 窗口内由 `04db48c7` 引进 env 的 ⇒ **983/1,123 = 87.5% 的孤儿增长
是 PA22 一个模块**，与「23 个重建 shard」无关（GENERATED 层 Δ=0 直接否证该假设）。

**其余 +140 是净值**（差额已按模块分解，非拍脑袋）：

- 新增未接线材料（正）：`LocalAuto7` +219 / `LocalAuto6` +115 / `LocalAuto16` +85 /
  `XwitccnKernel` +61 / `LocalAuto10` +44 / `PackingAuto25` +24 / `LocalAuto33` +16 /
  `XivphksKit` +15 / `LocalAuto21` +13 / `LocalAuto2` +13 …
- 被接线回收（负）：`LocalAuto31` −149 / `LocalAuto37` −138 / `LocalAuto14` −119 /
  `LocalAuto34` −96 / `LocalAuto3` −82 / `LocalAuto28` −75 / `LocalAuto17` −47 /
  `LocalAuto26` −40 …（塔群闭合把孤儿转进树的直接兑现）
- **K3→O 新入 env 的模块共 10 个**：`NliBanks`、`LkgrquiKernel`、`LocalAuto10`、
  `LocalAuto6`、`LocalAuto7`、`OdxlstcBridge`、`PackingAuto22`、`SgtrnafKernel`、
  `XivphksKit`、`XwitccnKernel`。其中 **`NliBanks` 孤儿 = 0**（11 条声明全被
  `nliRestBIXPCGWb` 的证明项引用）——**新模块不等于新孤儿**，差别只在「有没有被树引用」。

**结论**：ORPHANS 增长是「材料先行、接线滞后」的正常库存，PA22 那 983 条会在
poly 簇接线（`fcdjdot` 柱③ = `pa22-poly-defix`）落地后逐批转入 K_REACH。
**不是回归，不需要处理**；后续看 ORPHANS 应看「GENERATED 层 + 塔群回收是否继续下降」，
而不是单看总数。

**口径提醒（与基线 N 同）**：`K_UNIVERSE` 对 `.lake` 新鲜度敏感。本轮 +1,328 里
混有闸重编带来的 olean 覆盖面变化（N 时期已记录同类 +2,796），跨基线比较只看
K_REACH / SORRIED / AXIOM 三项更可靠。

### 基线 U：J5-9 会师落库 @ `64663be3`（2026-11-11）

> 触发：J 链收官（`551fe9b6` 接线 + `64663be3` Assembly `jcajydu` 真证替换）。
> 仪器 `nice -n 19 lake env lean scripts/e2e_reach_map.lean`（串行，pit 15 纪律）；
> 输出原样换装 `docs/e2e-reachability-map.tsv`（**5,900 行**）；`trust_manifest.py --check` PASS
> （585/585 ground、0 形状未知、三区间 0 空隙 0 重叠）。

| 指标 | 基线 U | 基线 T | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,443** | 2,088,969 | **+6,474** |
| SORRIED | **77** | 78 | **−1** |
| K_AXIOM | **585** | 585 | **0** |
| K_MODULES | 5,219 | 4,747 | +472 |
| K_UNIVERSE | 2,108,348 | 2,101,184 | +7,164 |
| COVERAGE | 99.3879% | 99.4187% | −0.0308pp |
| 口径 II（ex-Cases） | K_REACH **35,020** / SORRIED **77** / AXIOM **585** / UNIVERSE **46,368** | 28,546 / 78 / 585 / 39,204 | +6,474 / −1 / 0 / +7,164 |
| TOTAL_VALUE_DECLS | 2,094,769 | 2,088,302 | +6,467 |

**SORRIED 清单逐行 diff（唯一判据）**：closed = **{`Kepler.Assembly.jcajydu`}**，added = ∅。
**hTC 三件（`fcdjdot`/`jcajydu`/`tameCorrespondenceIso`）在 SORRIED 段 0 命中** ⇒
hTC 的 Assembly 侧全闭。**Axiom 名单 diff = 0/0**（585 不变，仍 580 shard-range + 5 tri-single-seed）。

**剩余 77 的构成**（`--- SORRIED ---` 段实测）：
- Assembly **56** = **55 `nli*`（hNL 骨架）+ 1 `lpArchiveCertificatesDebt`（hLP）**
  （`nliRest*` 40 / `nliTsk*` 5 / `nliCell3*` 5 / 直挂 5）；
- Text **21** = hTC 消费的 Text 章级件（`LocalAuto` p22–p33 阶梯 16 + `TameLp.fully_surrounded_perimeter_bound`
  + `PackingAuto13.URRPHBZ2` + `PackingAuto25.pkLeafRankCriticalEdge` + `PackingAuto25.real_model_ox3q1h_merge`
  + `_private….mnt11_anchor`）。
- **勘误（对路线图第 0 步 ③ 的预期）**：「hTC 全闭 ⇒ e2e 只剩 hNL + hLP」**不成立**——
  会师只关 hTC 的 **3 条 Assembly 件**，其 **Text 章级债 21 条**仍在锥内（基线 T 就在，非回归）。

**判读**：K_REACH +6,474 / K_MODULES +472 是 J 链（K2–K10、SX-c、UVNS、会师件）整体进树的兑现
（主指标"树越大越好"）；COVERAGE 微降是 K_UNIVERSE 涨得更快（+7,164，J 链新模块入 env），非退步。

**仪器勘误（stale olean / 预计算公理表，2026-11-11 新发现，已修）**：Lean 4.32 的
`#print axioms` 对**导入声明**读的是 olean 里序列化的**预计算公理表**
（`Lean/Util/CollectAxioms.lean:100-148` `exportedAxiomsExt`：表在 olean 导出时算好，
下游模块查表、**不跨模块重走证明项**；最小复现：A 改公理后只重建 A，旧 B.olean 仍报旧公理）。
池内 `Kepler/Final.olean` 停在 **2026-11-06**（goodList 波四之前）⇒ 查询
`#print axioms Kepler.the_kepler_conjecture_e2e` 读旧表报 **587 native**（含两条已删的
`{hex,pent}_top_replay._native…` **幻影公理**）；同环境查
`Kepler.Assembly.the_kepler_conjecture_from_interfaces` 则是 585（新 Assembly.olean）。
**修法**：`lean -o` 重编 `Final.lean` 回灌 `.lake`；复测 **589 = 585 native + 标准三 + sorryAx**
（与基线 T 逐项一致）。**纪律**：`#print axioms` 探针必须保证**目标声明所在模块的 olean**
新鲜；上游改动后下游 importer（尤其 `Final`）不重编，根面读数会"穿越"到旧状态。

### 基线 V：J4-w1 PA25 三件落库 @ `9ac1bc89`（2026-11-12）

> 触发：`PackingAuto25` 三件真证替换（`CELL_CLUSTER_ESTIMATE_REDUCE` /
> `CELL_CLUSTER_N_LE_1` / 锥内 `pkLeafRankCriticalEdge`；214 ins / 3 del = 恰 3 行 sorry 删除面）。
> 仪器 `nice -n 19 lake env lean scripts/e2e_reach_map.lean`（串行，pit 15 纪律）；
> 输出原样换装 `docs/e2e-reachability-map.tsv`（**5,899 行**，−1 行 = 少 1 个 SORRIED）；
> `trust_manifest.py --check` PASS（585/585 ground、0 形状未知、三区间 0 空隙 0 重叠）。

| 指标 | 基线 V | 基线 U | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,485** | 2,095,443 | **+42** |
| SORRIED | **76** | 77 | **−1** |
| K_AXIOM | **585** | 585 | **0** |
| K_MODULES | 5,219 | 5,219 | 0 |
| K_UNIVERSE | 2,108,358 | 2,108,348 | +10 |
| COVERAGE | 99.3883% | 99.3879% | +0.0004pp |
| 口径 II（ex-Cases） | K_REACH **35,062** / SORRIED **76** / AXIOM **585** / UNIVERSE **46,378** | 35,020 / 77 / 585 / 46,368 | +42 / −1 / 0 / +10 |
| TOTAL_VALUE_DECLS | 2,094,811 | 2,094,769 | +42 |

**SORRIED 清单逐行 diff（唯一判据）**：closed = **{`Kepler.Text.pkLeafRankCriticalEdge`}**，
added = ∅。**Axiom 名单 diff = 0/0**（585 不变，仍 580 shard-range + 5 tri-single-seed）。
根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 与基线 U **逐字节 IDENTICAL**（589）。

**剩余 76 的构成**（`--- SORRIED ---` 段实测）：
- Assembly **56** = 55 `nli*`（hNL）+ 1 `lpArchiveCertificatesDebt`（hLP）；
- Text **20** = LocalAuto 阶梯 16（LA15/20/21/22/23/26/27×2/29/30/32×3/33×3）
  + `TameLp.fully_surrounded_perimeter_bound` + PA13 `URRPHBZ2`
  + PA25 `real_model_ox3q1h_merge` + `_private…mnt11_anchor`（21→20，J4-w1 闭 `pkLeafRankCriticalEdge`）。

**判读**：+42 reach / +10 universe 全部来自三件证明体与其私有 helper 入树（MODULES 不变）；
SORRIED −1 恰为被真证声明，零新增。

- 回归对照（基线 U 的 stale-olean 勘误仍有效）：见上一节「仪器勘误」。

### 基线 W：mntdedup 落库 @ `1de85f96`（2026-11-12）

> 触发：`mnt11_anchor` 去重（删唯一 truth-declaration
> `private theorem mnt11_anchor : main_nonlinear_terminal_v11 := sorry`，
> 9 条 terminal-bank wire + w1/w2 + `JEJTVGB_p16_discharged` 改显式 `(hmn …)` 传参；
> 零新证明/import/axiom，合取陈述一字未动）。仪器输出原样换装
> `docs/e2e-reachability-map.tsv`（**5,898 行**）；`trust_manifest.py --check` PASS
> （585/585 ground、pins OK）。注：`lean --run` 结束码 1 是脚本无 `main` 的既有行为
> （stderr `(interpreter) unknown declaration 'main'`），输出以 `--- END ---` 收尾、完整。

| 指标 | 基线 W | 基线 V | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,484** | 2,095,485 | **−1** |
| SORRIED | **75** | 76 | **−1** |
| K_AXIOM | **585** | 585 | **0** |
| K_MODULES | 5,219 | 5,219 | 0 |
| K_UNIVERSE | 2,108,357 | 2,108,358 | −1 |
| COVERAGE | 99.3894% | 99.3883% | +0.0011pp |
| 口径 II（ex-Cases） | K_REACH **35,061** / SORRIED **75** / AXIOM **585** / UNIVERSE **46,377** | 35,062 / 76 / 585 / 46,378 | −1 / −1 / 0 / −1 |
| TOTAL_VALUE_DECLS | 2,094,810 | 2,094,811 | −1 |

**SORRIED 清单逐行 diff（唯一判据）**：closed =
**{`_private.Kepler.Text.LocalConcl.0.Kepler.Text.mnt11_anchor`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 `#print axioms the_kepler_conjecture_e2e` 与改前
**逐字节 IDENTICAL**（589 = 585 native + 标准三 + `sorryAx`）。

**判读**：这是**去重不是还债**（同 `p21_anchor` 先例 `d2847338`，锥 80→79）：真实银行债务
`Assembly.nliMainNonlinearTerminalV11` 一分未减，`sorryAx` 仍经 `hmnt` 流进 9 条 wire。
−1 的 reach/universe 恰是消失的 anchor 声明本身。

**剩余 75 的构成**（`--- SORRIED ---` 段实测）：
- Assembly **56** = 55 `nli*`（hNL）+ 1 `lpArchiveCertificatesDebt`（hLP）；
- Text **19** = LocalAuto 阶梯 16（LA15/20/21/22/23/26/27×2/29/30/32×3/33×3）
  + `TameLp.fully_surrounded_perimeter_bound` + PA13 `URRPHBZ2`
  + PA25 `real_model_ox3q1h_merge`（mnt11_anchor 已去重出列，20→19）。

### 基线 X：g482/SF-107 落库 @ `66e70eb4`（2026-11-12）

> 触发：`g482kit`（`38d64102`，LA21 kit 两件真证）+ `SF-107`（`405df55d`，陈述保真度）+
> `g482-w1`（`66e70eb4`，LA21 #1–#3 真证）。三笔均**不动锥内 sorry**（目标件不在 SORRIED 清单；
> TUAPYYU_discharged 仍 sorry ⇒ SF-107 只改类型）。仪器原样换装
> `docs/e2e-reachability-map.tsv`（5,898 行）；`trust_manifest.py --check` PASS（585/585 ground、pins OK）。

| 指标 | 基线 X | 基线 W | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,484** | 2,095,484 | 0 |
| SORRIED | **75** | 75 | 0 |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,219 | 5,219 | 0 |
| K_UNIVERSE | 2,108,389 | 2,108,357 | **+32** |
| COVERAGE | 99.3879% | 99.3894% | −0.0015pp |
| 口径 II（ex-Cases） | K_REACH **35,061** / SORRIED **75** / AXIOM **585** / UNIVERSE **46,409** | 35,061 / 75 / 585 / 46,377 | 0 / 0 / 0 / +32 |
| TOTAL_VALUE_DECLS | 2,094,810 | 2,094,810 | 0 |

**SORRIED 清单逐行 diff**：closed = ∅，added = ∅（三笔落库均不碰锥内 sorry）。
**Axiom 名单 diff = 0/0**。根面 `#print axioms the_kepler_conjecture_e2e` 589 与基线 W
**逐字节 IDENTICAL**。

**判读**：K_UNIVERSE **+32** 全部是 LA21 证明体新增的私有 helper/声明（不可达，不进锥）；
K_REACH 与 SORRIED 不动 ⇒ COVERAGE 微降是分母涨，不是树退步。三件的价值在**解锁下游**
（#4 `deform_simplex_684_pent_p21`、LA33/aq13 的 general_482 根），不在本轮刻度。

### 基线 Y：Section F/G + LA22 四件落库 @ `e56181cb`（2026-11-12）

> 触发：`la22mono`（`3ebeecdd`，LA22 两件）+ `la22aux`（`055dfcea`，LA22 四件）+ `SF-108`
> （`4db35f92`，a/b/azim 括号）+ `cuxvzozG`（`e56181cb`，Section G 六件）。四笔均**不动锥内 sorry**。
> 仪器原样换装 `docs/e2e-reachability-map.tsv`（5,898 行）；`trust_manifest.py --check` PASS。

| 指标 | 基线 Y | 基线 X | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,484** | 2,095,484 | 0 |
| SORRIED | **75** | 75 | 0 |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,219 | 5,219 | 0 |
| K_UNIVERSE | 2,108,564 | 2,108,389 | **+175** |
| COVERAGE | 99.3797% | 99.3879% | −0.0082pp |
| 口径 II（ex-Cases） | K_REACH **35,061** / SORRIED **75** / AXIOM **585** / UNIVERSE **46,584** | 35,061 / 75 / 585 / 46,409 | 0 / 0 / 0 / +175 |
| TOTAL_VALUE_DECLS | 2,094,810 | 2,094,810 | 0 |

**SORRIED 清单逐行 diff**：closed = ∅，added = ∅；**Axiom 名单 diff = 0/0**。
根面 589 与基线 X/W **逐字节 IDENTICAL**。

**判读**：+175 全部是四笔证明体新增的私有 kit/辅助声明（LA22 的 `La22TaumMonoKit` 23 + 两个
xrr/dy kit、Section F/G 的 private kit 等，均不可达）；reach/SORRIED 不动 ⇒ COVERAGE 微降
是分母涨。价值仍在**解锁**：`general_482` 根路径 7 件 + 2 桥现已全绿（本节四笔 + 此前
`30aefbc5`/`f300a334`/`a908b449`）⇒ `g482-482-w2` 已发车。

### 基线 Z：RRCWNSJ_p26 真证 @ `75ed6d07`（2026-11-12）

> 触发：`rrw-w1` 落库 `75ed6d07`（`RRCWNSJ_p26`，HOL 614 行，锥内直源收口）+ `g482-482-w3`
> 增量 `3d8db02b`（19 条 `g482w3_*` 求和 kit，+271 纯新增）。仪器原样换装
> `docs/e2e-reachability-map.tsv`（**5,897 行**，−1 = 少 1 个 SORRIED）；manifest `--check` PASS。

| 指标 | 基线 Z | 基线 Y | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,561** | 2,095,484 | **+77** |
| SORRIED | **74** | 75 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,219 | 5,219 | 0 |
| K_UNIVERSE | 2,108,677 | 2,108,564 | +113 |
| COVERAGE | 99.3796% | 99.3797% | −0.0001pp |
| 口径 II（ex-Cases） | K_REACH **35,138** / SORRIED **74** / AXIOM **585** / UNIVERSE **46,697** | 35,061 / 75 / 585 / 46,584 | +77 / −1 / 0 / +113 |
| TOTAL_VALUE_DECLS | 2,094,887 | 2,094,810 | +77 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.RRCWNSJ_p26`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 与基线 Y/X/W **逐字节 IDENTICAL**。

**判读**：`RRCWNSJ_p26` 的证明体（`RRCWNS_weak` / `IMJXPHRv2` / `w6a_*` kit）入锥 ⇒
reach **+77**、universe +113（其中 19 条 w3 引理不可达 + 证明体新可达件）；**SORRIED −1 是真还债**
（J 收工后第一条：不同于 `pkLeafRankCriticalEdge` 与 `mnt11_anchor`）。剩余 **74** =
Assembly 56（55 `nli*` + 1 hLP）+ **Text 18**。

### 基线 AA：general_482 真证收口 @ `0a1ff76d`（2026-11-12）

> 触发：`g482-482-w4` 落库 `0a1ff76d`（`general_482_deformation_p21` 本体，HOL
> `CUXVZOZ.hl:3649-4289` 640 行 → Lean **+764/−5**，LA21 sorry-decls 3→2，探针标准三）。
> Assembly 走岛协议重编（**RC=0 / 0 err / 61 sorry-decls / 110 warn**，与基线 Z 逐项相同）
> → `Final` 重编根面探针 → 仪器原样换装 `docs/e2e-reachability-map.tsv`
> （**5,898 行**，+1 = SORRIED −1 而 K_MODULES +2）；manifest `--check` PASS。

| 指标 | 基线 AA | 基线 Z | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,904** | 2,095,561 | **+343** |
| SORRIED | **73** | 74 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,221 | 5,219 | +2 |
| K_UNIVERSE | 2,108,747 | 2,108,677 | +70 |
| COVERAGE | 99.3910% | 99.3796% | +0.0114pp |
| 口径 II（ex-Cases） | K_REACH **35,481** / SORRIED **73** / AXIOM **585** / UNIVERSE **46,767** | 35,138 / 74 / 585 / 46,697 | +343 / −1 / 0 / +70 |
| TOTAL_VALUE_DECLS | 2,095,230 | 2,094,887 | +343 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.general_482_deformation_p21`}**，added = ∅。
**Axiom 名单 diff = 0/0**（585 对逐行相同）。根面 589 与基线 Z/Y/X/W **逐字节 IDENTICAL**
（`root.txt` md5 `246e952c…` 与 mntdedup 验收留存的基线副本同哈希）。

**判读**：`general_482` 证明体（19 条 `g482w3_*` 求和 lemma + 变形/最小性主链）入锥 ⇒
reach **+343**、universe 仅 +70（w3 kit 多数不可达）；**MODULES +2** = 证明体点亮 2 个此前
不可达模块。**SORRIED −1 是真还债**（Text 章级 18→17）。剩余 **73** =
Assembly 56（55 `nli*` + 1 hLP）+ **Text 17**。派生 `CUXVZOZ_p21`/`CJBDXXN_p21`
同转标准三 ⇒ JCYFMRP / TFITSKCv1 / TFITSKC / LA33 三件 / SCS_6M1 集群闸门开。

### 基线 AB：la22emptykit 七件落库 @ `2201350f`（2026-11-12）

> 触发：`la22emptykit-w1` 落库 `2201350f`（LA22 七件真证，+244/−7，文件级 sorry 70→63）。
> Assembly 岛协议重编（RC=0 / 0 err / 61 sorry-decls / 110 warn，与基线 AA 逐项同）→ Final →
> 仪器原样换装（**5,898 行**，行数不变）。manifest `--check` PASS。

| 指标 | 基线 AB | 基线 AA | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,904** | 2,095,904 | 0 |
| SORRIED | **73** | 73 | 0 |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,221 | 5,221 | 0 |
| K_UNIVERSE | 2,108,775 | 2,108,747 | **+28** |
| COVERAGE | 99.3896% | 99.3910% | −0.0014pp |
| 口径 II（ex-Cases） | K_REACH **35,481** / SORRIED **73** / AXIOM **585** / UNIVERSE **46,795** | 35,481 / 73 / 585 / 46,767 | 0 / 0 / 0 / +28 |
| TOTAL_VALUE_DECLS | 2,095,230 | 2,095,230 | 0 |

**SORRIED 清单 diff = 0/0；Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**
（`namespace Kepler` 探针，md5 `246e952c…`）。

**判读**：**cone-neutral**——7 件均不在可达 SORRIED 名单（TSV 全表 grep 命中 0；消费者
`empty_6T1/5T1` 仍是 `sorry`，`sorry` 证明体不引用前置），**文件级 −7 属资产不是锥内还债**。
K_UNIVERSE +28 = `la22ee_vv` + 3 个 mod-arith helper 等私有件（不可达）⇒ COVERAGE 微降是分母涨。
**工具 ERRATA**：根面探针若写在 `namespace Kepler` 外，`#print axioms` 打印全限定名
（`Kepler.Graphs.…`），与基线短名格式不同 ⇒ **逐字节比对假红**；固定格式见 handoff pit 18。

### 基线 AF：TFITSKC + hNL 接线 @ `766f8896`（2026-11-13）

> 触发：`5a1306fe`（`JCYFMRP_V2`∈-叉 + `JCYFMRP_V3`）+ 本档两笔真还债：`TFITSKC_p27`（K2 门兑现，
> tfitskc-w1）+ **`nliRest1965189142a := packIneqABIEFJHUa`（BIEFJHU-a TM pilot 闭环，300 叶
> `by decide +kernel` 证书入锥，零新增公理）**。仪器原样换装（**5,912 行**，证书模块入表）。manifest `--check` PASS。

| 指标 | 基线 AF | 基线 AE | Δ |
|---|---:|---:|---:|
| K_REACH | **2,097,556** | 2,096,154 | **+9,402** |
| SORRIED | **67** | 69 | **−2** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,241 | 5,221 | **+20** |
| K_UNIVERSE | 2,110,383 | 2,108,976 | +1,407 |
| COVERAGE | 99.3922% | 99.3920% | +0.0002pp |
| 口径 II（ex-Cases） | K_REACH **35,856** / SORRIED **67** / AXIOM **585** / UNIVERSE **47,126** | 35,731 / 69 / 585 / 46,996 | +125 / −2 / 0 / +130 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.TFITSKC_p27`、`Kepler.Assembly.nliRest1965189142a`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：**双台阶真还债**——TFITSKC 是 Text 12 之一；接线是 Assembly 56 条 nli* 的首条实质清偿
（证书信任类别**优于** native_decide：纯内核归约无编译器信任，585 基座分毫未动）。K_REACH +9,402 =
300 叶证书树 + TFITSKC/JCYFMRP_V2/V3/jkqewgv1 证明体入锥；MODULES +20 = 证书模块首次可达。
剩余 **67** = Assembly 55（54 `nli*` + 1 hLP）+ **Text 12**。

### 基线 AR：cases 压缩 + wt1 闭合后仪器重跑（SORRIED 51→48）@ 工作树（2026-11-27）

> 触发：两件结构性变化 + 一次仪器重跑。① 2026-11-19 `cases-swap-p0-w1` 把
> `CQITNPEAx3725403817` 的 **2,777-shard G4 replay 树**（1,996,635 行）换成 3 张
> x-space Bernstein 叶 + arctan 桥（~47k 行，−97.6%）；② 2026-11-26 `4bcbd7ad`
> wt1 全量证书闭合（SORRIED 49→48），`Kepler.Text.TaylorSecond` 生成证书模块入锥；
> ③ 2026-11-27 Probe A 补池（Pent + HullT5–T15）后用 fresh `Assembly.olean`
> 重跑仪器。
>
> 实测（`e2e_reach_map` 原样，TSV **9,686 行**；已换装
> `docs/e2e-reachability-map.tsv`）：`K_REACH` **315,346** / `SORRIED` **48**
> （−3；清单 diff：closed 恰 `{nliCell3QZECFICwt0sqrt8, nliCell3QZECFICwt1,
> nliCell3QZECFICwt2A}`、added ∅）/ `K_AXIOM` **585**（0/0，名单逐行同序）/
> `K_MODULES` **9,034** / `K_UNIVERSE` **387,267** / COVERAGE **81.4286%** /
> 口径 II **290,368 / 48 / 585 / 335,356**；`TOTAL_VALUE_DECLS` 314,639。
>
> 构成：**SORRIED 48 = Assembly 48（47 `nli*` + 1 hLP），Text 0**；
> 48/48 与 `docs/obligations.tsv` 名单精确相等。
>
> **跨基线不可比警告**：全口径 `K_REACH` 2,108,657→315,346（−1,793,311）主要来自
> ①的机械树压缩，不是证明回退；`K_UNIVERSE` 2,140,793→387,267 同因。口径 II
> 39,125→290,368 来自 ②的 wt1 生成证书入锥（`Kepler.Text.TaylorSecond` ~251k
> 声明），不是人工数学树突然变大。COVERAGE 98.5%→81.43% 是压缩后旧 Cases
> 声明仍留在 import universe、但已不在 proof-term 树内的结果；覆盖率不是单调
> 质量指标，SORRIED / AXIOM 才是债务轴。
>
> 仪器命令（**不要加 `--run`**：脚本没有 `main`，`--run` 会在脚本执行完后报
> `unknown declaration 'main'` 并 rc=1）：
> `cd lean && nice -n 19 lake env lean -M 24576 scripts/e2e_reach_map.lean > /tmp/reachmap.out`。
> 本次 wall **506.43 s** / 峰值 RSS **10.10 GB**（`/usr/bin/time -l`）。

### 基线 AQ：`nliTskXLLIPLS` 真证（SORRIED 52→51）@ `e4c384e6`（2026-11-18）

> 触发：`tskasm-land-w1` 三笔落地——`58ade83a`（6,612 leaf 源：5,012 old + 200
> famA + 1,400 famB，机械生成 Rule P）、`c940aae7`（装配层 202 模块/23,832 行：
> `PosTree` 泛型覆盖树 + 199 shard cap48 + `TskXLLIPLS` 骨架 + `PackIneqTskXLLIPLSClose`）、
> `e4c384e6`（`Assembly.nliTskXLLIPLS` sorry → `Kepler.Text.packIneqTskXLLIPLS`，
> Assembly sorry 58→57）。两处人拍板位点 `tsk_atan1_eval`/`tsk_box_eq` 均 `rfl` 一次通过。
>
> 实测（`e2e_reach_map` 原样，TSV 12,795 行）：`K_REACH` **2,108,657（+7,459）** /
> **SORRIED 51**（−1；清单 diff：closed 恰 `{Kepler.Assembly.nliTskXLLIPLS}`、
> added ∅）/ **`K_AXIOM 585`（0/0）** / `K_MODULES` **12,140（+6,818）** /
> `K_UNIVERSE` **2,140,793（+27,341）** / COVERAGE **98.4989%**（−0.9213pp，
> 6,612 叶模块入 universe；树指标绝对值增长）/ 口径 II **39,125 / 51 / 585 / 49,868**；
> `TOTAL_VALUE_DECLS` 2,107,968（+7,568）。
>
> 构成：**SORRIED 51 = Assembly 51（50 `nli*` + 1 hLP），Text 0**。
> 编排者闸：三笔 commit；6,815 文件 MANIFEST sha `-c` 全 OK；装配全链从仓库落地源
> 重编 RC=0/0 err（PosTree 3.4s / 5 shard 抽样 3.7s 个 / 骨架 6s / Close 4.3s /
> Assembly 43s / Final 6.9s）；`#print axioms` 亲跑 `TskXLLIPLS_pos` /
> `packIneqTskXLLIPLS` / `Assembly.nliTskXLLIPLS` 全标准三；根面
> `the_kepler_conjecture_e2e` = **589 = 585 native + 标准三 + `sorryAx`**，
> 与基线 AP **逐条集合相同**（new∖base = ∅、base∖new = ∅）。
>
> 判读：K_REACH +7,459 显著小于 6,612 叶 × 5 声明，原因 = `decide +kernel` 的证明项
> 不引用 `kParams`/`kBox` 数据（数据只在类型里，proof-term 遍历不展开类型）；
> 入树的是每叶 `_pos`/`_check` + PosTree/shards/skeleton 胶合件。这是「证书工具
> 在类型层、证明项只带判定结果」的正常形态，不是仪器漏计。

### 基线 AP：`nliCell3QZECFICwt0corner` 真证（SORRIED 53→52）@ `83144d4d`（2026-11-17）

> 触发：`math5-w4` 件 1/5 交付——`NliBanks18.lean` 新文件 2,970 行（§8 mega-lemma
> 拆 15 独立引理：solA/B/C + dihA/dihY×2 六槽 HasDerivAt → 组合 → pc3-unfold →
> 单调下界 **0.0094**；新引理 `nb18_dih_swap23`；零 `set`、零 sorry/axiom）+
> `Assembly` +3/−1（import + `nliCell3QZECFICwt0corner := Kepler.NliBanks18.nb18_bank`；
> 删除面恰 = sorry 行、陈述逐字未动）。
>
> 实测（`e2e_reach_map` 原样，TSV 5,978 行）：`K_REACH` **2,101,198（+113）** /
> **SORRIED 52**（−1；清单 diff：closed 恰 `{Kepler.Assembly.nliCell3QZECFICwt0corner}`、
> added ∅）/ **`K_AXIOM 585`（0/0）** / `K_MODULES` **5,322（+4）** /
> `K_UNIVERSE` **2,113,452（+366）** / COVERAGE **99.420190%**（−0.0119pp，证明体入 universe）；
> 口径 II **39,092 / 52 / 585 / 49,789**。
>
> 构成：**SORRIED 52 = Assembly 52（51 `nli*` + 1 hLP），Text 0**。
> 编排者闸：NliBanks18 直编 RC=0/0 err；Assembly 岛编 RC=0 46.9s；
> `#print axioms` 亲测 `nb18_bank`/`nb18_bank_of_mono`/`Assembly.nliCell3QZECFICwt0corner`
> 全标准三；根面 589 = 585 native + 标准三 + `sorryAx`（计数与基线一致）。
> 在飞：`math5-w4` 件 2/5 `nliCell3QZECFICwt0sqrt8`（复用同套槽件配方）。

### 基线 AO：`nliRestQITNPEA4003532128a` 真证（SORRIED 54→53）@ `06285994`（2026-11-15）

> 触发：`qitnpea-w1` 交付——纯代数真证（`NliQitnpea.lean` +142；`Assembly` 1 import + body；
> `y3=y4=y5=√2 ⇒ x3=x4=x5=2`；`δ4=x1(x2+x6−x1)`、`δ=(x2x6)(8−x1)−2(x1−(x2+x6))²`；
> u/t 凹二次 + 弦线 cut；`δ>0.14` 余量 **0.1759**，数值真 min **0.31759**；零证书、零新增公理）。
>
> 实测（`e2e_reach_map` 原样，5,975 行）：`K_REACH` **2,101,085（+1）** /
> **SORRIED 53**（−1；`--- SORRIED ---` 清单 diff：closed 恰
> `{Kepler.Assembly.nliRestQITNPEA4003532128a}`、added ∅）/ **`K_AXIOM 585`（0/0）** /
> `K_MODULES` **5,318（+1）** / `K_UNIVERSE` **2,113,086（+1）** /
> COVERAGE **99.432063%**（+0.0000002pp，几乎不变）；口径 II **38,979 / 53 / 585 / 49,423**；
> `TOTAL_VALUE_DECLS` 2,100,400（+1）。
>
> 构成：**SORRIED 53 = Assembly 53（52 `nli*` + 1 hLP），Text 0**。
> TSV 换装 **5,975 行**；`trust_manifest.py --check` PASS；根面 589 逐字节同（md5 `246e952c…`）。

### 基线 AN：`nliPackIneqDefA` 接线（SORRIED 55→54）@ `a09ad494`（2026-11-15）

> 触发：`nli-triage-w1` 交付——`Assembly.lean` +14/−2（1 行 import `PackingAuto22PackIneqA`
> + `nliPackIneqDefA` body 纯接线；`UKBRPFE`/`WAZLDCD`/`BIEFJHU` 三组件全部在库真证；
> 陈述逐字未动、零新增公理）。同批锥外：`nli-precision-w1` `2fd799ff`（`atan1_box` 两叶
> 内核 PASS、全盒复刻 0→5,012/6,512）、`tmparams-w1` `02839181`（`pipeline/interval` 外部
> `TMParams` 生成器 +1,533，不入锥）。
>
> 实测（`e2e_reach_map` 原样，输出 5,975 行；`/tmp/reachmap_AN.out`）：
> `K_REACH` **2,101,084（+412）** / **SORRIED 54**（−1；`--- SORRIED ---` 清单逐行 diff：
> closed 恰 `{Kepler.Assembly.nliPackIneqDefA}`、added ∅）/ **`K_AXIOM 585`（0/0）** /
> `K_MODULES` **5,317（+4）** / `K_UNIVERSE` **2,113,085（+425）** /
> COVERAGE **99.432063%**（分母涨得更快，微降 −0.0005pp）；口径 II **38,978 / 54 / 585 / 49,422**；
> `TOTAL_VALUE_DECLS` 2,100,399（+412）。
>
> 构成：**SORRIED 54 = Assembly 54（53 `nli*` + 1 hLP），Text 0**。
> TSV 换装 **5,975 行**；`trust_manifest.py --check` PASS（585/585、0 形状未知、三区间
> 0 空隙 0 重叠、pins OK）；根面 589 逐字节同（md5 `246e952c…`）。
>
> 判读：K_REACH +412 / MODULES +4 = 接线证明体（6 个组件 + `packIneqAWAZLDCD` 的证书树）
> 首次入锥；COVERAGE 微降是 UNIVERSE +425 的正常分母效应，非退步。

### 基线 AM：Text 清零（SORRIED 56→55）@ `98414950`（2026-11-14）

> 触发：`hexfour-w1` 交付——OCBICBY 收线：HOL **四项和**路线（不走被证假的 `ht4nn`）。
> `LocalAuto19Four` +804（`r755` 的 `f1/f2` 泛化 + 234/126/135 三层链 +
> `terminal_hex_taum_four_p19`）+ `LocalAuto22Close` +462/−4（`empty6T1_hex_bridge_four_p22` +
> `empty_6T1_p22` + `OCBICBY_6T1_p22` + `OCBICBY_p22` 14 元总装配；删除面恰 2 条 `sorry`）。
> 同批（AL→AM 之间）：`hE` 收线 `252a9777`（`LocalAuto19Euler` +550 + Close +30）。
> **ER**：`ht4nn` 箱陈述为假（内核反例 `taum 2 2 2 2 (883/256) 2 < 0`、`ht4nn_box_false`；
> 上游 "箱 min≈1.07" 是脚本 bug，真下界 ≈ −0.55）⇒ `_of_ht4nn`/`_only` vacuous（不删不用）；
> 6T1 改走 HOL 四项和（`0.712 ≤ Σ4 tau3`，第四耳可为负）。
> 仪器原样换装（**5,972 行**，+1）；manifest `--check` PASS。

| 指标 | 基线 AM | 基线 AL | Δ |
|---|---:|---:|---:|
| K_REACH | **2,100,672** | 2,100,373 | +299 |
| SORRIED | **55** | 56 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,313 | 5,311 | +2 |
| K_UNIVERSE | 2,112,660 | 2,112,607 | +53 |
| COVERAGE | 99.4326% | 99.4209% | +0.0117pp |
| 口径 II（ex-Cases） | K_REACH **38,972** / SORRIED **55** / AXIOM **585** / UNIVERSE **49,403** | 38,673 / 56 / 585 / 49,350 | +299 / −1 / 0 / +53 |
| TOTAL_VALUE_DECLS | 2,099,987 | 2,099,688 | +299 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.OCBICBY_p22`}**，added = ∅。
**Axiom 名单 diff = 0/0**（585/585 逐行同）。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`；
`sorryAx` 仍由 Assembly 的 54 `nli*` + 1 hLP 供给）。

**判读**：**Text 0**；SORRIED 55 = **Assembly 55（54 `nli*` + 1 hLP）**。K_MODULES +2 =
`LocalAuto19Euler` + `LocalAuto19Four`；K_REACH +299 = 四项和链 + 14 支总装配的证明体入锥。
`JEJTVGB_case_breakdown_p16` 在 LA16 重编后 **标准三**（terminal case breakdown 不再带 `sorryAx`）。
**孤儿/遗留**：`OCBICBY_p22` 的旧 `ht4nn` 条件件（`_of_ht4nn`/`_only`）与 `empty_6T1_p22_of_ht4nn*`
保留但 vacuous（不删不用）；LA23 四条 + `TameLp.fully_surrounded_perimeter_bound` 文件级 sorry
仍在（锥外）。**剩余全部 = 数值证书层**（54 `nli*` + hLP）。

### 基线 AL：LFLACKU 收线（Text 2→1）@ `e1e52ad6`（2026-11-14）

> 触发：`lflacku-w1` 交付——`LFLACKU_p23` 出锥（`e1e52ad6`：新模块 `LocalAuto23Jotswix`
> +551/−0，把 LA23 Section A 的 3 件以**逐字节同陈述、加撇新名**真证：
> `TAUM_EXTREMAL_p23'` / `TAUM_STD_POS_p23'` / `LFLACKU_p23'`（全标准三；含私有 HOL 箱形
> `taum_attains_inf_box_jx`，机器见证 LA23 原 `taum_attains_inf_p23` 陈述缺 HOL 六箱、
> y4 槽不连续）；`LocalAuto16` +2/−1 改道（`:497` `LFLACKU_p23 h` → `LFLACKU_p23' h`）。
> LA23 原四条一行不动、成文件级孤儿。仪器原样换装（**5,971 行**）；manifest `--check` PASS。

| 指标 | 基线 AL | 基线 AK | Δ |
|---|---:|---:|---:|
| K_REACH | **2,100,373** | 2,100,351 | +22 |
| SORRIED | **56** | 57 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,311 | 5,310 | +1 |
| K_UNIVERSE | 2,112,607 | 2,112,558 | +49 |
| COVERAGE | 99.4209% | 99.4222% | −0.0013pp |
| 口径 II（ex-Cases） | K_REACH **38,673** / SORRIED **56** / AXIOM **585** / UNIVERSE **49,350** | 38,651 / 57 / 585 / 49,301 | +22 / −1 / 0 / +49 |
| TOTAL_VALUE_DECLS | 2,099,688 | 2,099,666 | +22 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.LFLACKU_p23`}**，added = ∅。
**Axiom 名单 diff = 0/0**（585/585 逐行同）。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：Text 2→1（余 `OCBICBY_p22`）。K_MODULES +1 = `LocalAuto23Jotswix`；K_REACH +22 = 该模块
22 条声明（3 公开孪生 + 19 private kit）全部经 `LFLACKU_p23'` 进入锥；K_UNIVERSE +49 = 上述 22 +
自 AK 以来 cone-neutral 的 Close/LA22 新声明（D2 `5251d592`、D4 `a3a41000` 的支产品等，入 env
但不可达）⇒ COVERAGE −0.0013pp 为分母增长快于分子的算术效应。
**孤儿记账**：LA23 四条（`taum_attains_inf_p23` / `TAUM_EXTREMAL_p23` / `TAUM_STD_POS_p23` /
`LFLACKU_p23`）文件级 sorry 仍在（锥外、不删不改）。若将来做文件级清零：`taum_attains_inf_p23`
按 HOL `JOTSWIX.hl:9` 走 SF 补六条箱约束（约 40 行，复用 `taum_attains_inf_box_jx`）。
**注**：`LocalAuto16.JEJTVGB_case_breakdown_p16` 仍带 `sorryAx`（其余 22 支 terminal 箭头，含
`OCBICBY_p22`），与基线 AK 同；OCBICBY 14 支中 12 支产品已在库（cone-neutral）。

### 基线 AK：perimeter 收线（Text 3→2）@ `dc998142`（2026-11-14）

> 触发：`perimb1-w1` 交付——`fully_surrounded_perimeter_bound` 出锥（`dc998142`：W44
> `pW44_back1_2`/`pW44_backUnion` 移植 HOL `NKEZBFC.hl:2346-2583`；`W42V5`/`FinalV5` 零槽链；
> `TameLpPerimeter` copy-rename `fully_surrounded_perimeter_bound'`/`MQMSMAB'`；`Assembly` 2 行
> `MQMSMAB→MQMSMAB'`）。B1-as-stated 先被机器判假（B1 ⇒ 整条轨道落 `span{p,vv1}`），
> SF 批内部槽后按 HOL 的 run 内 1_2 重建。
> 同批：OCBICBY 收口汇点 D1 `60ee3305`（4 声明逐字节下移 `LocalAuto22Close`，cone-neutral；
> `OCBICBY_p22` 模块列由 `LocalAuto22` 变 `LocalAuto22Close`，名字不变）。
> 仪器原样换装（**5,971 行**，+63）；manifest `--check` PASS。

| 指标 | 基线 AK | 基线 AJ | Δ |
|---|---:|---:|---:|
| K_REACH | **2,100,351** | 2,099,226 | +1,125 |
| SORRIED | **57** | 58 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,310 | 5,246 | +64 |
| K_UNIVERSE | 2,112,558 | 2,111,615 | +943 |
| COVERAGE | 99.4222% | 99.4133% | +0.0089pp |
| 口径 II（ex-Cases） | K_REACH **38,651** / SORRIED **57** / AXIOM **585** / UNIVERSE **49,301** | 37,526 / 58 / 585 / 48,358 | +1,125 / −1 / 0 / +943 |
| TOTAL_VALUE_DECLS | 2,099,666 | 2,098,541 | +1,125 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.TameLp.fully_surrounded_perimeter_bound`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：Text 3→2（余 `LFLACKU_p23` / `OCBICBY_p22`）。K_MODULES +64 = `TameLpPerimeter` 新 import
带入的 W 链闭包（W44/W42V5/FinalV5 及其上游）；K_REACH +1,125 = 该闭包的声明与证明体。
**孤儿记账**：`TameLp.fully_surrounded_perimeter_bound` 本体仍 sorry（文件级），但其锥内消费者已被
`MQMSMAB'` 替换 ⇒ 不可达、不计入 SORRIED；不删不改（方案 A kit 上移 ~984 行留作文件级清零选项）。
**注**：测量点 `dc998142`；其后 D2 `5251d592` 只向 Close 加私有证明件（`empty_5T1` 仍未被可达体消费），
cone-neutral，SORRIED 不变。

### 基线 AJ：VASYYAU 闸族收线（四 master 4/4 + 三目标 3/3）@ `4750bc3f`（2026-11-14）

> 触发：VASYYAU 闸族战役（V1–V25 + K6/K7/K8 ladder 共 33 笔落库，编排者 = ZCode 主会话；详见 pq 续1120）。
> 锥内清偿三件：`NWDGKXH_p32`（`ecb95f82`，K6 收线）、`YOBIMPP_p32`（`6174e197`，K7 收线）、
> `MIQMCSN_p32`（`4750bc3f`，K8 终局）。同批非锥内资产：LA1 四 master kit 4/4（陈述逐字节同形）、
> `LocalAuto23Vas` 簇 14/14 零 sorry、LocalConcl 四 discharge 转标准三、`LocalAuto32` sorry 60→0。
> kimi code 侧 `SCS_5M2_IMP_SCS_5T1_p29` 已证（5M2 批次）亦在本基线内。
> 仪器原样换装（**5,908 行**，+1）；manifest `--check` PASS。

| 指标 | 基线 AJ | 基线 AI | Δ |
|---|---:|---:|---:|
| K_REACH | **2,099,226** | 2,098,014 | +1,212 |
| SORRIED | **58** | 62 | **−4** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,246 | 5,241 | +5 |
| K_UNIVERSE | 2,111,615 | 2,110,736 | +879 |
| COVERAGE | 99.4133% | 99.3973% | +0.0160pp |
| 口径 II（ex-Cases） | K_REACH **37,526** / SORRIED **58** / AXIOM **585** / UNIVERSE **48,358** | 36,314 / 62 / 585 / 47,479 | +1,212 / −4 / 0 / +879 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.SCS_5M2_IMP_SCS_5T1_p29`, `Kepler.Text.NWDGKXH_p32`,
`Kepler.Text.YOBIMPP_p32`, `Kepler.Text.MIQMCSN_p32`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：Text 7→3。三条 p32 链的证明体入锥（K6 4M6 ladder + K7 4M7 ladder + K8 4M8 ladder），
K_UNIVERSE +879 与 reach +1,212 的差额 = 私有 kit（不可达）。**零装债**：closed 之外 added = ∅。
剩余 **58** = Assembly 55（54 `nli*` + 1 hLP）+ **Text 3**
（`LFLACKU_p23` / `OCBICBY_p22` / `fully_surrounded_perimeter_bound`）。

### 基线 AI：四车道批次（6I1 / LA33 / LA18 / OCBICBY-kit）@ `f5f96b8b`（2026-11-13）

> 触发：`a7e699d1`（sc6i1close-w1：LocalConcl 三件，+102/−11）+ `24725045`（la33keys-w1：
> LA33 两件 + `ARDBZYE_p33`，+114/−9）+ `23c16896`（k4c5m2-w1：LA18 三件，+184/−11）+
> `f5f96b8b`（ocbicby-w3：`empty_4T4`/`empty_4T5`，+411/−0）。前三笔锥内真还债，末笔 cone-neutral。
> 仪器原样换装（**5,907 行**，−3 = SORRIED −3）。manifest `--check` PASS。

| 指标 | 基线 AI | 基线 AH | Δ |
|---|---:|---:|---:|
| K_REACH | **2,098,014** | 2,097,746 | +268 |
| SORRIED | **62** | 65 | **−3** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,241 | 5,241 | 0 |
| K_UNIVERSE | 2,110,736 | 2,110,685 | +51 |
| COVERAGE | 99.3973% | 99.3870% | +0.0103pp |
| 口径 II（ex-Cases） | K_REACH **36,314** / SORRIED **62** / AXIOM **585** / UNIVERSE **47,479** | 36,046 / 65 / 585 / 47,428 | +268 / −3 / 0 / +51 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.SCS_4I1_IMP_SCS_4I2_p33`,
`Kepler.Text.SCS_4I2_IMP_SCS_4T1_p33`, `Kepler.Text.SCS_6I1_BERAK_BY_CSTAB`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：Text 10→7。K_REACH +268 = 三条链的证明体入锥（6I1 链、LA33 两件、wrapper 消费）；
K_UNIVERSE +51 远小于 reach（新增私件全部可达）。**零装债**：三件的新证明未拉入任何在案 sorry
（closed 之外 added = ∅）。剩余 **62** = Assembly 55（54 `nli*` + 1 hLP）+ **Text 7**
（`LFLACKU_p23` / `MIQMCSN_p32` / `NWDGKXH_p32` / `YOBIMPP_p32` / `OCBICBY_p22` /
`SCS_5M2_IMP_SCS_5T1_p29` / `fully_surrounded_perimeter_bound`）。同批非锥内资产：
`23c16896` LA18 三件（`azim_dih_y` / `planar_deform_dist` / `ARCV_ADD_AFF_GE`）、
`f5f96b8b` LA22 `empty_4T4`/`empty_4T5`（OCBICBY 14 前提 10 已证）。
勘误：`deform_planar_exists_p21`（LA21:1799）实测含 `sorryAx`（k4cprep-w3「已证」作废）；
`vv_split_azim_generic` 的 `EGHNAVX`/`sum4_azim_fan` 上游已在库、SCC 无环（配方 600–800 行）。

### 基线 AH：URRPHBZ2 真证 @ `59208114`（2026-11-13）

> 触发：urrcellbody-w7 交付 `URRPHBZ2` 真证（PA13 +796/−1，唯一删除 = 本体 `sorry`；
> S1/S2/S3 kit + 五路分派，HOL URRPHBZ2.hl:215-969；w2→w7 前滚链，202.6 KB WIP 无损）。
> 仪器原样换装（**5,910 行**，−1 = 闭 URRPHBZ2）。manifest `--check` PASS。
> 同批 cone-neutral 资产（不改变本基线锥面）：`c8172dd0` LA27 公共 `JLXFDMJ_ge4_p27`
> （HOL `3 < s.k` 前提，免 SF wrapper）、`58517f80` vasw0-w1 恢复（YebwjngKit + CQAOQLR_p16 +
> WGDHPPI/YEBWJNG discharge）、`8231788d` k4cprep-w3 恢复（LA18 +135/−31，3 sorry）。

| 指标 | 基线 AH | 基线 AG | Δ |
|---|---:|---:|---:|
| K_REACH | **2,097,746** | 2,097,639 | +107 |
| SORRIED | **65** | 66 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,241 | 5,241 | 0 |
| K_UNIVERSE | 2,110,685 | 2,110,397 | +288 |
| COVERAGE | 99.3870% | 99.3955% | −0.0085pp |
| 口径 II（ex-Cases） | K_REACH **36,046** / SORRIED **65** / AXIOM **585** / UNIVERSE **47,428** | 35,939 / 66 / 585 / 47,140 | +107 / −1 / 0 / +288 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.URRPHBZ2`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：Text 11→10。K_REACH +107 = URRPHBZ2 证明体（S1–S3 共 18 个 `p13u_*` 私件 +
五路分派）入锥；K_UNIVERSE +288 > reach（私件/证明项辅助），COVERAGE 微降 0.0085pp
是分母涨，非回退。剩余 **65** = Assembly 55（54 `nli*` + 1 hLP）+ **Text 10**。

### 基线 AG：UAGHHBM_p30 真证 @ `156fabf8`（2026-11-13）

> 触发：uagbody 战役两笔收官——K14 kit `5f7c511a`（双 isScs private 件）+ 本体真证 `156fabf8`
> （LA30 +171/−18，HOL UAGHHBM.hl:2501-4099 Sections D–G；中断潮 w1→w2/w3 三代接力、零成果丢失）。
> 仪器原样换装（**5,911 行**，−1 = 闭 UAGHHBM_p30）。manifest `--check` PASS。

| 指标 | 基线 AG | 基线 AF | Δ |
|---|---:|---:|---:|
| K_REACH | **2,097,639** | 2,097,556 | +83 |
| SORRIED | **66** | 67 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,241 | 5,241 | 0 |
| K_UNIVERSE | 2,110,397 | 2,110,383 | +14 |
| COVERAGE | 99.3955% | 99.3922% | +0.0033pp |
| 口径 II（ex-Cases） | K_REACH **35,939** / SORRIED **66** / AXIOM **585** / UNIVERSE **47,140** | 35,856 / 67 / 585 / 47,126 | +83 / −1 / 0 / +14 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.UAGHHBM_p30`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：Text 12→11。UAGHHBM 本体 171 行真证接力链 = w1 完成证明（断于收尾验收）→ w2/w3 fresh 接管
逐字节核对 + 重跑验收（今日 15 例中断潮零成果丢失的证据链；WIP 落盘制成标配）。
剩余 **66** = Assembly 55（54 `nli*` + 1 hLP）+ **Text 11**。

### 基线 AE：JCYFMRP_p27 真证 @ `55512ac9`（2026-11-12）

> 触发：`55512ac9`（`JCYFMRP_p27` 真证，LA27 +824/−179，dagcut-w2/w2：解锁边 +import LA21 等
> 9 import + open Fan + 4 private kit + ~370 行证明体；FEKTYIY_p27 逐字节前移 169 行）。
> 仪器原样换装（**5,894 行**，−1 = SORRIED −1）。manifest `--check` PASS。

| 指标 | 基线 AE | 基线 AD | Δ |
|---|---:|---:|---:|
| K_REACH | **2,096,154** | 2,096,032 | **+122** |
| SORRIED | **69** | 70 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,221 | 5,221 | 0 |
| K_UNIVERSE | 2,108,976 | 2,108,839 | +137 |
| COVERAGE | 99.3920% | 99.3927% | −0.0007pp |
| 口径 II（ex-Cases） | K_REACH **35,731** / SORRIED **69** / AXIOM **585** / UNIVERSE **46,996** | 35,609 / 70 / 585 / 46,859 | +122 / −1 / 0 / +137 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.JCYFMRP_p27`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：**锥内真还债**。K_REACH +122 = JCYFMRP 证明体（4 私件 kit + 370 行主链）入锥；
K_UNIVERSE +137 略大于 reach（私有 helper 部分不可达）⇒ COVERAGE 微降 0.0007pp 是分母涨，非回退。
剩余 **69** = Assembly 56（55 `nli*` + 1 hLP）+ **Text 13**。LA27 剩 3 sorry：
TFITSKCv1/TFITSKC（K2 波在飞，agent-9）+ JLXFDMJ（K4b 巨件）。

### 基线 AD：ox3q1h + K3 簇收口 @ `cc33026a`（2026-11-12）

> 触发：`2b634e5b`（`real_model_ox3q1h_merge` 真证，PA25 +800/−4，ox3q1h-w1：53 叶 case 树 +
> 私件装配器；体量超 EST 170–240 系 HOL `partial_merge` 的 ML 求值在 Lean 须物化为显式树）+
> `cc33026a`（K3 EDGE 簇收口，LA33 +452/−14，k3edge-w1 续派：kit 5 件 + 本体
> `MM_4I2_IMP_4T2_4T1_p33`；原始对 = `CUXVZOZ_p21`/`CJBDXXN_p21` 实例——dagcut `04ab3cac`
> 解环 `LA33→LA21` 后兑现）。仪器原样换装（**5,895 行**，−2 = SORRIED −2）。manifest `--check` PASS。

| 指标 | 基线 AD | 基线 AC | Δ |
|---|---:|---:|---:|
| K_REACH | **2,096,032** | 2,095,920 | **+112** |
| SORRIED | **70** | 72 | **−2** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,221 | 5,221 | 0 |
| K_UNIVERSE | 2,108,839 | 2,108,791 | +48 |
| COVERAGE | 99.3927% | 99.3897% | +0.0030pp |
| 口径 II（ex-Cases） | K_REACH **35,609** / SORRIED **70** / AXIOM **585** / UNIVERSE **46,859** | 35,497 / 72 / 585 / 46,811 | +112 / −2 / 0 / +48 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.real_model_ox3q1h_merge`、`Kepler.Text.MM_4I2_IMP_4T2_4T1_p33`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（md5 `246e952c…`）。

**判读**：**双台阶锥内真还债**（两件均在 AC 名单：ox3q1h = 闭包矩阵 strict GO，K3 本体 = row 8 目标）。
K_REACH +112 = 两个证明体（53 叶装配器 + EDGE 簇 6 件）入锥；K_UNIVERSE +48 同向。剩余 **70** =
Assembly 56（55 `nli*` + 1 hLP）+ **Text 14**。附带：`pkrmQuarter` 随 ox3q1h 转标准三；
K3 簇 LA33 只剩 2 件簇外债（`SCS_4I2_IMP_SCS_4T1_p33`/`SCS_4I1_IMP_SCS_4I2_p33`，被
JCYFMRP_V3/JLXFDMJ 族卡，矩阵 row 9/10）。

### 基线 AC：VPWSHTO_p15 真证 @ `e5a06c77`（2026-11-12）

> 触发：`vpwshto-w1` 落库 `e5a06c77`（`VPWSHTO_p15` 真证，+280/−1，LA15 文件级 sorry 11→10；
> 附 `VPWSHTO_PRIME_p15` 同转标准三）+ 注释清理 `b0306f50`（DISCHARGES 注册表移除已证件，零语义）。
> Assembly 岛协议重编（RC=0 / 0 err / 61 sorry-decls / 110 warn）→ Final → 仪器原样换装
> （**5,897 行**，−1 = SORRIED −1）。manifest `--check` PASS。

| 指标 | 基线 AC | 基线 AB | Δ |
|---|---:|---:|---:|
| K_REACH | **2,095,920** | 2,095,904 | **+16** |
| SORRIED | **72** | 73 | **−1** |
| K_AXIOM | **585** | 585 | 0 |
| K_MODULES | 5,221 | 5,221 | 0 |
| K_UNIVERSE | 2,108,791 | 2,108,775 | +16 |
| COVERAGE | 99.3897% | 99.3896% | +0.0001pp |
| 口径 II（ex-Cases） | K_REACH **35,497** / SORRIED **72** / AXIOM **585** / UNIVERSE **46,811** | 35,481 / 73 / 585 / 46,795 | +16 / −1 / 0 / +16 |
| TOTAL_VALUE_DECLS | 2,095,246 | 2,095,230 | +16 |

**SORRIED 清单逐行 diff**：closed = **{`Kepler.Text.VPWSHTO_p15`}**，added = ∅。
**Axiom 名单 diff = 0/0**。根面 589 **逐字节 IDENTICAL**（`namespace Kepler` 探针 md5 `246e952c…`）。

**判读**：**锥内真还债**（`VPWSHTO_p15` 在基线 AA SORRIED 名单）；reach +16 = 自足解析证明体
（`p15w_chain4`/`p15w_yard`/`p15w_vpwshto2` 等）入锥；K_UNIVERSE +16 同量。附带收益
`VPWSHTO_PRIME_p15` 转标准三 ⇒ `empty_5T1` 的一条直缺口消除。剩余 **72** =
Assembly 56（55 `nli*` + 1 hLP）+ **Text 16**。

## v2.2 仪器校准：`.lake` 污染与 scratch farm（2026-11-03）

**症状**：直接拿主仓现成 olean 跑 e2e 会读到 `SORRIED 129`，而 HEAD `5384f11d` 的
TSV 是 123。原因不是脚本，而是**共享 `.lake` 被并行车道的 REWIRE/Stage-1 闸测试污染**：

- `lean/.lake/build/lib/lean/Kepler/Text/PackingAuto25.olean`（11:52 重建）里是
  `rdwkarcConcl_pc` 体，而当时 HEAD 源仍是 `RDWKARC_concl`（源 11:53 被回滚）；
- `Kepler/Assembly.olean` 也可能是闸测试态而非 HEAD 态。

**修复（standalone，禁 lake）**：在仓外建 scratch farm，硬链接镜像 `.lake` 的 Kepler
olean，然后用 `git show <ref>:<path>` 的源重建被污染模块：

```bash
REPO=/Users/zhangzhuo/repos/kepler-conjecture-lean4
LP=$(cat /tmp/lfainteg/asm_check/leanpath.txt)
FARM=/tmp/reachfarm
mkdir -p $FARM/lib $FARM/build/Kepler/Text
# 1) 镜像（硬链接，不动 .lake）
cp -Rl $REPO/lean/.lake/build/lib/lean/Kepler $FARM/lib/Kepler
cp -l  $REPO/lean/.lake/build/lib/lean/Kepler.olean $FARM/lib/Kepler.olean
# 2) 从 git 源（不是工作树）导出被判污染的模块
cd $REPO
git show 5384f11d:lean/Kepler/Text/PackingAuto25.lean > $FARM/build/Kepler/Text/PackingAuto25.lean
git show 5384f11d:lean/Kepler/Assembly.lean        > $FARM/build/Kepler/Assembly.lean
rm -f $FARM/lib/Kepler/Text/PackingAuto25.olean $FARM/lib/Kepler/Assembly.olean
cd $FARM/build
LEAN_PATH=$FARM/lib:$LP lean -o $FARM/lib/Kepler/Text/PackingAuto25.olean Kepler/Text/PackingAuto25.lean
LEAN_PATH=$FARM/lib:$LP lean -o $FARM/lib/Kepler/Assembly.olean Kepler/Assembly.lean
```

> 注意：镜像文件是 `.lake` 的**硬链接**，必须先 `rm` 再让 `lean -o` 写新文件，
> 否则会写穿到主仓 `.lake`。PA25 编译 ≈21 s，Assembly ≈32 s（本机）。

## v2.3 运行命令（standalone，不用 lake）

```bash
REPO=/Users/zhangzhuo/repos/kepler-conjecture-lean4
LP=$(cat /tmp/lfainteg/asm_check/leanpath.txt)
FARM=/tmp/reachfarm/lib        # 见 §v2.2；HEAD 态 olean farm
cd $REPO

# 默认根 = e2e
LEAN_PATH=$FARM:$LP nice -n 19 lean lean/scripts/e2e_reach_map.lean > /tmp/reachmap.out

# 任意根（环境变量 REACH_ROOT）
LEAN_PATH=$FARM:$LP REACH_ROOT=Kepler.Text.OXLZLEZ \
  nice -n 19 lean lean/scripts/e2e_reach_map.lean > /tmp/reach_oxlzlez.out

# 节点表（TSV，2M 行；见 §v2.4）
LEAN_PATH=$FARM:$LP DUMP_TREE=1 \
  nice -n 19 lean lean/scripts/e2e_reach_map.lean > /tmp/e2e-tree.tsv
```

读数时间（本机，2.08M 节点）：`reach` ≈ 95–100 s；`K_UNIVERSE` 的
`env.constants` 全扫描 ≈ 7 min（解释器逐项 fold，脚本默认执行；`DUMP_TREE=1`
时跳过）。`IO.monoMsNow` 在 `CoreM` 里返回 0（已知坑），计时请用 shell `time`。

## v2.4 DUMP_TREE 节点表（页面树数据）

`DUMP_TREE=1` 输出 `--- TREE ---` 段（TSV，首行表头）：

| 列 | 含义 |
|---|---|
| `name` | 声明全名 |
| `module` | `moduleOf`（`getModuleIdxFor?`；缺失时退化为名字前缀） |
| `kind` | `theorem` / `def` / `axiom` / `opaque` / `quot` / `induct` / `ctor` / `rec` |
| `directSorryAx` | 值里**直接**含 `sorryAx` |
| `parent` | 首次访问的父声明（根为空） |
| `childCount` | 值里 Kepler 直接依赖的**原始出现次数**（重复常量计多次） |
| `extCount` | 值里非 Kepler 直接依赖的出现次数 |
| `depth` | 首次访问深度（DFS 栈序，不是最小 BFS 深度） |
| `generated` | 机械证书层：模块名含 `Interval.Cases` / `Graphs.CertShards` / `Shard` / `CertTri|Quad|Pent|Hex`，或名字含 `_native_decide` |
| `treeChildCount` | 以本节点为首次父的子节点数（树边） |

同一段前还有两个模块聚合表：`--- MODULE TOP30 BY NODES ---` 与
`--- MODULE TOP10 BY SORRIES ---`（列：module / nodes / sorries / maxDepth / generated）。

---

# 归档：v1 地图（2026-10-22 ～ 2026-11-02）

> 以下为 v1 口径历史读数（旧指标 = SORRIED / 可达声明 / 可达公理），保留作审计；
> 其中「可达 Kepler 声明」用旧计数，不可与 v2 的 K-REACH 直接比较。

## 0. 头版

### 2026-10-26（上午，续 5）刻度（池C-W2 落库 `621a7566` 后重生成，TSV `bfe278b5`）

| 指标 | 值 | 变化 |
|---|---:|---|
| 直接 sorryAx 债务源 | **152** | −1：PA25 `K3_CC_WI_ALT`（parent `cc_4_cc_ke4`）出列——池C-W2 四件标准三（MCELL3_DIHX / WEDGE_UNIQUE_CC_CELL / K3_CC_WI_ALT / K3_CC_WIM_ALT）。diff 恰此一行删除、零新增 |
| 可达 Kepler 声明 | 218,326 | +29 |
| 可达 Kepler 公理 | 624 | 0 |

### 2026-10-26（上午）刻度（池C 落库 `db3ae79f` 后重生成，TSV `09f84c2e`）

| 指标 | 值 | 变化 |
|---|---:|---|
| 直接 sorryAx 债务源 | **153** | −2：PA25 `LEAF_RANK_REUHADY`（parent `c_4_azim_mcell_dih_y`）、`MCELL4_FULL_WEDGE`（parent `cc_4_cc_ke4`）出列——池C 五件标准三（REUHADY / MCELL3_DIHX_POS / LEAF_RANK_REUHADY / MCELL4_DIHX_AZIM / MCELL4_FULL_WEDGE）。diff 恰为此两行删除、零新增 |
| 可达 Kepler 声明 | 218,297 | +654（池C 新证明体 + PA24 `REUHADY_p24` 闭包入锥；W5a LA9 / W2 AzimBridge 不在锥内，零影响） |
| 可达 Kepler 公理 | 624 | 0 |

> 本日同批落库但**锥刻度 0** 的波：WSEWPCH W5a（LA9 四件，`b1e1224d`）、W2（AzimBridge 20 件，`057a0683`）——
> 它们是 W6 收官的前置资产，锥 +1 要等 TameLp 处 WSEWPCH 本体闭合才兑现。

### 2026-10-26（凌晨）刻度（TSV `cc3cb531` 后重生成）

| 指标 | 值 | 变化 |
|---|---:|---|
| 直接 sorryAx 债务源 | **155** | −1：PA3 `GRHIDFA_concl`（GRHIDFA W5 capstone + 九桩回填后出列，PA3 全模块归零）。diff 仅此一行删除、零新增 |
| 可达 Kepler 声明 | 217,643 | +315（GRHIDFA/FCHKUGT 五波私有 kit 入锥） |
| 可达 Kepler 公理 | 624 | 0 |

> **口径注**：PA3 文件级 bare sorry 9→0 是**文件刻度**；e2e 锥只记 `GRHIDFA_concl` 一个直源
> （其余八桩只被它消费、不被 Assembly 锥直达），故锥刻度 −1 而非 −9。此前 priority-queue
> 预告"−9 计分"系混用两种刻度，已更正。

| 指标 | 2026-10-22 | 2026-10-25 | 变化 |
|---|---:|---:|---|
| 可达 Kepler 声明 | 8,305 | **217,328** | +209,023（nli A1 把 CFWGKMBZ 证书接入 Assembly，证书闭包 ~206k 声明进锥；另加 PA25/PA15/PA11/N2 证明体；2026-10-23/25 填证连带 +825 私有 kit 声明入锥。全部内核检查、零新公理） |
| 直接 sorryAx 债务源 | 149 | **156** | 净 +7 = **真闭 −29 / 暴露 +36**。真闭：日间 −16（euler PA21 `mi_gamma3f`、P0 PA10 `RVFXZBU`、B3 `YIFVQDV_1`+`QZKSYKG1`、B4 `QZKSYKG2`、B7 `DDZUPHJ`、B8f `SLTSTLO2`、nli A1 `nliRestFWGKMBZ`、PA25 `cc_bool_model_data`、nli N2 `nliRest6096597438b`、PA15 `MCELL_ID_MXI_2`+`MCELL_ID_OMEGA_LIST_N`+`DIHX_SYM`、PA11 `k2Case`+`k3Subset`+`rogersInterVLemma`）；−2 TameLp `sum_tauVEF_upper_bound`、PA18 `cc_pe_exists`；−1 ContraFan `LEMMA_4_POINTS_FINAL`；−2（10-24）TameLp `ineq_tau3`、PA18 `pa18_ccCell_swap`（SF-50）；**−7（10-25 日间）：TameLp `ineq_tau{4,5,6}_tauVEF_std`（ykit10 装配）、PA25 `K4_CC_WI_ALT` / `MCELL4_AZIM_LT_PI` / `CC_CELL_WEDGE_MATCH_UH`（池A/池B 收割）、LA16 `JEJTVGB_p16`（三件套 HOL 忠实装配）；−1（10-25 晚）：PA21 `TSKAJXY_034`（Euler W1-W5 五波 + SF-51 双清偿后一行翻除，`#print axioms` 全净标准三，PA21 归零）**。**暴露 +36（10-25）：`JEJTVGB_p16` 翻除后其证明体消费 LA1 注册表 22 条 `*_concl` 条件箭头（全部 `:= sorry` shim）+ LA20 `AQICLXA`/`FZIOTEF`/`SCS_6I1_BERAK_BY_CSTAB` + LA22 `OCBICBY_p22`/`is_scs_3{M1,T1,T5}_p22` + LA23 `LFLACKU_p23`/`s_init_list_alt_p23` + LA24 `XWITCCN_CASE_{3,4,5,6}_IS_SCS_p24` + LA27 `EAPGLE_p27` + LA1 `WKEIDFT_concl`——这些债此前全被单个 shim `JEJTVGB_p16` 遮蔽，现按真实粒度入账（四单源侦察 §3.5 预判"只是把 SORRIED 换了个名字"，实测是换成了 36 个名字）。** |
| 可达 Kepler 公理 | 624 | **624** | 0（全部 `native_decide` 图 shard；interval 证书用内核 decide，不新增公理） |

**结论：主定理当前的实际债务源是 156 个声明（2026-10-25 晚 TSKAJXY_034 翻除后地图重生成；本行 diff 仅一行删除零新增）。等效口径：若不计 JEJTVGB 翻除暴露的 36 个上游 shim，与前版可比的数字是 128 − 8 = 120。** AJRIPQN 的五个名字
（`QZKSYKG1` / `QZKSYKG2` / `SLTSTLO2` / `DDZUPHJ` / `YIFVQDV_1`）、nli
`nliRestFWGKMBZ`/`nliRest6096597438b`、PA25 `cc_bool_model_data`、PA15
`MCELL_ID_MXI_2`/`MCELL_ID_OMEGA_LIST_N`/`DIHX_SYM` 与 PA11
`k2Case`/`k3Subset`/`rogersInterVLemma` 已从清单消失；
`#print axioms Kepler.Text.AJRIPQN` = `[propext, Classical.choice, Quot.sound]`。

> **PA25 口径注**：`cc_bool_model_data` 的证明体已无 `sorryAx`（`#valax3`
> 证明调用图 19,858 节点，仅标准三），故地图按其值把它移出 source。但它的
> 冻结陈述类型经 `cc_data_v8 → ccCell → ccUh → cc_uh_exists → cc_pe_exists`
> 仍触达 PA18 既存 sorry，因此字面 `#print axioms cc_bool_model_data` 仍会
> 打印 `sorryAx`；该类型债由 **`cc_pe_exists` 自身**作为独立 source 记账，
> 未被掩盖。（**2026-10-23 晚更新：`cc_pe_exists` 已真证并入仓，此类型债
> 随之清除；2026-10-24 SF-50 又删去 PA18 唯一残余 private 假陈述
> `pa18_ccCell_swap`（机检 4 片反例为假；根因 CFFONNL 前提误植，复 HOL 原序
> 后 `absurd` 直闭），PA18 全模块 direct 源归零。`cc_bool_model_data` 的
> axiom 面是否已转净以 `#print axioms` 实测为准。**）闸的 rule 5 自
> 2026-09-28 起本就允许 `sorryAx`。

## 1. 债务源按模块

| 模块 | direct sorry 源 | 代表声明 |
|---|---:|---|
| `Kepler.Assembly` | 81 | 77 个 `nli*`（57 个父为 `nliPackNonlinearRest`、8 个 `nliTskBank`、7 个 `nliCell3Bank`、5 个直挂 `nonlinearInequalities`）+ `fcdjdot` / `jcajydu` / `tameCorrespondenceIso`（父 `textCapstone`）+ `lpArchiveCertificatesDebt`（父 `lpArchiveCertificates`） |
| `Kepler.Text.PackingAuto25` | 35 | 28 个 `real_model_*`（父 `pkrmQu/Qx/Qy` 等）+ `LEAF_RANK_PROPS` 3（`cc_prep_model_data`/`pkLeafRankAzimPointwise`/`pkLeafRankCriticalEdge`）+ `K3_CC_WI_ALT`（残 `WEDGE_UNIQUE_CC_CELL` 一债）+ `MCELL4_FULL_WEDGE` + `LEAF_RANK_REUHADY` + `ox3q1hP25`（10-25 出列：`K4_CC_WI_ALT` / `MCELL4_AZIM_LT_PI` / `CC_CELL_WEDGE_MATCH_UH`） |
| `Kepler.Text.LocalAuto1` | 23 | `main_nonlinear_terminal_v11`（109 条 Main_estimate 合取的 deliberate 外部锚）+ **22 条注册表条件箭头 `*_concl`**（`ARDBZYE`/`AUEAHEH`/`BNAWVNH`/`CNICGSF1-5`/`FYSSVEV`/`HIJQAHA`/`MFKLVDK`/`MIQMCSN`/`NWDGKXH`/`OTMTOTJ1-4`/`RAWZDIB`/`RYPDIXT`/`VQFYMZY`/`YOBIMPP`，父 `JEJTVGB_p16`；`WKEIDFT_concl` 父 `EQ_DIAG_STAB_6I1_03`）——10-25 随 `JEJTVGB_p16` 翻除暴露，均为 `(h : main_nonlinear_terminal_v11) → scsArrow …` 的 `:= sorry` shim，HOL 证体在 appendix.hl/hexagons.hl 等 |
| `Kepler.Text.LocalAuto24` | 4 | `XWITCCN_CASE_{3,4,5,6}_IS_SCS_p24`（父 `UXCKFPE_p24`，10-25 暴露） |
| `Kepler.Text.LocalAuto22` | 4 | `OCBICBY_p22`（父 `JEJTVGB_case_breakdown_p16`）+ `is_scs_3{M1,T1,T5}_p22`（父 `BKOSSGE_p16`，10-25 暴露） |
| `Kepler.Text.LocalAuto20` | 3 | `AQICLXA`/`FZIOTEF`（父 `OEHDBEN`）+ `SCS_6I1_BERAK_BY_CSTAB`（父 `OEHDBEN_PRIME`，10-25 暴露） |
| `Kepler.Text.LocalAuto23` | 2 | `LFLACKU_p23`/`s_init_list_alt_p23`（父 `JEJTVGB_case_breakdown_p16`，10-25 暴露） |
| `Kepler.Text.TameLp` | 1 | `fully_surrounded_perimeter_bound`（唯一残源，单锚 WSEWPCH 核；`ineq_tau{3,4,5,6}` / `sum_tauVEF_upper_bound` 10-23～25 全部真证出列） |
| `Kepler.Text.PackingAuto3` | 1 | `GRHIDFA_concl`（六波计划 W1 kit 28 件已入仓 18e274ee） |
| `Kepler.Text.PackingAuto2` | 1 | `UPFZBZM_concl`（架构性：PA2 被反向 import，F1 重接线已批） |
| `Kepler.Text.LocalAuto27` | 1 | `EAPGLE_p27`（父 `JEJTVGB_case_breakdown_p16`，10-25 暴露） |

**零 direct 源的关键模块**：`PackingAuto21`（2026-10-25 TSKAJXY W1-W5 五波 + Euler W1-W5 五波 + SF-51 全链闭合后归零；`TSKAJXY_034` axiom 面全净标准三）、
`LocalAuto16`（2026-10-25 `JEJTVGB_p16` 三件套 HOL 忠实装配后归零，债务下沉到 LA1 注册表与 LA20-27 scs 机器）、
`PackingAuto18`（2026-10-23 `cc_pe_exists` 真证 + 2026-10-24 SF-50 删假陈述 `pa18_ccCell_swap` 后全模块归零；10-25 `BDXKHTW`/`EWYBJUA` 双闭）、
`ContraFan`（2026-10-24 `LEMMA_4_POINTS_FINAL` 四波真证 + W4 原子接线后全模块归零；`ContraFanDeep` 全程零 sorry）、
`PackingAuto11`（LEPJBDJ 三私件后）、
`PackingAuto15`（DIHX_SYM 后）、
`PackingAuto17`（AJRIPQN 本体真装配）、
`PackingAuto13`（B8f 后）、`PackingAuto14`（B4 后）、`PackingAuto7`（B3 后）、
`PackingAuto12`、`PackingAuto9`、`PackingAuto10`（P0 后）、`PackingAuto24`、
`PackingConcl`（不在锥内）。

## 2. 最大消费簇（父边）

| 父声明 | 直接子债务源数 | 说明 |
|---|---:|---|
| `Assembly.nliPackNonlinearRest` | **58** | 非线性不等式 rest bank；A1 后 59→58，仍是最大单簇 |
| `Text.pkrmQu` | 9 | PA25 packing chapter 的 `real_model_*` 数据 |
| `Text.pkrmQy` | 8 | 同上 |
| `Text.pkrmQx` | 8 | 同上 |
| `Assembly.nliTskBank` | 8 | TSKAJXY 银行 |
| `Assembly.nliCell3Bank` | 7 | cell3 银行 |
| `Assembly.textCapstone` | 5 | `fcdjdot` / `jcajydu` / `tameCorrespondenceIso` 等 |
| `Assembly.nonlinearInequalities` | 5 | 六分量接口直挂节点 |
| `TameLp.MQMSMAB_adm1` | 4 | TameLp 不等式 |
| `Text.LEAF_RANK_PROPS` | 4 | PA25 leaf rank 数据 |
| `Text.pkrmAzim` | 2 | PA25 real_model 切片 |
| `Text.cc_4_cc_ke4` | 2 | PA25 cc 链 |
| 其余（MCELL2_DIHX / MCELL4_BARV_FI 等） | 各 1 | 见 TSV |

## 3. 关键结论与纠错

1. **AJRIPQN 已归零（2026-10-23）**：四个承重根
   `QZKSYKG1`（B3 `ce71abd3`）、`QZKSYKG2`（B4 `c7b67c9b`）、
   `DDZUPHJ`（B7 `c8b43895`）、`SLTSTLO2`（B8f `cb268b64`）全部真证；
   `#print axioms Kepler.Text.AJRIPQN` = `[propext, Classical.choice, Quot.sound]`。
   `WQPRRDY`（PA7:3976）仍是 sorry，但 B4 证明 QZKSYKG2 时不消费它，
   已退出 e2e 锥。
2. **首个 nli rest 源接线（nli A1 `286d11b8`）**：`nliRestFWGKMBZ` 由
   `Kepler.Interval.Cases.CFWGKMBZ`（605 分片 + Base，205,418 叶，探针标准三）
   直接导出；证书闭包 ~206k 声明进入锥，但**零新公理**。这是 57 个
   `nliPackNonlinearRest` 源的可复制样板（A2 rest 9 含 sqrt/atan/ite，
   不能照搬 glue，且冷构建外推 40–45h）。N2 rest 1 先用 hybrid sin 编码 +
   CertGD/BBTreeGD 绕开损坏的 CertG，达到 78 叶闭合。
3. **PA10 `RVFXZBU` 已由 P0（`760a192a`）解决**：PA25 `MCELL4_BARV_FI`/
   `MCELL4_LEAF3` 改接 PA14 `RVFXZBU_p14`，PA10 源已离场（PA20 的两处消费
   不在 e2e 锥）。
4. **PA24 / PackingConcl 零可达**：仍是邻近的 pack_concl 合并层，
   不在当前 e2e 锥；REUHADY1(d) 不阻塞当前主定理。
5. **最大的下一块是 Assembly 的 57 个 `nliPackNonlinearRest` 源**；
   其次是 PA25 的 38 个源（28 `real_model_*` + 10 其他）。
6. **624 条公理 = 23 条 `Assembly.GoodListShard*` + 601 条
   `Graphs.CertShards.*`/`CertTri/Quad/Pent/Hex`**，全部 `native_decide`
   生成，模块分布见 §4，与 DEBT 脊柱探针的 624 完全一致。
7. **口径警告**：可达声明数从 8,305 跳到 216,032 不是债务增加，而是
   CFWGKMBZ 证书（内核可检查的 shard 树）进入了证明项闭包；比较债务时
   看 direct sorry 源（130）与公理（624），不要看可达声明总数。

## 4. 624 条可达公理的模块分布

| 模块族 | 公理数 |
|---|---:|
| `Kepler.Graphs.CertShards.HexR*` | 224 |
| `Kepler.Graphs.CertShards.Pent*` | 202 |
| `Kepler.Graphs.CertShards.Quad*` | 95 |
| `Kepler.Graphs.CertShards.Hex*` | 66 |
| `Kepler.Assembly.GoodListShard*` | 23 |
| `Kepler.Graphs.CertTri/Quad/Pent/Hex` | 21 |
| **合计** | **624** |

全部名称含 `_native.native_decide.ax_1_1`，无其它非标准公理。

## 5. 口径与再生成

- 静态 proof-term 遍历；`ConstantInfo.value? true`（theorem/opaque 值都展开，
  与 `#print axioms` 的闭包一致）。
- 只统计**直接**含 `sorryAx` 的声明；间接 taint 通过父边体现。
- 父边是第一个 BFS 父，不是唯一父；一个源可在多条路径上。
- 证明项里的死分支也会被计入（与 `#print axioms` 一致，因为内核仍要检查）。
- 再生成：见顶部 §v2.2/§v2.3（standalone + scratch farm；**不再使用 `lake`**）。
  v1 曾用 `cd lean && lake env lean scripts/e2e_reach_map.lean`，该命令已废弃：
  它依赖 `.lake` 共享状态，会被并行车道污染（2026-11-03 事故，见 §v2.2）。
  每次落库后重跑并 diff SORRIED 清单，就是最直接的 e2e 债务刻度。

## 6. 建议的下一步

1. **P0 — nli 样板复用**：把 A1 的“证书 → `CFWGKMBZ_pos` → Assembly glue”
   固化成模板；A2（rest 9，2,775 分片/96 万叶）先解决预构建 oleans/分机，
   再接线。
2. **P0 — 624 公理 manifest + 抽样 replay**（审计文档 P0 第 2 项）。
3. **按簇派工**：58 `nliPackNonlinearRest` → 39 PA25（28 `real_model_*`）→
   8 `nliTskBank` → 7 `nliCell3Bank`。
4. **LP 端到端审计**：在填 `lpArchiveCertificatesDebt` 之前完成
   （`leanprover/lp-verify` + 原始 `formal_lp` 证书，见
   `docs/archive/scouts/lean4-ecosystem-scout.md`）。
5. **WQPRRDY 记账**：PA7:3976 仍是 sorry 但不在锥；若未来有消费者，
   会被拉回地图，届时按 B4 的 private kit 逐 k 处理。
