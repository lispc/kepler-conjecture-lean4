# DELIVERY — `kc-quickwin-census-w1`（25 条 open Kc 子债快赢普查）

> 车道：`kc-quickwin-census-w1`（**零 Lean / 只读**）。日期：2026-12-02。
> 主仓 HEAD：`88d77cd74`（普查期间 HEAD 从 `035131bef` 前进到 `88d77cd74`；
> `git status --porcelain` 空，本车道零 tracked 改动、零编译、零子 agent）。
> 工具：仅 `~/.kimi-code/bin/rg`、Python 3（`-I`，只读解析）、`shasum`。
> 输入：`docs/priority-queue.md` 文件头、`docs/nli-debt-atlas.tsv`、
> `docs/nli-obligation-nodes.tsv`、`~/c17_backup/lane_snapshots/direct-split-w1/gen/out/split_map.tsv`、
> `lean/Kepler/Nli/Assembly/NliKcblrqcSplit.lean`、`lean/Kepler/Nli/KcblrqcT0/T0Atoms.lean`、
> `lean/Kepler/Nli/KcArithKit.lean`、`lean/Kepler/Nli/Kc/AzimBridge.lean`、
> `lean/Kepler/Text/TameLp/Part01.lean`、`lean/Kepler/Text/TameLpPerimeter.lean`、
> `reference/flyspeck/text_formalization/tame/ssreflect/KCBLRQC.vhl` 与 `azure/results/**/stdout`。
> **判词口径**：所有数字是「当前证据/估计」，不是数学 NO-GO；未跑 Lean、未做 kernel 验证。

## 0. 一句话结论

**25 条 open Kc 子债没有一条能用现有已证资产直接关闭（严格口径 DERIVABLE = 0）；
但其中 9 条离闭合只差一个具名 open LP 原子 + 一条机械桥（一跳跃），
剩下 16 条要等 q3/q4 四元桥（`ineq120_tauVEF`/`ineq119_tauVEF` 尚未移植）。**

分类计数（`census.tsv`，25 行）：

| class | n | 含义 |
|---|---:|---|
| `DERIVABLE` | **0** | 无「现有已证资产 + exact/盒包含/slack 支配/重复」可闭行 |
| `CHAIN` | **9** | 一跳跃：模板/桥已在树，只差 1 个具名 **open** LP 原子（+ 机械均值桥） |
| `ESSENTIAL` | **16** | 缺 q3/q4 四元桥（`ineq120/ineq119_tauVEF` + `quad_4240815464_a`/`quad_3862621143_revised` 未移植） |
| `BLOCKED` | **0** | 无假桩、无 SF/DEF-FIX、当前表示可行 |

**严格口径注**：任务把 CHAIN 定义为「只差一个**已证**中间件」。本报告的 9 条 CHAIN
中间件（LP 原子）**当前全部是 open**，所以按字面严格口径应为 `CHAIN = 0`、
`ESSENTIAL = 25`。本报告保留 `CHAIN` 表示「一跳跃（one-hop）」，并在每行 notes
与 §3 明确「中间件 open（LP-GATED）」；两种口径的差额只是命名，不是证据差异。

**头号结构发现（修正初版方向错误后的正确结论）**：
`T0Atoms.core_le` 给的是 **下界** `0.206·q ≤ Σ face-meeting τ`。要证
`bTame p q ≤ Σ`，需要 `bTame p q ≤ 0.206·q`；`bTame` 表在 `cdTetatPairs`
的 20 行里只有 3 行取等（(0,3)/(1,3)/(2,2)，已被 T0 闭），其余 17 行
`bTame > 0.206·q`（§2 表）。因此 **core_le 不能再闭任何 open 行**；
17 条 r=0 open 行必须回到 `KcArithKit` 的机器原子路线。
这与 `nli-campaign.md` §1.31 的旧估「Kc 30 合计 ≈1,000–1,550 行 [EST]；
主阻塞 = 9–11 条机器不等式证书」一致——Kc 的主成本始终是证书/四元桥，不是接线。

## 1. 枚举与对账

### 1.1 权威数字（`docs/priority-queue.md:36-40`，HEAD `88d77cd74`）

SORRIED **370** = Assembly 370 + Text 0；构成 = 36 `nliRest*` + 4 `nliTsk*` + 4 直挂
+ **325 未闭子债（107 Ox + 117 LP + 76 T11 + 25 Kc）** + 1 hLP；已真证子债 171。
文件桩 **367** = `Nli.lean` 342 + `NliKcblrqcSplit.lean` 25；`367 + 3 = 370`。

### 1.2 三方对账（命令与输出见 `Evidence.md` §1，日志 `logs/parse_kc_report.txt`）

| 源 | Kc 行数 | 与 25 的关系 |
|---|---:|---|
| `NliKcblrqcSplit.lean` 声明 | **30** | 30 = 25 `:= sorry` + 5 已闭（3 T0 + 2 azim） |
| `split_map.tsv` Kc 行 | **30** | 与 KcSplit 30 个声明名**逐个相等**（0 失配） |
| `nli-debt-atlas.tsv` Kc 行 | **26** | 26 = 25 子债 + **1 条顶层 `*Ids` 桩** `nliKcblrqcIneqDefIds`（`Nli.lean:5934`） |
| `nli-obligation-nodes.tsv` Kc 行 | **26** | 与 atlas Kc 键集合完全相等 |

**结论**：任务口径的「25 条 open Kc 子债」= KcSplit 的 25 条 `:= sorry` = atlas Kc
26 行减去 `nliKcblrqcIneqDefIds`。后者是 §1.1 的「2 条真实 `*Ids` 桩」之一
（脚本 `scripts/nli_debt_atlas.py` 自检输出 `top-level stubs: 42 {'Kc': 1, ...}`），
计入 **367 文件桩 / 370 验收锥**，但**不计入 325 子债桶**。因此没有未解释的失配，
不触发止损；但账本更新时不能把这条混进 25 的批次。

`python3 scripts/nli_debt_atlas.py --check` 在 HEAD `88d77cd74` 上 **PASS**
（`367 + 3 == 370`、`496 = 325 + 171`；`logs/atlas_check.txt`）。

### 1.3 25 条清单

逐条 `file:line` / 陈述原文 / 分类 / 估行 / 估 CPU·h / 资产匹配 / 优先级见
`census.tsv`（25 行）；陈述原文逐条列在 `Evidence.md` §4。文件行号（HEAD `88d77cd74`）：

- AzimTriLo `NliKcblrqcSplit.lean:44`；
- r=0 17 行：`:73, :81, :89, :105, :113, :129, :137, :145, :153, :161, :169, :177, :185, :193, :201, :209, :217`；
- False 6 行：`:225, :231, :237, :243, :249, :255`；
- Tausum501 `:261`。

已闭 5 条（不在 25 内）：`AzimTriHi :51`、`AzimNontri :58`（`4e77a269d`）、
`R0_0_3 :65`、`R0_1_3 :97`、`R0_2_2 :121`（`f14347b5`）。

## 2. `core_le` 的正确边界（为什么 17 条 r=0 open 行不能靠它）

### 2.1 `core_le` 给的是下界

`Kepler/Nli/KcblrqcT0/T0Atoms.lean:76`（private）：

```lean
private theorem core_le (V) (hfan) (hc) (hmain) (d) (q : ℕ)
    (hq : (setOfQuadrilateralsMeetingNode H d).ncard = q)
    (hr : (setOfExceptionalMeetingNode H d).ncard = 0) :
    (0.206:ℝ) * q ≤ setSum (setOfFaceMeetingNode H d)
      (fun f => tauVEF_p2 V (ESTD V) f)
```

它对任意 `(p,q,0)` 成立（不依赖 p），但结论是 `0.206·q ≤ Σ`。
行目标 `bTame p q ≤ Σ` 要由它推出，必须 `bTame p q ≤ 0.206·q`。
`bTame` 表（`TameLp/Part01.lean:385`；显式值 `TameCorrFloor.lean:520`
`bTameExplicit`）在 `cdTetatPairs` 的 20 行上**全部 ≥ 0.206·q**（`logs/domination_check.txt`），
其中只有 3 行取等：

| (p,q) | bTame | 0.206q | bTame ≤ 0.206q? | 状态 |
|---|---:|---:|---|---|
| (0,3) | 0.6180 | 0.6180 | 是（等号） | 已闭（T0） |
| (1,3) | 0.6180 | 0.6180 | 是（等号） | 已闭（T0） |
| (2,2) | 0.4120 | 0.4120 | 是（等号） | 已闭（T0） |
| (3,1) | 0.3110 | 0.2060 | **否**（+0.105） | open，需 p2+q4 |
| (0,4) | 0.9700 | 0.8240 | **否**（+0.146） | open，需 q3 |
| (7,0) | 1.4500 | 0 | **否**（+1.450） | open，需 p1 |
| … | … | … | 其余 14 行均否 | open |

**判读**：T0 三行不是「20 行的样本」，而是**等号边界的三行**；其余 17 行
`bTame` 严格更大，`core_le` 不给所需下界，必须用 `KcArithKit` 的机器原子链
（HOL `get_b_tame_ineq` 的精确线性组合）。

### 2.2 修正记录（本车道初版方向错误）

初版曾把 `bTame ≥ 0.206q` 误读成「slack 支配 ⇒ 17 行可闭」；正确方向是
`bTame ≤ 0.206q` 才可由 `core_le` 推出。该错误已在本 DELIVERY/`census.tsv`/
`Evidence.md` 全部修正；`logs/domination_check.txt` 仍保留为**反向证据**
（它证明 17 行严格大于 0.206q，故 core_le 不够）。这类方向错误在 OX 普查的
「系数支配」里也出现过——本车道把它记为 §7 的 UNRESOLVED/教训。

## 3. 25 条分类（operational 口径）

### 3.1 分组表

| 组 | n | 行 | class | 缺口 | 现在可闭？ |
|---|---:|---|---|---|---|
| 一跳跃 p-族 | 4 | `R0_4_0`(p2)、`R0_5_0`(case50)、`R0_6_0`(p1)、`R0_7_0`(p1) | `CHAIN` | 1 个 open LP 原子 + p1/p2/case50 均值桥 | 否（等 LP） |
| 一跳跃 azim | 1 | `AzimTriLo` | `CHAIN` | `nliLp_5735387903`（open）；桥已在 `AzimBridge.lean:245` | 否（等 LP） |
| 一跳跃 tausum/False | 4 | `Tausum501`；`False_3_0_3/4_0_2/6_0_1` | `CHAIN` | p1（open）+ p1 桥 + Tame9a（已有零槽供给） | 否（等 LP） |
| q3 四元 | 13 | `R0_0_4/0_5/1_4/2_3/3_2/3_3/4_1/4_2/5_1/6_1`；`False_4_1_1/3_1_2/3_2_1` | `ESSENTIAL` | `ineq120_tauVEF` 四元桥 + q3 五原子（open） | 否（等四元桥） |
| q4 四元 | 3 | `R0_1_2/2_1/3_1` | `ESSENTIAL` | `ineq119_tauVEF` 四元桥 + `3862621143 side` + p2/p3 | 否（等四元桥） |

### 3.2 原子 → 行 解锁图（`logs/atom_unlock_map.txt`；按原子计的行数，一跳跃唯一行 = 9，见 §3.1）

| 原子 | 依赖行数 | 其中一跳跃（CHAIN） | 原版 HOL 成本锚 |
|---|---:|---:|---|
| `p1` (`3296257235`) | **17** | 6（R0_6_0/7_0、Tausum、3 条 False） | **12.50 h**（21 cases） |
| `q3` (`3287695934` + 4 aux) | **13** | 0（全要四元桥） | 0.003 h + aux 37.06 h |
| `azp` (`5735`) | **9** | 1（AzimTriLo） | **0.514 h**（1 case） |
| `taur` (Tame9a) | **6** | 6（全部 False 的 hTauR/hTauHi） | ~0（零槽 copy 已落库） |
| `p2` (`8519146937`) | **4** | 1（R0_4_0） | 8.30 h（15 cases） |
| `q4` (`3862621143 side`) | **3** | 0（全要四元桥） | 19.08 h（22 cases） |
| `p3` (`4667071578`) | **2** | 0（全要 q4） | 6.07 h（9 cases） |
| `case50` (`4652969746 1/2`) | **1** | 1（R0_5_0） | 8.28 h（8+6 cases） |

要点：
1. **`p1` 是 Kc 的拱心石**（17/25 行依赖它），但其中 11 行同时要 q3/q4 四元桥；
   一跳跃只有 6 行。`p2`/`p3`/`case50`/`q4` 的唯一行并集只有 5 条（`R0_4_0`/`R0_5_0`/`R0_1_2`/`R0_2_1`/`R0_3_1`），其中一跳跃 2 条（`R0_4_0`/`R0_5_0`）。
2. **`q3` 四元桥是最大单笔投资**（13 行依赖），但四元桥买下后这 13 行还要
   `p1`（11 行）、`azp`（7 行）和 q3 五原子。`q4` 只值 3 行，优先级最低。
3. **`Tame9a` 不是门**：`KcArithKit.lean:41`/`WIRING.md` 的「上游在库 sorry」
   注记已过期；零槽 copy `TameLpPerimeter.fully_surrounded_perimeter_bound'`
   （`TameLpPerimeter.lean:27`）已由 `perimb1-w1` 落库（`dc998142`，标准三），
   4.32 olean 在 `.lake/build/lib/lean/Kepler/Text/TameLpPerimeter.olean`。
4. **KcArithKit 的 7 个机器原子并非全要**：p2/p3/case50/q4 的唯一行并集只 5 条；
   一跳跃 9 行实际只需 `{p1,p2,case50,5735}` 4 个 LP 原子。
5. **`nliKcblrqcIneqDefIds`**（`Nli.lean:5934`）不在 25 内；它等 28 个 LP id。

## 4. Top-10 快赢（9 条一跳跃 + 1 条 q3 pilot）

> **可闭条数严格 = 0**（现有已证资产）；**一跳跃 = 9**（等对应 open LP 原子）。
> 下表 1–9 = 一跳跃全部；第 10 = 最便宜的 ESSENTIAL pilot（q3-only，无 p1/azp）。
> 每条的具体证明计划如下；新增行数不含 LP 证书本身。**边类型**：1–9 全部是
> 「模板实例 + 均值桥 + 1 个 open LP 原子」，不是 exact/盒包含/slack 支配；
> exact 只适用于已闭三原子（`bTame = 0.206q`）。

| # | 行 | 缺口 | 复用定理/桥 | 新增行（Kc 侧） | CPU·h（Kc 侧） | 风险 |
|---:|---|---|---|---:|---:|---|
| 1 | `AzimTriLo` | LP 5735（open） | `kcAzimTriLo_of_lp573`（`AzimBridge:245`，现成） | 10 | 0.05（LP 0.514 HOL h） | 低（桥已验证） |
| 2 | `R0_6_0` | p1（open） | `kcRowR0_6_0`（`KcArithKit:832`）+ p1 均值桥 | 12 + 共享桥 | 0.1（LP 12.5 HOL h） | 中（taum 槽序 2 步对称） |
| 3 | `R0_7_0` | p1 | `kcRowR0_7_0`（`:846`） | 12 + 共享桥 | 0.1 | 同上 |
| 4 | `Tausum501` | p1 | `kcRowTausum501`（`:1193`） | 12 + 共享桥 | 0.1 | 低 |
| 5 | `False_3_0_3` | p1 + Tame9a | `kcRowFalse_3_0_3`（`:1077`）；Tame9a 供给 | 12 + 桥 + 15 | 0.2 | 中（False 组合数值紧） |
| 6 | `False_4_0_2` | p1 + Tame9a | `kcRowFalse_4_0_2`（`:1092`） | 12 + 桥 + 15 | 0.2 | 同上 |
| 7 | `False_6_0_1` | p1 + Tame9a | `kcRowFalse_6_0_1`（`:1107`） | 12 + 桥 + 15 | 0.2 | 同上 |
| 8 | `R0_4_0` | p2（open） | `kcRowR0_4_0`（`:805`）+ p2 桥 | 12 + 共享桥 | 0.1（LP 8.30 HOL h） | 低 |
| 9 | `R0_5_0` | case50（open） | `kcRowR0_5_0`（`:819`）+ case50 桥 | 12 + 桥 | 0.2（LP 8.28 HOL h） | 中（y4 split + anglesum） |
| 10 | `R0_0_4` | q3（open）+ 四元桥 | `kcRowR0_0_4`（`:860`）pilot | 12 + 共享四元桥 | 1 + 共享四元桥 [EST] | 高（四元桥未移植） |

**共享桥的规模**（Batch A/B/C 共用）：
- p1/p2/p3 三原子同形（`taum ± c·dihY + b > 0`），一个参数化均值桥 ≈150–200 行；
  逐 dart 件：`wk_f_surr_tau3_eq_tauVEF`（`Part01:2044`）、`tau3_taum`
  （`LocalAuto38:1279`）、`taum_sym_cases2_p19`（`LocalAuto19:2009`，2 步得所需槽序）、
  `contravening_azimDart_eq_dihY`（`AzimBridge:89`）、`contravening_tri_box6`
  （`AzimBridge:199`）、`mean_combo_of_forall`（`KcArithKit:765`）。
- case50 桥 ≈80–120 行（LP 124/125 的 y4 split + `anglesum` 恒等）。
- q3/q4 四元桥 ≈250–500 / 150–300 行（`ineq120_tauVEF` / `ineq119_tauVEF` +
  `quad_4240815464_a` / `quad_3862621143_revised`；Lean 树零命中）。

## 5. 批次工单（Batch A/B/C）

### Batch A — 一跳跃 9 条（4 个 LP 原子 + 桥）【P1】

- **规模**：9 条接线（AzimTriLo + 4 条 p-族 + Tausum + 3 条 False）；
  共享 p1/p2/case50 均值桥 + Tame9a 供给。Kc 侧 ≈300–450 行。
- **门**：`nliLp_5735387903`、`nliLp_3296257235`、`nliLp_8519146937`、
  `nliLp_4652969746 1/2`（4 个 open LP 原子，HOL 合计 ≈29.6 h）；
  `Tame9a` 走零槽 copy（已落库）。
- **总 CPU·h**：Kc 侧 3–8（含 3 个桥编译）；LP 证书成本按 LP 战役口径另计。
- **墙钟**：2–3 周（主要等 LP）。
- **kill 线**：2 周 / 450 行 / 3 轮；p1 桥若卡 `taum` 槽序，拆 `kc-pbridge-w1` 单车道。
- **验收**：9 条 `#print axioms` 标准三、零 `sorryAx`；SORRIED 370→361、
  Kc 25→16、文件桩 367→358；根面 `#print axioms Kepler.the_kepler_conjecture_e2e`
  **sha 不变**（仍含 `sorryAx`）；陈述零改动；同批更新 atlas `CLOSED_KC_*` 与 pq 文件头。
- **预期**：Kc 的 9 条一跳跃一次收线；同时把 p1/p2/case50 桥与 Tame9a 供给
  变成 Batch B/C 的共享资产。

### Batch B — q3 四元 13 条【P2】

- **规模**：`ineq120_tauVEF` 四元桥移植（250–500 行）+ 13 条接线（≈150 行，
  其中 11 条复用 Batch A 的 p1 桥、7 条复用 AzimTriLo 的 hAzPlo）。
- **门**：`3287695934` + `4240815464 a reduced` + `6078657299` + `1611600345x` +
  `2608321088x`（5 个 open LP/registry 原子；HOL 合计 ≈37.1 h）+
  `quad_4240815464_a` 的 registry 链（`6184614449` 已闭，其余 open）。
- **总 CPU·h**：Kc 侧 15–35 [EST]；LP 证书成本另计。
- **墙钟**：3–4 周。
- **kill 线**：2 周 / 450 行 / 3 轮；四元桥超 450 行拆 `kc-q3-quad-bridge-w1`。
- **验收**：13 条标准三；SORRIED 361→348、Kc 16→3（q4 的 3 条仍 open）；
  根面 sha 不变。

### Batch C — q4 四元 3 条【P3】

- **规模**：`ineq119_tauVEF` 四元桥（150–300 行）+ 3 条接线（≈40 行）。
- **门**：`3862621143 side`（open，19.08 HOL h）+ p2/p3（open，Batch A 已给 p2 桥）。
- **总 CPU·h**：Kc 侧 5–20 [EST]；LP 证书成本另计。
- **墙钟**：2–3 周。
- **kill 线**：2 周 / 450 行 / 3 轮。
- **验收**：3 条标准三；SORRIED 348→345、Kc 3→0（Kc 子债桶归零；
  `nliKcblrqcIneqDefIds` 仍 open，不计入 25）；根面 sha 不变。

### 批次总成本（Kc 侧，不含 LP 证书）

| 批次 | 条数 | 估行 | Kc 侧 CPU·h | 墙钟 | 主要门 |
|---|---:|---:|---:|---|---|
| A | 9 | 300–450 | 3–8 | 2–3 周 | 5735/p1/p2/case50 |
| B | 13 | 400–650 | 15–35 [EST] | 3–4 周 | q3 五原子 + 四元桥 |
| C | 3 | 190–340 | 5–20 [EST] | 2–3 周 | q4 + 3862621143 side |
| 合计 | 25 | 890–1440 | 23–63 [EST] | 5–10 周（串行；B/C 可并行于 LP 门则 4–7 周） | 约 50 HOL h 的 LP 门 |

对照：`nli-campaign.md` §1.31 旧估「Kc 30 合计 ≈1,000–1,550 行 [EST]」——
本普查 25 条 890–1,440 行，**落在同一量级**，互证。

## 6. 第一波建议（先发哪 1–3 条 Lean）

**先说明：现在没有一条能零门收线**；第一波必须与 LP 原子绑定。按「解锁行数/成本」
排序：

1. **`nliKcblrqcAzimTriLo` + `nliLp_5735387903`（最优先）**：LP 原子原版仅 0.514 HOL h
   （残差最便宜），桥已在树，10 行接线；且 `5735` 是 9 行的 hAzPlo 门
   （虽然其中 8 行还要 q3/q4）。若 LP 车道排产，先排这一条。
2. **p1 均值桥 + `R0_6_0`/`R0_7_0`/`Tausum501`/3 条 False（第二优先）**：
   p1 解锁 17 行（6 条一跳跃），是整个 Kc 的拱心石；桥一次性投入 ≈150–200 行，
   Batch B/C 也复用。LP p1 原版 12.5 HOL h。
3. **`R0_4_0`（p2）+ `R0_5_0`（case50）（第三优先）**：p2/case50 各只值 1 条一跳跃，
   成本 8.3 HOL h/条；若 LP 车道按成本排序，它们应排在 p1 之后。

**闸的类型**：Kc 不直接吃 S2a（OX 角表引擎）；Kc 的闸只有两类——
LP 证书原子（5735/p1/p2/p3/case50/q3/q4）与 q3/q4 四元桥。S2a 若要介入，
只能作为 LP 原子的证书后端，不改变本普查的分类。

**只能等闸的**：
- **q3 13 条**（`0_4/0_5/1_4/2_3/3_2/3_3/4_1/4_2/5_1/6_1` + 3 条 False）等
  `ineq120_tauVEF` 四元桥 + 5 个 LP/registry 原子；这是 Kc 最大的单笔投资，
  但也是最大解锁面（13 行）。在四元桥落地前不要发 Lean。
- **q4 3 条**（`1_2/2_1/3_1`）等 `ineq119_tauVEF` 四元桥 + `3862621143 side`；
  只值 3 行，排最后。
- **`nliKcblrqcIneqDefIds`**（`Nli.lean:5934`，**不在 25 内**）等 28 个 LP id 全闭；
  不要混进 Batch A/B/C。

## 7. UNRESOLVED / 风险与口径

1. **未跑 Lean**：所有「一跳跃」是证据条件下的判断（模板已在树、桥件已在树、
   LP 原子 open），不是本车道的编译结论；最终以各批 `#print axioms` 为准。
2. **严格 CHAIN 口径**：9 条 CHAIN 的中间件全部 open；按任务字面「已证中间件」
   应为 CHAIN=0 / ESSENTIAL=25。本报告用 CHAIN 表示 one-hop，二者差额只是命名。
3. **CPU·h 是估计**：Batch B 的 15–35、Batch C 的 5–20 是 [EST]；依据是 HOL
   `ineq120/ineq119`/`quad_*` 行数与 LP 原子的 37.1/19.1 HOL h，不是 Lean 实测。
   LP 原子的 Lean 证书成本按 LP 战役口径（`nli-campaign.md` §6）另计。
4. **HOL `Time` 锚的口径**：`logs/atom_times_summary.txt` 是 azure `stdout` 中
   `Time …(prep-<id>,<k>)` 按 `(id,k)` 取 max 后求和；它是**原版难度代理**，不是
   Lean 时间。`5735387903`（0.514 h）与 `3287695934`（0.003 h）已单 case 核对。
5. **`Tame9a` 供给**：`perimb1-w1` 的零槽 copy 已落库且标准三；本普查据此把
   hTauR/hTauHi 判为「可用」。若 Batch A 选择不 import `TameLpPerimeter`，
   则 6 条 False 的 hTauR/hTauHi 变成 BLOCKED（原父件 sorry）——**不要用 sorry 父件**。
6. **q3 四元桥的精确范围**：`quad_4240815464_a` 用
   `6184614449`（已闭）+ `6078657299` + `1611600345x` + `2608321088x`（open）
   四个 registry 合取，不是全部 17 个；但 Lean 树连 `quad_4240815464_a` 本体都没有，
   所以仍是 ESSENTIAL。
7. **`nliKcblrqcIneqDefIds` 不计入 25**：atlas Kc 26 − 1 = 25；它是 367 文件桩里的
   顶层 `*Ids`，更新账本时不要把它当第 26 条 Kc 子债。
8. **账本更新**：任何批次落库必须同批更新 `scripts/nli_debt_atlas.py` 的
   `CLOSED_KC_*` 与 `docs/priority-queue.md` 文件头，否则 `--check` 的
   `open 行数 == := sorry 桩数` 与 `367+3==370` 会刹车。
9. **教训（方向错误）**：本车道初版把 `bTame ≥ 0.206q` 误当「slack 支配可闭」，
   正确方向相反。已在 §2.2 记录；后续车道判「系数支配」时必须先固定
   「谁推出谁」的方向（A: c_A ≤ S；B: c_B ≤ S；A⇒B 当且仅当 c_B ≤ c_A）。

## 8. 交付清单

| 文件 | 内容 |
|---|---|
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 对账命令/输出、资产匹配、逐条 file:line/陈述原文、HOL 时间锚、axiom 证据 |
| `census.tsv` | 25 行全量（name / file_line / statement_shape / box_dims / deps / class / est_loc / est_cpu_h / asset_match / priority / notes） |
| `logs/` | `atlas_check.txt`、`parse_kc_report.txt`、`domination_check.txt`、`atom_unlock_map.txt`、`atom_times_raw.txt`、`atom_times_summary.txt`、`q3_aux_times_*`、`build_census_report.txt`、`git_state.txt`、`input_sha256.txt`、`asset_locations.txt` |
| `scripts/` | `parse_kc.py`、`build_census2.py`、`sum_atom_times.py`（只读、可复跑） |
| `SHA256SUMS` | 快照清单（0 symlink；清单自身条目按惯例失效） |
