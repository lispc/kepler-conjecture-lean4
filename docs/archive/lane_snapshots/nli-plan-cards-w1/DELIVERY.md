# DELIVERY — nli-plan-cards-w1（2026-11-19）

任务：把 `docs/nli-campaign.md` §9（逐债执行计划登记）从 ~15 张示范卡
补全到 **50 条 `nli*` + 1 条 hLP** 的逐债执行卡。零 Lean、零编译、纯文档；
主仓 tracked 零改动（产物 = 本快照内的 `patch.diff`，由编排者应用）。

## 0. 交付物

| 文件 | 内容 |
|---|---|
| `patch.diff` | 对 `docs/nli-campaign.md` 的 §9 增改（单 hunk：原 884–973 行 → 新 884–1467 行；§1–8 前缀逐字节不动）。双侧头 `a/docs/nli-campaign.md` / `b/docs/nli-campaign.md`，`git apply --check` PASS（编排者侧复核为准） |
| `DELIVERY.md` | 本文（覆盖对账 / 出处清单 / 状态一致性核对 / 矛盾清单） |
| `Evidence.md` | 检索与验证记录（每债判词指针 + 机器自检命令与结果） |

## 1. 覆盖对账（51 = 50 `nli*` + hLP）

- **族分解（与 pq 文件头、DEBTS.tsv、地图 SORRIED 段三方一致）**：
  `nliRest*` **38** + `nliTsk*` **4** + `nliCell3*` **4** + 直挂 **4**
  （`nliKcblrqcIneqDef` / `nliLpIneqs` / `nliMainNonlinearTerminalV11` /
  `nliOx3q1h`）+ hLP `lpArchiveCertificatesDebt` **1** = **51**。
- **逐名清单**：新增 §9.5 覆盖对账表 51 行逐名列出（新 §9 内每名均可
  `rg` 检索；机器自检 = DEBTS 52 行减 1 条 CLOSED（`wt0corner`）后 51 名
  **全部命中**、零缺失）。
- **地图交叉对账**：`docs/e2e-reachability-map.tsv` SORRIED 段 51 名 ⇄
  本卡 51 名，双向差集为空。
- **陈述锚**：每张卡给 `Assembly.lean` 行号（与 DEBTS.tsv `asm_line` 列
  逐行核对一致；ZTG 两卡用斜杠压缩形式 `:1738/1777/1783/1795`、
  `:1813/1807/1801/1789/1764/1758`）+ HOL `ineq.hl` 锚（取自
  `Assembly.lean` 各债 docstring）。
- **§1–8 未动**：编辑后文件对原文件做前缀逐字节比对，`## 9.` 之前
  42,753 字符完全一致；diff 单 hunk 且起于 §9。
- **普通话要求**：新设 §9.0 名词速查（6 维盒/γ4/dihY/lmfun/2hminus·2hplus/
  析取支·合取债/角点表/Bernstein 叶·peel 表示/叶·覆盖树·装配·胶水/bb_arb/
  Rule P/certtm/农场），每张卡五要素（是什么 / 最优路线与已落库积木+commit
  锚 / 还缺什么 / 预算与是否需农场·解冻 / 翻车点与止损）；lane 代号一律
  转写为指针（N1–N5 / F1–F5 / ①–⑤ 均显式标注「含义见 FARM_PLAN」）。

## 2. 引用出处清单（判词与数字只引用不重抄）

- `docs/nli-campaign.md` §1.1–§1.26 判词 + §2–§8（逐债指针见 §9.5 表与各卡
  「判词指针」行）；
- `~/c17_backup/lane_snapshots/farm-ops-w1/DEBTS.tsv`（52 行 × 21 列：盒宽 /
  余量 / 核时 / 状态 / 优先级 / 批次 / asm_line）；
- `~/c17_backup/lane_snapshots/farm-ops-w1/FARM_PLAN.md`（§2 逐债路线、§4
  N1–N5、§5 F1–F5 批预算与止损、§6 解冻项①–⑤）；
- `docs/priority-queue.md` 文件头 + §1 在飞表 + §8 续1280/1281（今日变化：
  `ebd11b13` / `9a4a9dc6` 落库、三车道发车）；
- `docs/e2e-reachability-map.tsv` SORRIED 段（债名单对账）；
- `docs/handoff-2026-11-18.md` §3（ox3q1h S 栈 commit 清单）；
- `lean/Kepler/Assembly.lean`（各债 docstring 的 ineq.hl 锚与盒形）、
  `lean/Kepler/Text/TameLp.lean:516`（Kcblrqc 四合取原文）。
- 卡中引用的全部 commit 锚（`ebd11b13` `9a4a9dc6` `431fb92a` `f47d472f`
  `decbc61c` `1b401275` `058b2c12` `229f731f` `b11c1627` `58ade83a`
  `c940aae7` `e4c384e6` `83144d4d` `8326ca5e` `248fde92` `8848b526`
  `032857d0` `b9134d34` `20ee1cd5` `12c81dee` `c05928f5c` `930d0dd1`
  `6fc8db4b` `bc6265b4` `ce9174b4` `062c1799` `df42274f` `e18cd427`
  `6730ea89` `2779a9da` `8d6b04a8` `cec2264f` `b3df5dc8`）均在主仓
  `git log` 逐一核实存在（Evidence.md 有命令）。

## 3. 与 DEBTS.tsv 的状态一致性核对

DEBTS 状态列 → 卡片状态映射（全部 51 行核对，无一失配未注）：

| DEBTS 状态 | 条数 | 卡片状态 | 备注 |
|---|---|---|---|
| TODO | 12 | 可启动/待侦察/在飞/等批 | wt2A=等批（依赖齐）、wt1=待侦察、IYOUOBFsharpv2=在飞、ZTG 解耦 4=有界试点在飞、ZTG joint 6=待侦察 N5 |
| READY | 3 | 等解冻①②（F1） | PEMKWU / TEWNSCJ / QITNPEAv2：便宜档已测，仍需农场批 ①② |
| FROZEN | 30 | 等解冻①②（F2a/F2b/F2c） | FHBVYXZa/v2a 两行**有意偏离** DEBTS（见 §4-1） |
| BLOCKED | 4 | BLOCKED 等裁决 / 等解冻③ | IXPOTPA（三选项）、wt0（EMIT-EXT）、sqrt8（③或新数学）、WKGUESBsym（待侦察） |
| HOLD / LP | 3 | 等解冻④⑤ | hLP / nliLpIneqs / Kcblrqc（④；其中无 LP 合取项可先收） |
| IN-FLIGHT | 1 | 在飞（S2a/S2b 等批） | ox3q1h |

**今日变化已同步**（工单要求）：① cell3 wt2A 机器层 + 代表 cell00 落库
（`ebd11b13`）——9.1 卡依赖行补 commit 锚，状态=等批；② ZTG Bernstein
试点在飞（`ztg-bernstein-pilot-w1`：胶水两条 + 首张 1,215 系数根叶定标）
——9.1 ZTG 卡状态改「有界试点在飞，量产等批」；③ peel 表示 GO 的重估注
保留并扩充在 9.4 批头（多项式义务优先试 Bernstein 叶，heavy-√/atan 维持
农场口径）；④ iyou-sharpv2 发车在飞（`iyou-sharpv2-slots-w1`）同步进 9.1。

## 4. 数据源矛盾清单（如实呈报，未编造路线）

1. **FHBa / FHBv2a 路线口径漂移**：DEBTS 行 41/42 记「FARM-BB / no
   MATH/corner route / FROZEN」（§1.6 audit 时点），而更晚的 §1.11–§1.14
   + 原 §9.2 示范卡已给出 η 曲线 + 地板凹性路线且资产全部落库（`8848b526`
   /`032857d0`/`b9134d34`/`20ee1cd5`）。**处置**：9.2 两卡按新口径；
   9.4 audit 卡保留农场口径为兜底并显式写「DEBTS 该两行待 farm-ops 复核时
   刷新」。DEBTS 的 minimax 旧值 +7.677e-3/+2.124e-3 已被 §1.11 ERRATA 为
   +4.813e-3/+1.104e-3，卡内一律用勘误后值。
2. **RIBCYXUsym 析取支数**：Assembly docstring 记「八排序支」，DEBTS 行 40
   记「7 disjunct branches」。**处置**：卡内并记两口径、注明以 Lean 陈述
   为准；属小口径差，不影响路线。
3. **Kcblrqc 无 LP 合取项编号**：DEBTS 行 47 记「#2 num-contradiction
   (no LP)」，但 Lean 陈述（TameLp.lean:516）四合取中唯一不带
   `lp_main_estimate` 前提的是**第一个**（azimDart 上下界）。**处置**：卡内
   按 Lean 陈述描述并标注「DEBTS 编号口径待核」；「有一件无 LP 依赖、可先
   收」的结论两源一致。
4. **ZTG 解耦 4 余量口径**：§5 正文「四债角点余量 +2.52e-2~+3.43e-2」，
   DEBTS 行 5–8 逐债记 +2.52e-2（三条）与 +1.60e-2（`0_0_1_1`，G=0.0703 档）。
   **处置**：卡不重抄单值，只给双指针（§5 + DEBTS 行 5–8）。
5. **fat1（QITNPEA1_1_2）余量两个估计值**：DEBTS 记网格主支 +3.585e-2
   （§1.16 已暂停引用），§1.18 重算 m≈0.03497。**处置**：卡内并记
   「+3.585e-2（旧网格值；重算 m≈0.03497，§1.18）」，均标 EST。

另：TerminalV11 的旧「104 NO-CASE / 108 分支」等口径差已在 §1.7/§1.9 由
原 ERRATA 处理，卡内直接按 census 口径（83/109、85/21/3），不算新矛盾。

## 5. 只能给「待侦察」卡的债（无启动级路线，如实标注）

- **ZTG joint 6**（`_0_0_0_0`/`_0_0_0_1`/`_0_0_1_0`/`_0_1_0_0`/`_1_0_0_0`/
  `_1_0_0_1`）：解耦已死、联合 trade-off 未测——先 N5 零 Lean 侦察
  （`G4CORNER_PLAN.md` §6）。
- **`nliCell3QZECFICwt1`**：核未显式化 + 旧单调结论不可信——先重测。
- **`nliTskWKGUESBsym`**：发射 TIMEOUT 无叶——先分段侦察。
- 两个「等裁决/等解冻」严格说也无启动级路线（IXPOTPA 三选项、wt0 规则
  缺失），卡内已按等裁决/等解冻登记，不算 UNRESOLVED 缺判词。
- **零 UNRESOLVED 覆盖缺口**：51 条全部有判词出处（§1.x + DEBTS），未发生
  「数据源之间对不上而无法写卡」的情形；§4 的 5 条矛盾均已按上述处置。

## 6. 验证记录（车道内自检，编排者复核为准）

- `git apply --check`（主仓 HEAD `ee760c2b`）：**PASS**；`git status` 零改动。
- 前缀逐字节比对：`## 9.` 前 42,753 字符与原文件一致（§1–8 未动）。
- 51 名覆盖 grep：DEBTS 51 开行全部命中新 §9，零缺失；地图 SORRIED 双向
  差集为空。
- asm_line 锚核对：51 行 `Assembly.lean:<line>` 引用与 DEBTS `asm_line`
  一致（ZTG 两卡为斜杠压缩形式，已逐个确认）。
- commit 锚：25 个 hash 全部在主仓 `git log --oneline -1 <hash>` 核实存在。
