# DELIVERY — cwplan-v2（MASTER-PLAN v2 起草车道，2026-10-28 深夜）

- 状态：**完工**（纯文档车道：主仓 tracked 零改动、零 lake、零闸、零构建、
  零 lean 探针；只读 git + 快照普查 + apply-check 复测）。
- 交付物（本目录）：
  - `MASTER-PLAN-v2.md` — 编译窗执行总纲正本（替代 v1；铁律 → S0 前置核查 →
    总序一览 → 逐件执行单 S1-S13 + P1/P2 → farm 并行批 → 三张铁序表 + 碰撞全表 →
    dedup 登记册 → 待落件总表 → e2e 重扫账本 → USER-RULING（已裁）→ 风险清单）。
  - `CHANGES-VS-V1.md` — 对 v1 的全部差异（新增/重排/删除/被推翻数字/DECIDE 现状）。
  - `DELIVERY.md` — 本文件。

## 1. 步数与关键路径

- **执行步 13（S1-S13）+ 占位层 P1（LA35 三方，PENDING-KIT）+ 条件登记层 P2（8 件）**；
  重扫断言点 7 个（R1/R3/R3'/R4/R5/R6/终收），全部可机械断言。
- **关键路径**：A2 READY（**10-30 早 7-9 点**，745/2,775 @22:12、≈58-61 片/时）
  起算：S1→S7 小闸批 ≈ 12-17h（跨 10-30 至 10-31 午）+ S8-S11 ≈ 4-6h（10-31 晚）
  + S12 闸 1-1.5h → 分段长跑 50-55h → **11-02 晚-11-03 晨全链收官**
  （v1 的 11-01 晚-11-02 晨因新增 S2/S3/S7 顺延约 1 天）。
- farm 批（B0→B1→22 发射）全程并行不占关键路径；正本 = `b0kit-w1/B0-FIRE.md`。

## 2. 三项裁决一行效应（均已裁，直通执行）

- **① (c1) 批** → S2 落地：切换日 157 = 真根计数非债务反弹（R1 基线断言 161），
  L0 杠杆 −1（→160），LA1 22 件直源获得唯一清零通道，兑现下限 130。
- **② 不停** → 无窗前批、无 A2 kill/restart；poolc/SF-77/波 1 全在 READY 后，
  关键路径不受扰动。
- **③ 并案批** → S7.1 执行件 = 仓内 `81a-82-combined-stablesy.patch`
  （SF_ITEM=82、LA23+LA36 两文件两闸）；81b 归档不落。

## 3. dedup 与冲突新发现（本车道普查增量）

- **dedup 11 条**（正本唯一）：最重要三条 = la2027-w2prep kit2/3/4 ≡ casebank
  CASE{4,5,6}-kit+la23prereq 步 4（正本 casebank）；la22c LA38 顺手件 ≡ mnt11 kit
  （正本 mnt11）；sfc1c2draft patches ≡ 归档 patches（md5 逐一相同）。全册见
  MASTER-PLAN §5。
- **同文件碰撞全表**：除三张铁序表（LA23 四方 / LA35 三方 / Assembly-LocalConcl）
  外，新增普查发现 = LA22 三方（SF-77→波 1→la22c 不落）、LA24 三方（la23prereq
  步 4 ≡ CASE4-kit 段 3/4 同文本、CASE kits、SF-80）、LA38 双方（mnt11 正本 vs
  la22c 不落）、LocalConcl 三方（C1→m1asm→SF-73 已落区）。MASTER-PLAN §4 表 D。
- **口径勘误（对今晚案卷）**：casebank 序列的 e2e 可观测净 = **−1**（+2 NEEDS
  −3 CASE），编排者/casebank 的「−12（+2/−8/−3/−3）」实为**文件级 sorry 净**；
  证据 = triage TSV 分文件计数 + 前置件零真证消费者 grep + e2e 传播机理。
  R6 两套断言并给（144 / 133），重扫实测即裁决（MASTER-PLAN §7 注†）。

## 4. apply-check 复测汇总（本车道实测，HEAD `2fc6d6e3`/`432a9dbc`）

| patch | 结果 |
|---|---|
| 77-funlist-dual-table | PASS |
| 78-79-twin-mismatch-packingconcl | PASS |
| 80-k3-builder | PASS |
| 81a-stablesy-hs-param | PASS（被 combined 取代，备件） |
| 81b-stablesy-drop-field | PASS（归档不落） |
| **81a-82-combined-stablesy（执行件）** | **PASS**（`432a9dbc`；numstat LA23 +44/−22、LA36 +26/−22） |
| 82-stablesy-d-fidelity（standalone） | pristine FAIL（预期：基于 81a 态；`-3` 亦 FAIL 无 blob）——互斥不排入 |
| mnt11 kit-la38-taustar.diff | PASS |

## 5. 纪律披露

- `git status --short` 原文（结束时刻）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  主仓 tracked 零改动；未触 `lean/.lake/`、A2 进程与锁。
- 零 lake 子命令、零闸、零构建、零 lean 探针（连 LEAN_PATH 直调也未用——本车道
  无需）。
- 允许的只读操作已用尽：`git log/diff --check/apply --check/apply --numstat/grep/ls/md5`
  （apply --check/-3 与 numstat 对 8 件 patch/diff 各跑一次，均为 git 只读检）。
- token 量级：本车道无自测计量手段，未报精确值；作业形态 = 单 session 纯文本 +
  只读 git，无子 agent（量级远低于 casebank-close-w1 的 34.8M）。
- 快照普查覆盖：任务书点名的 25+ 目录全部 `ls` + 关键文件通读；10-28 当日全部
  40 个快照逐一核对 mtime，凡含待落件/kit/patch/闸命令者均已登记（§6 待落件
  总表 + P2 条件层），无遗漏。
