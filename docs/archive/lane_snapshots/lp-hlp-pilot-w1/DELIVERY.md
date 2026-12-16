# DELIVERY — lp-hlp-pilot-w1（5,500 条 LP 叶装配 pilot）

日期：2026-12-05 ｜ 车道：`/tmp/lp-hlp-pilot-w1/` ｜ 快照：`~/c17_backup/lane_snapshots/lp-hlp-pilot-w1/`
主仓 tracked 零改动（`git status --porcelain` = 0 行）；M-05 目录只读；pilot 产物未落库。

## 判词：`LP-PILOT-OK`

验收清单（全部满足）：

| 条件 | 结果 |
|---|---|
| 22/22 片 RC=0 | 是（22 片 × 250 条 = 5,500 条，全部 0/0，见 Evidence §2） |
| master RC=0 | 是（wall 4.38 s，olean 101,040 B） |
| `lpAllPilotPinned` 标准三 / 零 sorryAx | 是：`[propext, Classical.choice, Quot.sound]`，无 `sorryAx` |
| ≥3 负控失败 | 是，4 条按预期失败（ti→idCanonical、packedC 清零→dual_check、缺 import、错 exact 名） |
| 无 checker 重展开 | 是：22 片源 `decide|checkDualCMTF` 命中 0；每片 wall 4.6–5.1 s 恒定（250 条若重展开 ≈ 1,845 s） |
| 成本与审计同量级 | 是：mean wall 4.807 vs 4.69 s（+2.5%），user 2.751 vs 2.68（+2.6%），olean 3.651 vs 3.65 MB（+0.03%） |

## 关键结论

1. **唯一未测环节已测**：M-05 的 pinned 证明（`⟨Kepler.LP.M05.T<id>.pin⟩`）可被切片装配直接复用。
   22 片全部只 import 预编译 pin olean（5,500 个，全部命中），片内没有任何 `decide`/`checkDualCMTF`；
   checker 证明没有在装配层重展开。
2. **hLP 成本口径不变**：装配段实测/外推 173 片 ≈ 831.7 s wall（0.231 h）+ master 4.4 s；
   CPU ≈ 0.133 h。加上 pin 生产 88.0 CPU·h = **88.133 CPU·h**，与审计的 corrected 88.13 一致。
   即 `LP-COST-CONDITIONAL` 的 88.0–88.1 CPU·h 全部是 pin 生产，装配不是第二个成本中心。
3. **审计模板有 2 处脚本级错误（已在本 pilot 本地修正，陈述零变化）**：见 ERRATA E1/E2。
   修正后 22 片 + master 全绿；22 片生成物与 M-05 `leaves/` 逐字节相同。
4. **负控口径提示（ERRATA E3）**：packedC 的最低 32 位是 header（`packedC / 65536 / 65536` 被剥掉），
   改该区域不改变被认证载荷（RC=0 属预期）；清零 payload（b2）则在 `dual_check` 的 `decide` 处失败。
   pin 载荷与 id 的绑定仍依赖生成器 provenance（审计 BLOCKED 项之一，本 pilot 不覆盖）。

## 数字（实测，2026-12-05）

- 22 片：mean wall 4.807 s / user 2.751 s / RSS 5.74 GB / olean 3.651 MB；总计 wall 105.76 s、user 60.53 s、olean 80.31 MB。
- master：wall 4.38 s / user 2.27 s / sys 2.11 s / RSS 6.243 GB / olean 101,040 B。
- 45 条 `#print axioms`（22 片 × 2 + master）全部为 `[propext, Classical.choice, Quot.sound]`。
- 外推 173 片：wall 0.231 h（审计 0.225 h，+2.7%）；CPU 0.132 h（审计 0.129 h，+2.9%）。
  偏差归因于编译时另 2 条车道（M-05 pin、n1_i30）并发；olean 尺寸逐字节同量级，不构成 ERRATA。

## 覆盖边界

22 片按审计 `pilot_chunks.json` 为 Easy00–10 + Root00–10（5,500 / 42,889 = 12.8%）；Hard00–77、Easy11–17、Root11–76 未在本 pilot 实编译。切片装配形状由同一 `gen_leaves.py` 模板生成，但 Hard 族与其余 Root 片的实际装配/成本属外推（M-05 pin 仍在飞）。

## 证据与复现

- `Evidence.md`：环境、22 片逐片 table、45 条 axioms 原文、5 条负控原文、无重展开证据、成本对照。
- `ERRATA.md`：E1 id 列表名、E2 左结合 append + 平铺 rcases、E3 header 负控口径。
- `logs/`：gen_leaves、22 片、master、5 负控、axiom probe、RC 汇总。
- `out/`：`cost_summary.json`、`chunk_results.csv`、`table.md`、`AxiomProbe.olean`。
- `src/`：修正后的 `LPLeafPilot.lean`（右嵌套 append + 正确 id 名）。
- `scripts/`：本车道使用的复制/生成/编译/负控脚本（gen_leaves 与 compile_leaf 为 M-05 脚本的 pilot 本地副本，路径已重定向）。
- `SHA256SUMS`：快照内全部文件；快照 0 symlink。
