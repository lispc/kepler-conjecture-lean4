# DELIVERY — triage-w1

基线 `4ff27ac1` · 2026-10-27 · 主仓 tracked 零写入、零构建零锁（shell 仅 grep/awk/sed/wc/ls + git 只读）。

## 文件清单

| 文件 | 内容 |
|---|---|
| `direct-source-triage.tsv` | 151 行 × {name, file, line, 级, 理由, HOL锚或阻塞件, 建议波}；name/line 与定位索引全量 diff 通过 |
| `triage-report.md` | 分布统计 + 对账表 + 5 波清账方案 + 关键发现 |
| `loc-151.tsv` | 中间产物：151 直源的 module/decl/file/line/parent 定位索引（0 MISSING） |
| `raw-151.tsv` | 中间产物：TSV 原始 151 行抽取（模块/decl/parent） |
| `PROGRESS.md` | 两次快照（核数定位 / 151 位点全读 + 分级定稿） |

## 分布一行汇总

**A3 / B28 / C14 / D0 / E106 / F0 = 151**（Assembly 81 = B1+C3+E77；Text 70 = A3+B27+C11+E28+…；
波次：W1 银行装配 30 · W2 A2 完工 1 · W3 poolc 31 · W4 farm 78 · W5 C 尾 11）。

## 关键发现（三条）

1. D 与 F 均为 0——151 个直源逐一实证为真 sorry 债，无 SF 误植、无文档误报，M0 账面干净。
2. farm 面 106/151（70%）：77 条 Assembly nli 桩形状逐字同一，A1 模板（`286d11b8`）+ A2 在飞
   件已把闭法压成"发射-粘合"两步；直挂恰 5 件（nliOx3q1h / nliMNTv11 / nliLpIneqs /
   nliPackIneqDefA / nliKcblrqcIneqDef），是 farm 波仅有的语句级前置。
3. B 面 28 件中 27 件聚集于 LA1 registry（§0 排队第 6 项预判实证成立），建议 W1 首发单波
   清 30 件（A3+B27）；注意 `EAPGLE_p27`/`SCS_6I1_BERAK_BY_CSTAB` 闭时将把 LA22 is_scs
   注册表族（场外 ~10 桩）拉入锥，届时发 M0 口径预公告。
