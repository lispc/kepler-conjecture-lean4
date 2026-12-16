# DELIVERY — lane w5sf-prep（2026-10-27，基线 b8085328）

任务：对 `poolc-w5/DELIVERY.md` §「SF 提案（2 项）」做裁决前机械核验
（正本锚定 / 偏差定性 / 消费面普查 / 补丁健全性 / 闸面预判 / 风险评级）。
只核验、不裁决、不落库。主仓 tracked 文件零写入、零构建零锁。

## 交付清单（本目录）

- `adjudication-memo.md` — 两案逐项核验（1-6）+ 收益口径核验附表 + 裁决建议
- `PROGRESS.md` — 时间线与全部锚点/行号实录
- `DELIVERY.md` — 本文
- `TASK.md` — 任务书（原有）

## 两案一行结论

1. **`beta_bumpA_yP25` def 填体（PA25 :108）**：核验通过，风险**低**——
   提案引桥逐字属实但定义正本在 sphere.hl:605-612（立案须补锚）；语义声明
   与 HOL 乘积形等价、无未提偏差；建议按 HOL 逐字乘积形落体，与案 2 合并
   单 patch 双 hunk 走一闸 → **立案执行**。
2. **`beta_bumpA_y_sym23` 证填（poolc-w5 :10014 / 现仓 :9594）**：核验通过，
   风险**低**——语句与 OXLZLEZ3.hl:6937 逐字同构；硬依赖案 1（opaque stub
   等式不可证，local-manifest :222 同判）；HOL 侧 ztg4/gamma10 证明体的实际
   配件 → **立案执行（与案 1 同车，勿单飞）**。

## 关键发现（裁决前必读）

- **基线态漂移**：主仓 PA25（a94ecc87）未吸收 poolc-w5 字节（4ea87442）——
  :8731 起落后一整批 w4 真证；提案行号锚是 poolc-w5 刻度（sym23 :10014 vs
  现仓 :9594）。patch 须 content-anchored 并声明基线态。
- **收益口径修正**：「闭 GG_MCELL_GENERAL + ztg4」属实（塌缩链七件全真、
  ztg4 的 19 张 bank 全在 PA21）；「解锁 8+ 直源」**未获证实**——GG_MCELL_GENERAL
  的 HOL 消费者余 4 枚（ztg4/gamma_qx/gamma10/gamma11），其中仅 ztg4 无其他
  前置；**即时净收割 = ztg4 一枚（e2e 直源 −1）**，gamma_qx 缺 bank、
  gamma10/11 缺 critical_weight1a（:9452 仍 sorry）+ bank。「~20」（priority-queue
  :124 原文）是 PA25 族 C 残余 25 枚的长期通道口径，非本两案即时收益。
- **闸三雷区**（statement-fix-proposals.md 实录）：patch 头禁时间戳后缀
  （:2483）；(a)–(f) 节显式（:2565，SF-62 条目为模板）；工作树独占 + 一次
  一文件（:2571）→ 推荐两案合并单闸，THM = `beta_bumpA_y_sym23`。
- 两案均不带 patch，`git apply --check` 无对象可测（如实记录）；改动面评估：
  案 1 = 1 hunk ~7 行，案 2 = 1 hunk ~3 行，同文件（PA25）。
