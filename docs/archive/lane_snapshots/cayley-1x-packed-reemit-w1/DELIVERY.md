# DELIVERY — lane `cayley-1x-packed-reemit-w1`（续作收线）

## 判词
* **S2 全量：`1X-PACKED-GO`** — 1,241/1,241 叶 K2 packed 替换件编译 rc=0、零 error、
  逐叶 axioms ⊆ 标准三零 sorryAx（1,241/1,241 同签名）；RT 源零改动池内重编
  rc=0，`mainEstimate_4680581274_1x_proved` = 标准三零 sorryAx。
* **1X-IMPORT：`1X-IMPORT-NO-GAIN-WITHIN-SURFACE`** — import 地板 4.17–4.34 s
  实测为共享基座闭包装载（E0 空文件 0.22 s；单 import 全部 3.77–4.35 s；
  CT 23 MB ≈ Common 1.4 MB 同价）；CT 拆分/kit 轻量入口/PR-86 构建子形三向实测
  全部零收益或证否。gate 4.65 s 在冻结陈述面内结构性不可达（最优叶 5.22 s）。

## 关键数（实测，2026-12-08）
* 叶价：real 中位 **5.41 s**（k0 5.31 / k1 6.19）vs unpacked 落地 **9.30 s/叶** ⇒
  模块级 **1.72×**；边际级（扣地板）≈3×。全量 user+sys 合计 9,455.6 s ≈ 2.63 CPU·h。
* 交付：`patch.diff` = 对 `3cb853b84` 的 1,241 叶替换 patch（1,241 文件
  +28,543/−2,482，`git apply --check` PASS）。**落地须在 5546+K2+T10 联合落地后**
  以一笔替换 commit 进主仓；RT/Nli 零 diff。
* 证据：REPORT.md（全文）、Evidence.md、logs/（batch/ 全量逐叶日志 + axioms
  聚合 batch_axioms.json + import 探针）、scripts/（发射器/批驱动/聚合器/patch 生成）。
