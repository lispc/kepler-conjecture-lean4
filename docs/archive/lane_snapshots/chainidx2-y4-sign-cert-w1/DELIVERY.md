# DELIVERY — chainidx2-y4-sign-cert-w1

日期：2026-11-22；派单 HEAD `09b27eb4d8bfcac0c11555618f246419a637688c`。

## Verdict: **BLOCKED（最终允许深度的上界仍严格为正）**

只处理了 `chain_idx2` / `c2_mfuna` 的 y4 一条二阶导非正/凹性义务。独立公式推导与双实现点值校验通过，且逐项有理 Bernstein 上界及独立重放均有效；但这些上界太松，未形成盒上负性证书：

| 位置 | 21 项上界总和 | 状态 |
|---|---:|---|
| root / corner 2 | `+0.3303225029127749` | ROOT_OPEN |
| split2 / cell00 / corner 2 | `+0.31798148090412515` | ROOT_OPEN |
| split16 / cell00 / corner 2（最终允许深度） | `+0.28001511031005605` | OPEN |

split16/cell00 已处于预注册的最终 16-cell 树，不能继续细分。因此按硬上限停止：**0/16 空间 cell、0/64 证书单位闭合**。只评估了最终深度的 1 个单位；其余 63 单位在首次最终深度失败后未计算。该单位及其三个 root 继承项均已独立重放，replay pending=0，所有上界仍一致为正。

这不是 concavity 的反例，只是本证书路线在预算内未闭合。

## Lean / patch 状态

- 外证硬闸未过，故**没有生成 Lean 代表件、olean、`patch.diff` 或新定理**。
- 没有 `#print axioms` 输出可报告：本车道没有新 Lean 声明，未声称通过验收。
- 新增 `axiom` / `sorry` / `admit` / `native_decide` 均为 0；K2、585 信任基座及所有 def/陈述未改。
- 不记 chain_idx2 全六方向、S2a 或顶层 −1；没有第二代表件、P0、mono、def 重发、S2b/S5/Assembly/Graphs 工作。

## 交付物

- `Evidence.md`：公式、半代数表示、精确上界、独立重放、wall/RSS 与范围审计。
- `cert/final_report.json`：机器可读的 BLOCKED 结论。
- `cert/plan.json`、`cert/cells/split2_plan.json`、`cert/cells/split16_plan.json`：预注册预算与 cell。
- `cert/root_c2_cross_identity.json`、`cert/cells/split16_00_c2.json`：精确有理上界。
- `cert/replay/split16_00_c2.json`、`cert/replay/root_c2_*.json`：独立重放证据。
- `scripts/`：公式/装配/生成器/独立重放器；`logs/`：成功、失败与超时记录；`work/`、`cert/`：稀疏多项式及逐项 checkpoint。
- `START.md`、`WIP.md`、`SHA256SUMS`。

## 范围与现场

主仓 tracked、`.lake`、`reference` 零写入；未 apply/commit/push/stash/clean/checkout。既有 `.DS_Store`、`IysL23*`、`IysSlots.lean` 未触碰。S2b 保持暂停，fat1/precompile/恢复链及其它车道未动。未启动农场、certtm、Mono*、D 层、lake build、auto_gate 或地图仪器。

后续若重做，需要比本路线更紧的新表示或半代数分解；不得以本次正上界冒充证书，也不得在 16-cell 上限外继续细分。
