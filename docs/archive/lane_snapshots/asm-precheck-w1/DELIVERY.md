# DELIVERY — asm-precheck-w1（tskasm 装配预检，纯读码，零 lean 零 lake，主仓零改动）

日期：2026-11-16。工单 tskasm（装配预检）。止损内完成（~1.5 h）。

## 三行结论

1. **两个 TODO 都判 `rfl`，置信度 HIGH**：`tsk_atan1_eval` 两侧 AST 在 `.atan1K→
   .arctanK` 归一后逐字节相同（164,385 字符对拍 diff=0）+ `transReal` 对两 tag 同 iota
   到 `Real.arctan`（Expr.lean:74-80）；`tsk_box_eq` 两侧 def 体字面量逐字节相同；
   fallback 序与失败信号已写死（TODO_RESOLUTION §1.3/§2.3），最终裁决在 runbook P0
   分钟级探针。
2. **202 模块审计非零意外——抓到 1 个阻断级生成器缺陷**：全部 6,612 条 `.leaf` 首实参
   写成模块名而 `PosTree.leaf` 需要盒项 `kBox<tag>`（生成器 `03_emit_assembly.py:252`
   用错映射；validate.py:381 只查第二实参故漏检）⇒ 不修必炸；修复 = 199 条确定性 sed
   （逐字符命令已交付）。另有 203 个 stale cap-24 shard 混在 shards/（删）与 Close 缺
   两条 set_option（补）。
3. **runbook 关键路径 ≈ 3–5.5 h 串行**（工单估 5–8 h 下缘；大头 = 199 shard 波
   1.7–3.3 h，唯一不可并行段），含 P0–P5 分级探针、闸 checklist（双 `#print axioms`
   亲跑、SORRIED 53→52 对账、585 native 集不变断言）与一笔 commit 形态（先例 3cb72c17）。

## 交付文件

| 文件 | 内容 |
|---|---|
| `TODO_RESOLUTION.md` | 两 TODO 纸面判定（HIGH，含依据行号）、逐字符 tactic 行与 fallback 序、三处生成器缺陷修复（§3） |
| `LANDING_RUNBOOK.md` | 修复前置 → olean farm 合并 → P0–P5 分级探针 → 编译序（PosTree→199 shard→骨架→Close，直编命令模板）→ 闸 checklist → 时间预算 |
| `PRECHECK.md` | 202 模块结构审计总账、import DAG、命名空间/撞名核对、PosTree↔HullTree 孪生核对、缺陷清单 |
| `RISK_REGISTER.md` | 15 条风险（每条带旁路）+ 已消解观察项 |

## 纪律核查

主仓 tracked 零改动（未 `git add`、未 commit、未 push）；未起任何 lean/lake 进程；
shell 检索全 rg（`~/.kimi-code/bin/rg`）；产物全落本快照目录；工作区
`/tmp/asm-precheck-w1`（仅临时探查，无遗留依赖）；数字均为本车道读码/对拍实测，
注明日期 2026-11-16。
