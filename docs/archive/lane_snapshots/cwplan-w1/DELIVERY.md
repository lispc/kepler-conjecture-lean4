# DELIVERY — cwplan-w1（编译窗执行总纲起草，2026-10-28）

使命：为「A2 BUILD-DONE（预计 10-30 晨）释放构建锁」之后的编译窗出**统一执行
排程**——全部已预验证待落件的机械执行总纲，下一 session 照单执行。

## 交付物

| 文件 | 内容 |
|---|---|
| `MASTER-PLAN.md` | 总纲正文：§0 前置核查 / §1 总序一览 / §2 逐件执行单（S1-S8，每步命令原文+判据+失败分支）/ §3 并行面 / §4 风险清单 / §5 排程校验 / §6 ORCHESTRATOR-DECIDE |
| `PROGRESS.md` | 过程记档 |

## 覆盖件与证据源（全部只读综合，零主仓触碰）

1. **A2 落地波**（−1）：handoff-2026-10-28 §3-4（缺口①②正本）+ a2-rest9-w1
   APPLY-DRAFT/RUNBOOK-G4 §4 + a2-rest9-w2a APPLY（CertG 已在库）+
   Glue 工作树件实测（md5 79aa2155…，namespace A2Rest9W1，:739 槽名核对）。
2. **poolc-w6 重放**（−11）：poolc-w6-replay REPLAY-PLAN/DELIVERY/MD5SUMS
   （候选件 c5e15f8c…，G1 去重，单提交三波 −7/−2/−2，闸 @MCELL3_CRITICAL_WEIGHT）。
3. **SF-77 apply**：proposals §77 全条（(f) 闸命令原文）+ sf77draft-w1
   VALIDATION（patch 规范化 + 探针 A/B）。**推荐拆分单闸**（四条理由见总纲 S4）。
4. **波 1 四 kit**（−4）：w1asm-w2 REVISED-PLAN §1/§4（闸序列原文）+ kit4
   即插件 = sf77draft drafts/SF77-da-db-fill-probe.lean。
5. **tamespine 七件**（+0）：tamespine-pre-w1 DELIVERY/AUDIT §六/MD5SUMS +
   vol1/vol2 APPLY（cp 清单、census.tsv 去 docs_ 前缀）。
6. **lp-w1 全链**（锥 0）：lpw1-prep GATE-PLAN（G0-G6、方案 A、3 提交、
   50-55h 分段）+ lp-w1-root APPLY/脚本。**勘误**：GATE-PLAN 的
   `source scripts/kepler_build_lock.sh` 不存在，总纲一律改 /tmp 版。
7. **farm 解冻**：yclosure-w1 DECISION-TREE（B0）+ EMISSION-RUNBOOK（22 发射）
   + b1bridge-w1（B1 20-28h）+ nli-farm-runbook（批序）。
8. **记账口径**：queue 续 5-7（装配 −3、m1-ledger 点时快照未动）+ handoff §3-5
   （重扫 155± = 151+5−1）。

## 关键结论

- **总序**：A2 落地波（最先，解锁 farm+重扫）→ 小闸批 poolc→SF-77→波 1→
  tamespine（同日 6-9h）→ lp-w1 三提交闸后 50-55h 分段长跑（11-01/02 收官）。
- **并行面**：B0 校准与 lp 长跑不抢锁（求解器非 lake），B0 立即并行（决策门）；
  B1 文本车道全并行；ZTGIJCF4 重求解默认并行+内存暂停规则（保守串行为备选）。
- **关键路径** ≈ 7.5-9.5 天日历内收口（含 A2 等待）；READY 起算 ≈ 3-3.5 天。
- ORCHESTRATOR-DECIDE 六项（总纲 §6），其中 SF-77 形态与 poolc 双闸已给推荐。

## 铁律遵守声明

主仓 tracked 零改动、零构建、零 lake、未碰 A2 进程/锁（仅只读：git log/
status、ls、md5、tail 日志、 Assembly.lean/快照文档阅读）。A2 进度实读 =
shard 564/2,775（olean 计数口径，§9-2）。
