# DELIVERY — nli-recost-w1

## 一句话结论

**Rule P 的实测单叶成本（gen 6.7–13.2 s、内核 27–50 s）套到 30 条 6D FARM 债上，bb_arb 实测叶树是 ~10⁵ 叶（不是 10³）⇒ 只有 1 条（`nliRestIXPOTPA`，多项式析取支，0.59 CPU·h）落在 ≤10 层；其余 ≥27.8 CPU·h，典型 ~1,100 CPU·h；30 条按中位数外推 ≈25646 CPU·h，接口级 `nliOx3q1h` 另计 ≈64553 CPU·h。**

## 前 5（按实测/定标成本，含目标层）

| # | 债 | CPU·h | 层 | 备注 |
|---|---|---:|---|---|
| 1 | `nliRestIXPOTPA` | 0.59 | <=10 | TRUNC@200000 节点 → 叶数=(节点+1)/2; poly/plain 档（5–20 ms，SCALED）：区间 0.17–28.9 CPU·h |
| 2 | `nliRestPEMKWU` | 27.8 | 10-50 | TRUNC@200000 节点 → 叶数=(节点+1)/2 |
| 3 | `nliRestTEWNSCJ` | 27.8 | 10-50 | TRUNC@200000 节点 → 叶数=(节点+1)/2 |
| 4 | `nliRestQITNPEAv24003532128` | 33.8 | 10-50 | TRUNC@200000 节点 → 叶数=(节点+1)/2 |
| 5 | `nliRestTXQTPVC` | 79.9 | 50-200 | TRUNC@200000 节点 → 叶数=(节点+1)/2 |

**工单要求的「≤10 CPU·h 的 3–5 条短名单」只能交付 1 条**（IXPOTPA）；其余 4 个名额用最便宜的实测条目补位，均超 10 CPU·h。

## 交付物

- `RECOST.tsv`（34 行 = 30 case-mapped + 4 接口级）+ `RECOST.md`（方法/分层/前 5/阻塞/不确定性）
- `SAMPLES.tsv` + `SAMPLES_SUMMARY.tsv`（Rule P gen 采样；真 emitter 与逐位复刻互验）
- `EVIDENCE.md`（命令与日志索引）/ `STATUS.md`（过程）
- `MAP.tsv` `AST_STATS.tsv` `EXPRESSIBILITY.tsv` `DISJUNCTS_narrow.tsv`
  `OX3Q1H_CONJUNCTS.tsv` `OX3Q1H_CASES.tsv` `IFACE_IDS.tsv` `KCB_CONJUNCTS.tsv`
  `CLOSED_TRANS.tsv` `MAIN_PRIMS.tsv` / `cases_missing/` `cases_narrow/` `ox3q1h_cases/`
- `scripts/`（12 个脚本）+ `logs/`（bb_arb、采样、真 emitter、角点扫描）
- **无 `patch.diff`**：本单不改仓库任何 tracked 文件（零 patch）

## 关键给编排者的话

1. **不要按 Rule P 排 FARM 波次**：30 条里 **19 条 >200 CPU·h**（典型 ~1,100 h/条），按 27 s/叶的实测下限算也不可能在合理窗口内完成。
2. **唯一 ≤10 候选 = `nliRestIXPOTPA`**：它的前 6 个析取支全是多项式，bb_arb 的 `ite` 事件实测 0，10⁵ 叶里 99,915 叶走 poly 档（~20 ms/叶）。风险：poly 档成本是从 trust-base §7 的 y-space shard 类推（SCALED），若实际按 sqrt/atan 档（1 s/叶）则是 ~28 CPU·h。
3. **3 条 cell3 是 BLOCKED，不是贵**：`log`（matan）+ `ite mode=eq` + sqrt 底非正的检查器规则缺失；补规则前不要投人。
4. **先修 replica 缺陷**：`tmexact.arctanINegP`（2 行，`neg`→`ineg`），否则 27 条里 12 条的真 emitter 直接崩。
5. **接口级 `nliOx3q1h` 的 46 条线性合取是纯证明工程**（`linarith` 级，CPU≈0）——如果要在接口级拿到进展，这是唯一不被叶数卡住的部分。

