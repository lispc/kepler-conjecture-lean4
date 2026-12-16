# DELIVERY — ox3q1h-s2ba-vertex-w1（S2b-a 顶点银行）

日期 2026-11-22；派单 HEAD `09b27eb4d8bfcac0c11555618f246419a637688c`。
状态：**PAUSED / 暂不采用（用户 2026-11-22 裁决）**。最终保存 B00–B10，共 656/976 点、22,000 条车道自审计定理；B11 中断且无 olean；Batch1 适配 0/4 编译。现有 patch 不进入主仓。以下为施工期记录，暂停后的权威口径见 `PAUSED.md`。

## 范围与结论

- 只做 `hcorner` 的 S2b-a 顶点银行。已精确重建 1,040 顶点，扣除已落 Batch1 的 64 点（`P0032–P0063 ∪ P0224–P0255`）后恰为 976 点；分区为 16 + 15×64，无重复、无漏点。
- 全部 16 批顶点 Lean 已生成：976/976 点、471,018 行、10,912 条新 `(idx,pid)` 原始 margin 消费定理、29,856 条声明及同数 `#print axioms`。
- 另为已落 Batch1 生成 4 个纯消费适配模块：800 条缺失原始 margin、8,852 行；不重发 64 个顶点。连同既有 64 条 c41，原始 margin 覆盖闭合为 10,912 + 800 + 64 = 11,776 条 `(idx,pid)`。
- 顶点供给采用 Batch1 同款接口：精确 B 字面量 ≤ 原始 margin 表达式；现有 `c*_mfuna_at` 可在消费侧重写。每点另有 `volY/S/D/g4/d1` 证书。未改任何现有 def/陈述，K/B 冻结。
- **未做** S2a/hslp/chain_idx2、S2b-b 3,524 split 格点、S5、Assembly/Final/Graphs；**未预支顶层 SORRIED −1**，根面未由本车道重验。

## 代表批硬闸

B00（P0000–P0015）先行：152 tuple、96 消费边、496 定理。RC=0/error=0；496/496 公理输出恰 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`；116.47 s，峰值 RSS 10,590,044,160 bytes，olean 154,603,640 bytes。

独立第二实现 `work/replay_representative.py` 不 import 发射器或 `g4cert/g4core`，11,024 条断言 PASS：点集/box/常数、全部 152 tuple 的分支与区间方向、sqrt/Taylor 证书、16×5 括号与 `POINT_CERTS` 逐 Fraction 全等、96 条精确 margin、8 条合取的全 64 角最小值/argmin、全部定理与审计数量。

## 量产状态

| 批 | 点 | tuple | 消费边 | 声明 | 行 | wall(s) | 峰值 RSS(bytes) | olean(bytes) | 审计 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| B00 | 16 | 152 | 96 | 496 | 9798 | 116.47 | 10590044160 | 154603640 | PASS |
| B01 | 64 | 496 | 1200 | 2576 | 37470 | 464.91 | 21516009472 | 553154784 | PASS |
| B02 | 64 | 440 | 1104 | 2368 | 33430 | 420.33 | 21265203200 | 497182208 | PASS |
| B03 | 64 | 392 | 984 | 2152 | 31146 | 386.88 | 20229177344 | 454806400 | PASS |
| B04 | 64 | 496 | 960 | 2336 | 36466 | 468.19 | 22409494528 | 549669448 | PASS |
| B05 | 64 | 440 | 1512 | 2776 | 37354 | 484.67 | 22183149568 | 535581584 | PASS |
| B06 | 64 | 336 | 928 | 1984 | 27632 | 373.71 | 18787352576 | 401368376 | PASS |
| B07 | 64 | 440 | 608 | 1872 | 31514 | 420.67 | 20756430848 | 474376048 | PASS |
| B08 | 64 | 440 | 768 | 2032 | 31118 | 403.18 | 20463697920 | 478170488 | PASS |
| B09 | 64 | 440 | 528 | 1792 | 30026 | 391.34 | 20039876608 | 462368840 | PASS |
| B10 | 64 | 440 | 352 | 1616 | 28362 | 352.19 | 19370655744 | 448104376 | PASS |
| B11 | 64 | 440 | 544 | 1808 | 30418 | - | - | 0 | PAUSED（中断，无RC/olean） |
| B12 | 64 | 440 | 368 | 1632 | 28634 | - | - | 0 | NOT_RUN / PAUSED |
| B13 | 64 | 384 | 352 | 1504 | 25746 | - | - | 0 | NOT_RUN / PAUSED |
| B14 | 64 | 384 | 256 | 1408 | 25106 | - | - | 0 | NOT_RUN / PAUSED |
| B15 | 64 | 384 | 352 | 1504 | 26798 | - | - | 0 | NOT_RUN / PAUSED |


每批 audit 要求 RC=0、error=0、manifest 声明集合与实际公理输出完全一致、每条恰标准三、零 `sorryAx`、源 SHA 一致。全部原始日志在 `logs/compile_batch_*`，结构化结果在 `logs/audit_batch_*.json` 与 `state/progress.json`。

### Batch1 消费适配（不重发顶点）

| 适配 | 新 margin | 声明 | 行 | wall(s) | 峰值 RSS(bytes) | 审计 |
|---|---:|---:|---:|---:|---:|---|
| A | 200 | 200 | 2213 | - | - | PENDING |
| B | 200 | 200 | 2213 | - | - | PENDING |
| C | 200 | 200 | 2213 | - | - | PENDING |
| D | 200 | 200 | 2213 | - | - | PENDING |


Batch1 适配的编译依赖按岛协议补建 `PackingAuto23/24/25` 与已落 `Ox3q1hS2bBox5CornersA–D`，输出仅在 `/tmp` 复制池；不改主仓 `.lake`。

## 对账、行数与 patch

- `data/RECONCILE.log`：1,040 点唯一、184×64=11,776 引用边、Batch1 A/B/C/D=410/426/426/410（合计 1,672）、剩余 976、P0 3,524 格点零混入。
- `state/generation_validation.json`：976 点、10,912 新消费边、29,856 定理及审计全部唯一；分支 B1=6,506、B3=38、B2=0。
- `state/consumer_coverage.json`：全部 11,776 `(idx,pid)` = 本车道 10,912 条新原始 margin + Batch1 适配新增 800 条 + 已落 64 条 c41。适配只消费已落顶点证书，不重发 Batch1 点。
- G4CORNER 风格共享已实测：代表批 612.4 行/点，全量平均 482.6 行/点，**未达到** 110–250 行/点估计。未为凑行数删除证书或消费边，也未放宽任何括号。
- `patch.diff` 为 20 个纯新增 `a/lean/... b/lean/...` 文件；`state/patch_validation.json` 记录每个 hunk 逐字节重建源 PASS。车道未 apply/commit/push。
- 主仓 tracked/`.lake`/`reference` 零写入；既有 `.DS_Store`、`IysL23*`、`IysSlots.lean` 未动。olean 仅在 `/tmp` 岛用于实测，不作为交付源。

## 交付物与复现

`START.md`、`WIP.md`、`DELIVERY.md`、`Evidence.md`、`patch.diff`、`src/lean/Kepler/Text/Ox3q1hS2bVertexB00–B15.lean`、`src/lean/Kepler/Text/Ox3q1hS2bBatch1MarginsA–D.lean`、`work/`（生成器/重放/队列/审计）、`data/`、`manifests/`、`logs/`、`replay/`、`state/`、`SHA256SUMS`。

```bash
python3 work/rebuild_bank.py
python3 work/emit_vertex_bank.py --batch 0
python3 work/replay_representative.py
python3 work/validate_generation.py
bash work/compile_queue.sh 01 02 03 04 05 06 07 08 09 10 11 12 13 14 15
python3 work/emit_batch1_margins.py
bash work/compile_batch1_adapters.sh
python3 work/summarize_progress.py
python3 work/summarize_adapters.py
python3 work/make_patch.py
```

编译通过 `work/orch_compile_island.sh` 调用同一全局 3 槽 guard；该车道私有副本只增加 `ORCH_SOURCE_ROOT`，不改共享脚本。失败批保留 rN 日志并停止；不删点、不降精度、不改陈述。
