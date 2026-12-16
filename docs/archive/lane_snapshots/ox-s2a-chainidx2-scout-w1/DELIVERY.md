# DELIVERY — `ox-s2a-chainidx2-scout-w1`

日期：2026-12-02。零 Lean / 只读 / 异步。主仓 tracked 零改动；未跑 Lean、
`lake build`、`auto_gate.sh`、地图仪器。快照
`~/c17_backup/lane_snapshots/ox-s2a-chainidx2-scout-w1/`（0 symlink）。

## Verdict

**S2a 0/1,159 是供给缺口，不是链定理缺口**：`chain_idx2`
（`Ox3q1hChainBatch1.lean:307`）已是标准三条件链；缺的是它的 `hsl`
（六轴 `f'' ≤ K`）的 Lean 证明。当前三条符号包络（整盒 N/D、共享原子、
逐项 Bernstein）实测不可用；2026-12-01 fleet 只闭了 `c2_mfuna` 的
**y4 单轴/单签名/box1**（8,608 叶，≈709 CPU·h 分段），且无解析桥、未落库，
用户已暂停。

**三分判词（限当前表示/预算）**：

- **C（当前表示不可行）** —— 全量 S2a（1,159/689 槽、378 族）按已测单价外推
  ≈10^5 CPU·h（HOL 全 230 条 757.3 CPU·h 的 10^2–10^3 倍）；**不是数学 NO-GO**。
- **A（可闭）** —— 单个 `(box,dim,签名)` 族：fleet y4 已算到 8,608 叶、代表叶标准三；
  仍缺解析桥与全叶编译。
- **B（需 DEF-FIX）** —— 两级 checker 可把单族压到 120–190 CPU·h，但仍不足以
  让 378 族全量可排产。

**行动**：先单盒 pilot（P0→P1/P2）定量；过不了 ≤100 CPU·h/族 + ≤2 车道日闸
就转 HOL-faithful，不要直接发射全量。

## 关键数字

| 指标 | 值 |
|---|---:|
| S2A_SLOTS 旧总表 | 1,159 槽 / 184 consumers |
| `ox-derive-72-w1` 后 live | **689 槽 / 107 consumers / 46 boxes** |
| live 槽型 | 565 CONCAVE_WHOLE + 35 REBATE_WHOLE + 78 REBATE_PIECE + 11 MONO_Y4 |
| body 签名 | 44 |
| **(box,dim,sig,K) 证书族** | **378**（线性端点支配 354；y2class 189 仅假设，不可用） |
| 107 essential | 66 PLAIN + 41 HALF；17 split；16 y4-内部；11 mono |
| 107 essential est_loc | 820,420 行（split 631,450；box 5/13/14 的 4 条 540,760） |
| fleet y4 单族 | 8,608 叶 / 967.10 s 未分段 / 274–345 s 分段 / 709 CPU·h 全量 |
| HOL 全 230 条 | 7,318 叶 / 757.3 CPU·h |
| S2b-a | PAUSED；976 顶点 471,018 行 / 29,856 声明 / 46.7 MB；656/976 已编、4.67 GiB olean |
| S5 | 未接线；chain batch 不在 Nli 闭包；三池 0 Ox3q1h olean |

## 建议

1. **先 P0（0.5 车道日，零 Lean）**：同一 700 节点 DAG 换 box1 另两个 B 签名
   （0.129699 / 0.065103）重扫叶数，测「378 族乘数」。
2. P1/P2 只做单盒单轴（y1 / box5 y4），单族 ≤100 CPU·h 且 ≤2 车道日；
   否则 **PAUSE_COST**。
3. P0–P2 出数前不发射 689 槽 / 378 族；若过不了成本闸，转 HOL-faithful
   区间 Taylor（757.3 CPU·h 级 parity），不要继续堆 S2a。
4. 文档 ERRATA：`nli-campaign.md:2144` / `handoff-2026-12-01.md:81` 的
   「chain_idx2 数学全闭」应限定为 y4/box1/单签名；S2a 有效面改为 689 槽。

## 交付清单

- `S2A-SCOUT.md` — 侦察报告（失败形态 / 1,159→689→378 / A-B-C-D 路线 / 优先级）
- `evidence.tsv` — 57 条证据（anchor + must_contain + claim/conclusion）
- `scripts/parse_s2a.py` — 只读槽表/普查解析 → `logs/parse_s2a.{json,tsv}`
- `scripts/whole_box_probe.py` — 只读复跑 fleet y4 AST 整盒/均匀细分 →
  `logs/whole_box_probe.json`
- `scripts/build_evidence.py` / `scripts/check_anchors.py` — 证据表生成/校验
  （57/57 PASS）
- `logs/` — 所有 stdout/stderr、`anchor_check.txt`、`import_check.txt`
- `SHA256SUMS` — 本目录全部文件的 SHA-256（不含自身）；0 symlink

## 边界

- 只读主仓/快照；零 Lean、零 `lake build`、零 `auto_gate.sh`。
- 未 apply/commit/push/patch；未改任何 Lean 文件、K/B、陈述。
- 结论限定「当前证据 / 当前表示圈」；UNRESOLVED 见报告 §6。
