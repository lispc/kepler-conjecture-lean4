# DELIVERY — rulep-fullbox-prescan-w1

> 车道：`rulep-fullbox-prescan-w1`（纯 Python，**全程未启动 lean**）。
> 完成：2026-11-16 01:46 CST；收线 02:00。
> 基线：HEAD `690c5e8e`（含 `2d9eb9cc` 的 `tmexact.arctanINegP` `neg→ineg` 修复）。
> 任务：TSKAJXY 全盒 6,512 叶中**非族 B** 的 5,112 叶，Rule P @ rung 4096 预扫。

## 0. 一句话结论

**5,112 / 5,112 叶全部有 verdict：PASS 5,012，FAIL 100（1.96%）。**
FAIL 集合**恰好等于族 A（已知 NEG 紧叶）的 100 叶**，非族 A 零 FAIL；
PASS 的 lb 余量 min **+3.858434247e−6**（叶 2078）、P50 **+3.619626e−3**、
max **+1.908012963e−2**。族 A 100 叶在 Rule P 下 lb 与 C-rule 逐叶相同
（|Δ| ≤ 5.0e−14），**Rule P 不收紧族 A** —— 这 100 叶需要切叶（CALIB2 已证
一次最宽维二分 100/100 关闭），不能靠 Rule P 内核补叶。

## 1. 补集索引（Phase 0）

- `fullbox.idx` = `0..6511` − `familyB.idx`（1,400）：
  **恰好 5,112**、无重复、与族 B 交集为空、并集 = 0..6511
  （`fullbox_meta.json` 六项 checks 全 true；sha256
  `37c60db929bf6112d661ba04300e09f9f0b0392e1d71f5d0645835d4833ba2b2`）。
- 分组（仅用于报告，不参与预扫）：`famA.idx` 100 叶
  （`guardcons-w1/logs/ite_counts_full.tsv` 的 `ite_hull == 0`，与 familyB
  的 `ite_hull > 0` 严格互补）；`pilot.idx` = {0, 657}。
- 构成核对：5,112 = **5,010 旧叶**（C-PASS 主体）+ **100 族 A** + **2 pilot**；
  族 A 与族 B 无交，pilot ⊂ 补集。pilot 0/657 属旧 PASS 面，单列。

## 2. 冒烟（Phase 0，进量产前）

| 叶 | 段 | verdict | lb | 说明 |
|---|---|---|---|---|
| 0 | pilot | PASS | +8.750860357e−4 | 与 CALIB2 Lean `.atan1K` 值 +0.00087508603573 一致 |
| 657 | pilot | PASS | +2.822432042e−3 | 与 CALIB2 Lean `.atan1K` 值 +0.00282243204208 一致 |
| 10 | 族 A | FAIL | −1.329423071e−4 | `oracle-reject`，pointCerts=0，lb 与 C-rule 相同 |
| 27 / 54 / 124 / 282 | 族 A | FAIL ×4 | −1.487e−4 … −5.40e−5 | 同型 |
| 100 | 旧叶 | PASS | +2.335910226e−3 | 代表旧叶 |
| 4471 | 族 B（对照） | PASS | +9.09708932e−3 | **与 w2 `PRESCAN.tsv` 的 lb 尾数/证书计数逐位一致**（sqrt 46 / point 6 / inv 165 / trans 143） |

冒烟 7 叶（非族 B）+ 1 叶族 B 对照全部按预期落 TSV（15 列与 w2 一致），
证明参数化 worker、in-process oracle 解析、TSV 口径均可复用。

## 3. 量产（Phase 1）

- 4 个 worker，按排序后补集 **round-robin** 切 4×1,278；每 worker 独立
  TSV / checkpoint / log / status；`nice -n 19`；单进程 Python；
  **未启动任何 lean**（本车道脚本无 lean 调用，快照内 0 个 `.olean`）。
- 允许 FAIL：FAIL 行照记并继续，只有基础设施错误才停。实测
  **0 基础设施错误、0 timeout、0 STOP**。
- 早窗护栏：前 200 叶 FAIL 6（3.0%）< 5%，未触发暂停；全程 FAIL 100/5,112。
- 每叶 wall（gen+verify+启动）：mean 13.30 s、P50 13.30、P95 13.32、
  max 14.03；单叶峰值 RSS 52.4 MiB（中位 52.1）。
- **总 leaf wall = 18.883 CPU·h**；lane 墙钟 20:18→01:46（5.47 h）——
  其中执行段 ~5.3 h，分 5 段（见 §6）。

## 4. 结果（Phase 2）

| scope | leaves | PASS | FAIL | fail rate | lb min (PASS) | lb P50 | lb max |
|---|---|---|---|---|---|---|---|
| **全部补集** | 5,112 | **5,012** | **100** | 1.96% | +3.858434247e−6 | +3.619626e−3 | +1.908012963e−2 |
| pilot (0,657) | 2 | 2 | 0 | 0 | +8.750860357e−4 | — | +2.822432042e−3 |
| 族 A | 100 | 0 | 100 | 100% | — | — | — |
| 旧叶（C-PASS 面，含 pilot） | 5,012 | 5,012 | 0 | 0 | min 同上 | P50 同上 | max 同上 |

- 余量分布：**516 叶 < 1e−3、3 叶 < 1e−5**（2078 = 3.858e−6、1607 = 6.287e−6、
  2933 = 6.789e−6）。旧的“C-rule 最小余量 +3.9e−6”在 Rule P 下复现为
  +3.858e−6（同一叶 2078 量级），无新薄叶族。
- FAIL 100 叶全部 **`oracle-reject`**：Rule P 生成的参数未通过 in-process
  内核复算（`checkPosTMHullP = False`），lb 保持负值
  min −3.5251708e−4、P50 −6.2599e−5、max −2.3721e−6。
  逐叶 lb 与 `guardcons-w1` 的 C-rule lb 最大差 5.0e−14 ⇒ **不是 Rule P
  实现问题，是这 100 叶本身 NEG（已知族 A）**。
- 合并校验：`PRESCAN_FULL.tsv` = 5,112 行、idx 唯一、排序、覆盖
  `fullbox.idx` 精确；0 missing / 0 extra / 0 bad row；PASS 全部 rc=0；
  重复行 0。per-worker：w1 1251/27、w2 1253/25、w3 1257/21、w4 1251/27
  （PASS/FAIL）。

### 4.1 预扫判定 ≠ 内核验收

PASS 只代表 emitter rc 0 + in-process kernel-replay oracle
`checkPosTMHullP = True`。下一步必须 **逐叶内核 `decide +kernel`**；
只有 `#print axioms` 才是验收语言。

## 5. 给内核补叶的现成输入

- `kernel_worklist_pass.idx`：**5,012** 个 PASS 叶（建议按此串行）。
- `kernel_worklist_fail.idx`：**100** 个族 A FAIL 叶（**不要进内核补叶波**；
  按 CALIB2 走切叶，或另立规则）。
- `PRESCAN_FULL.tsv`：每叶 `idx / rc / verdict / lb_num / lb_exp / lb_float /
  salv / sqrtCerts / pointCerts / invSlots / transSlots / gen_s / verify_s /
  wall_s / rss_kb`，可直接做 worklist 与成本表。
- **预计内核 wall：5,012 × 27–31 s = 37.6–43.2 h**（单 lean 串行；按 w2
  实测 27–31 s/叶）。这超出单夜窗口，编排者需分段排程；w2 的族 B
  1,400 叶完成前不得起编（全局 lean 槽位）。
- 若把族 B 1,400 也算进来：全盒预扫画像 = 1,400 + 5,012 = **6,412 / 6,512 PASS**；
  余 100 = 族 A。

## 6. 运行事实 / 基础设施

- 时间线（本车道观测）：
  1. 20:22–21:34（1,080 叶）→ harness 70 min 上限杀后台任务；
  2. 21:34–22:43（再 1,080）→ 杀；
  3. 22:45–23:50（再 1,080）→ 杀；
  4. 23:52–01:00（再 1,080）→ 杀；
  5. 01:02–01:46（余 792）→ 正常完成。
  每次杀只丢当前 1 叶；checkpoint（marker + TSV 已落行）恢复后
  **零重复、零缺行**（最终 merge 5,112 唯一可证）。这是 harness 后台
  任务寿命上限，不是脚本错误；orphan 自检在错误派生场景实测生效
  （01:02 一次误用 `&` 派生触发了 `ORPHAN_STOP`，未丢数据）。
- 资源：4 Python 进程、单叶 ~52 MB RSS、总输出 <50 MB；
  与 w2 的 lean 完全隔离（本车道未碰 `/tmp/lean_global_lock`、未杀进程）。
  w2 在 01:50 现场为 914/1,400 DONE（只作现状记录，非本车道指标）。
- 纪律：无 `axiom/sorry/admit/native_decide` 新增（本车道不产 Lean 源
  theorem）；无 `lake build`/`auto_gate`/地图/root；主仓 tracked 文件
  零改动（收线时 `git status` 干净；`pipeline/interval/tmexact.py` 的修复
  由编排者以 `2d9eb9cc` 落库，本车道只读使用）。

## 7. 保真与 caveat

1. **tmexact 版本**：本车道用 HEAD（`2d9eb9cc` 后）的 `tmexact.py`。
   `arctanINegP` 由 `neg` 修为 `ineg`，与 `CertTM.lean:6547-6550`
   （`J.neg` / `DInterval.neg = ⟨-hi,-lo⟩`，`Basic.lean:345`）一致。
   w2 的族 B 预扫用的是修复前副本；本车道对族 B 叶 4471 做了
   **逐位对照**（lb 数字串、指数、sqrt/point/inv/trans 计数全部相同），
   未见差异。若后续把两批统计合表，需注意这一版本差。
2. **rss 列名**：沿用模板的 `rss_kb` 列名，但 `/usr/bin/time -l` 在
   macOS 输出的是 **bytes**（与 w2 TSV 同口径）；本预扫 ~52 MB/叶，
   不是 52 GB。
3. **族 A 判定**：100 叶来自 `guardcons-w1` 的 ite-hull 计数
   （`ite_hull == 0`）且当时 `lb < 0`；本预扫证明它们在 Rule P 下仍
   NEG，且 lb 与 C-rule 相同。它们的关闭路线是切叶，不是 Rule P。
4. **未做**：不改主仓、不 commit/push、不产出内核 olean。

## 8. 交付文件（快照 `~/c17_backup/lane_snapshots/rulep-fullbox-prescan-w1/`）

| 文件 | 说明 |
|---|---|
| `fullbox.idx` | 5,112 补集索引（唯一/无交/并集全覆盖，见 meta） |
| `famA.idx` / `pilot.idx` | 100 族 A / 2 pilot（报告分组用） |
| `fullbox_meta.json` | 补集构造与六项校验、输入 sha |
| `PRESCAN_FULL.tsv` | **主 worklist**：5,112 行 × 15 列 |
| `PRESCAN_FAILS.tsv` | 100 FAIL：idx/worker/rc/reason/lb/log |
| `PRESCAN_w1..w4.tsv` | 每 worker 1,278 行原始 TSV（合并前） |
| `PRESCAN_SMOKE*.tsv` | 冒烟 4+4+1 叶证据 |
| `SUMMARY.md` / `summary.json` | 计数、余量、分组、成本、内核投影 |
| `kernel_worklist_pass.idx` | 5,012 PASS 叶 |
| `kernel_worklist_fail.idx` | 100 族 A FAIL 叶 |
| `STATUS.md` / `STATUS_w*.md` / `WAVE_DONE` | 实时状态与收线记录 |
| `scripts/` | 参数化 `prescan_worker.py`、`aggregate.py`、`merge_prescan.py`、`make_summary.py`、`make_manifest.py`、`build_fullbox_idx.py`、`run_wave.sh` |
| `b/` | 输入快照（cert / expr / familyB / tmexact / emitter / parse_expr / guardcons 计数）+ `SHA256SUM.txt` |
| `logs/` | worker stdout/err、aggregate 日志、worker 退出记录 |
| `prescan_logs_w1..4/` | **5,112 个逐叶原始日志**（FAIL 证据保留） |
| `prescan_done_w1..4/` | 5,112 个 checkpoint marker（verdict/rc/reason/时间） |
| `MANIFEST.sha256` / `LOGS_SHA256.txt` / `DONE_SHA256.txt` | 全量哈希清单（逐叶日志/尺寸在外层 manifest 汇总） |

> 预扫 verdict 不等于内核验收；任何“已关闭”的说法必须附内核
> `#print axioms` 输出（本车道不产出该输出）。
