# DELIVERY — famsplit-w1（TSKAJXY 族 A 100 叶最宽维二分 + Rule P @ 4096 预扫）

日期：2026-11-16。车道 `famsplit-w1`。基线 HEAD `a17b16dd`。
**纯 Python 车道：全程未启动 lean**（w2 的 lean 槽位未触碰）。主仓 tracked 零改动，
未 commit / 未 push。

## 0. 结论（TL;DR）

1. **100 父叶 → 200 子盒**：每父叶沿**最宽实数宽度维**做**一次精确 dyadic 二分**
   （中点归一化为奇数 mantissa）。逐父叶覆盖校验 100/100 全 true：
   两半非空、并集 = 父盒、交集 = 中点切片、端点 dyadic 归一化。
2. **Rule P @ rung 4096 预扫：200/200 PASS，0 FAIL**（含 in-process oracle）。
   lb min **+3.526061933e−3**（最薄 `1587:0`，`TskXLLIPLSAtan1PFamA1587H0`）、
   P50 **+5.06023137e−3**、max **+9.459744274e−3**。
3. **Rule C fallback：0 个**（无 FAIL 可回退）。Rule P verdict ≠ 内核验收；
   内核波仍需 `decide +kernel` + `#print axioms`。
4. 成本：200 半盒 × mean **13.09 s** = **0.728 CPU·h**；2 worker，墙钟 22 min 01 s
   （01:58:45 → 02:20:46）。峰值 RSS 26.3 MiB。
5. 内核投影（未实测，按 pilot 25.5–31 s/叶）：200 叶 ≈ **1.4–1.7 h 单 lean 串行**。

## 1. 方法（与工单 §2 逐条对应）

1. 父叶清单 = `rulep-fullbox-prescan-w1/kernel_worklist_fail.idx`（100 行，全部族 A）。
   父叶盒取自 `tskajxy-tm-w1/certs/full.cert.json` 的 `leaves[idx].box`。
2. 最宽维 `i*` = `argmax_j (hi_j − lo_j)`（实数宽度，Fraction 精确比较；并列取最小 i）。
   实测切维分布：dim 0/1/2/3/4/5 = 8/8/16/52/70/46。
3. 中点 `m = (lo_{i*} + hi_{i*}) / 2`（Fraction 精确），转 `(mantissa, exponent)` 时
   自动约分为**奇数 mantissa**（负指数）；字面量用 emitter 的 `box_from_literal` 格式
   `[⟨⟨m,e⟩, ⟨m,e⟩⟩, ...]`（6 个 `DInterval`）。
4. 子盒 0 = 父盒 `hi_{i*} := m`；子盒 1 = 父盒 `lo_{i*} := m`。
   校验（`SPLIT_CHECK.tsv`，100/100 全 true）：两半非空、并集 = 父盒、
   交集 = `{m} × ∏_{j≠i*} [lo_j, hi_j]`、端点 dyadic 且奇数 mantissa。
5. 每半盒：
   `emit_tm_params.py --rule P --rung 4096 --box '<literal>' --expr <Atan1Base>
   --tag 'A<idx>_<h>' --out ... --module ...`（**不带** `--no-verify`；
   oracle = `checkPosTMHullP = True`）。
6. 无 Rule P FAIL ⇒ 未触发 `--rule C --rung 2048 --no-verify` 探针。

## 2. 结果

| 量 | 值 |
|---|---|
| 父叶 | **100** |
| 子盒 | **200** |
| PASS | **200**（100 父叶 × 2 半全部 PASS） |
| FAIL | **0** |
| 最薄子叶 | `1587:0`（`TskXLLIPLSAtan1PFamA1587H0`）lb **+3.526061933e−3** |
| PASS lb P25/P50/P75 | +3.9217679e−3 / +5.06023137e−3 / +6.335463043e−3 |
| PASS lb max | +9.459744274e−3 |
| 每父叶 min(两半 lb) | min +3.526e−3 / median +3.921e−3 / max +8.161e−3 |
| 每父叶 min(两半 lb) − 父盒 lb | min **+3.617e−3** / median **+4.091e−3** / max +8.279e−3 |
| sqrtCerts / pointCerts / salv | 43 / 0 / 0（200 叶全同） |
| invSlots / transSlots | 165 / 143（200 叶全同） |
| wall / 半盒 | mean 13.091 s，median 13.096 s，max 13.12 s |
| 峰值 RSS | 26.3 MiB |
| Rule C fallback | **0** |

父盒基线（同一复刻口径，`PRESCAN_FULL.tsv`）：lb ∈ [−3.5251708e−4, −2.3721036e−6]，
median −6.273047e−5。⇒ 一次二分把全部 100 个负 lb 翻成正，最小增益 +3.617e−3。

## 3. 内核波接口

- `famsplit_worklist_pass.idx`：200 行，格式 **`parent:half:module`**（排序）。
- `FAMSPLIT_BOXES.json`：每子叶的 `box_literal`（直接喂 `--box`）+
  `box_dyadic`（6×(lo,hi) 的 (m,e)）+ `box_rat`（精确有理数）+ verdict/lb。
- `modules/`：200 个 Rule P 叶模块（`TskXLLIPLSAtan1PFamA<parent>H<half>.lean`），
  每个含 `checkPosTMHullP 4096 ... = true := by decide +kernel` + `_pos` + 两条
  `#print axioms`。**未编译**（本车道禁 lean）；内核波逐叶重放后才算验收。
- `FAMSPLIT.tsv`：200 行 × 25 列（`parent_idx half dim rc verdict lb_num lb_exp
  lb_float salv sqrtCerts pointCerts invSlots transSlots gen_s verify_s wall_s
  rss_kb rulec_rc rulec_lb_float rulec_wall_s reason box_literal module
  parent_wmax sub_wmax`）；module 列为裸模块名（文件在 `modules/`）。
- `FAMSPLIT_SUMMARY.md` / `summary.json`：计数、lb 分位、切维分布、成本。

## 4. 纪律核查

| 项 | 状态 |
|---|---|
| 启动 lean | **0 次**（全程仅 `python3 -I`；同刻 w2 的 lean 进程未被触碰） |
| 主仓 tracked | `git status --porcelain` = 0 行 |
| commit / push | 无 |
| 并发 | 2 worker（`nice -n 19`），每 worker 串行 1 个 Python 进程 |
| PPID orphan 自检 | worker 每叶检查 `os.getppid()==1`；launcher 每 60 s `ps` 检查 |
| 超时止损 | 3 h 上限（实际 22 min）；24 h 总止损未触发 |
| 输出体积 | 快照 8.9 MB（含 200 模块 2.3 MB、200 日志、输入副本） |
| 覆盖校验失败 | 0（任何失败会立停；`split_boxes.py` 逐父叶断言） |
| 伪造 PASS | 无；PASS 判据 = emitter rc 0 ∧ oracle 行 `checkPosTMHullP = True` |

## 5. 交付文件

`DELIVERY.md` / `Evidence.md` / `STATUS.md` / `FAMSPLIT.tsv` /
`famsplit_worklist_pass.idx` / `FAMSPLIT_BOXES.json` / `FAMSPLIT_SUMMARY.md` /
`summary.json` / `SUBLEAVES.json` / `SPLIT_CHECK.tsv` / `PARENT_BOXES.json` /
`modules/`（200）/ `famsplit_logs_w{1,2}/`（各 100）/ `famsplit_done_w{1,2}/` /
`FAMSPLIT_w{1,2}.tsv` / `b/`（输入与 pipeline 副本）/ `scripts/` / `logs/` /
`MANIFEST.sha256`。

复验命令（纯 Python）：
```
python3 -I scripts/verify_delivery.py ~/c17_backup/lane_snapshots/famsplit-w1
# => VERIFY OK: 200 subleaves (200 PASS / 0 FAIL); boxes, modules, worklist all consistent
```
