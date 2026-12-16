# DELIVERY — `qitnpea-leafdata-recon`（QITNPEA 309 叶数据侦察，零 Lean）

车道：`qitnpea-leafdata-recon`（`agent_beae62ee`）。日期：2026-11-28。
基线：主仓 HEAD `db5c1c38`（开工时，main clean）。**ERRATA**：收线时 HEAD 已前移为
`b2ad3209`（编排者的「Docs: dispatch Bernstein pre-cert 与 QITNPEA leaf-data recon 车道」文档
commit，非本车道产生）；本车道全程对主仓 tracked **零改动**（收线 `git status --short` 为空）。
工作目录：`/tmp/qitnpea-leafdata-recon/`；快照：`~/c17_backup/lane_snapshots/qitnpea-leafdata-recon/`。
工具链：Python 3.14.4（`python3 -I`）+ `bc -l`；**未运行任何 Lean/lake/HOL/OCaml 进程**。

---

## 0. 判词（先读这一段）

| 问题 | 判词 | 一句话证据 |
|---|---|---|
| 1. 309 叶 per-leaf 数据能否从现有产物**导出** | **`PARTIAL`** | case 13031 的 309 叶：**0/309**（任何 azure 日志/JSON/CSV/快照/仓库文件都没有逐叶盒）；但**同族 case 13037 的 248 叶有真实 HOL 全导出**（`fat1-terminal-export-w1/out/result_tree_2028.json`，495 节点，逐叶盒/通道/Taylor，已独立验收）。 |
| 2. 能否用 SAFE-CSE 复放器**确定性重建** | **`RECONSTRUCTIBLE`（声学正确叶集）/ `NOT-RECONSTRUCTIBLE`（原 309 叶集）** | 复放器确定性：两次全跑逐字节相同。全树重放 case 13031 = **312 pass / 311 glue**（不是 309/308）；原 309/308 是**原版 CSE 污染搜索**的产物（见 §2.3 硬证据），任何正确求值都不能复现它；本车道的 legacy-CSE 复现也不复现它（0 pass / max_depth）。 |
| 3. 最小 per-leaf JSON schema | **已定义并验证** | `qitnpea-leaf-v1`（`out/leaf_schema.json`）；312/312 + 248/248 通过 schema 校验；emitter v2 **原样接受** 2 个样例（`--limit 20` 干跑 RC=0）。 |
| 4. 309 叶成本 | **数据侧 ~2.5 min；Lean 侧 ≈38.5 h（312 叶，单车道串行）`[EST]`** | 数据侧实测：全树 replay 38.8 s / 36 MB；312 叶 kit 扫描 + 修叶 41–95 s。Lean 侧按 emitter v2 实测 444 s/叶、9.55 GB 峰值外推。 |
| 5. 验证 | **PASS** | 首叶与已验收 `first_pass_leaf.json` **19/19 字段逐位相同**；5 个抽样叶「路径→盒」独立重算 + 新鲜进程复判 pass + 开关 CSE 逐位一致；312 盒���两内点不交且**精确分割根盒**；确定性复跑逐字节相同。 |

**最重要的新发现（超出本卡原问题）**：原 azure/HOL 运行的**非形式（informal）f/df 通道被
`find_and_replace_all` 的 CSE 级联改指污染**——这一条此前是 `UNRESOLVED`
（`qitnpea-safe-cse-leaf-w1` DELIVERY §3、`nli-campaign` §10.3.2）。本车道用
**独立 80 位 Decimal 实现**（直接转写 azure stdout 打印的 f1 表达式 + `sphere.hl` 定义）
在 4 个真实导出叶上裁定：

- 真值（Decimal）：`f1 = −0.0804156282`，`∂1f1 = −1.634e−5`；
- 原版导出：`f = −0.0860724443`，`∂1f1 = −2.0226e−2`（**差 0.0057 与 3 个数量级**）；
- 本车道 SAFE-CSE 复放：`f = −0.0804156307`，`∂1f1 = −1.634e−5`（**与真值 1e−8 内一致**）。

⇒ 原 309/308（及 13037 的 248/247）是**被污染搜索**的叶数，不是原算法的"正确叶数"；
`309` 不应再作为 Lean 侧的目标或验收口径。

---

## 1. 问题 1：现有持久化产物里有没有 309 叶的 per-leaf 盒/路径

逐项候选（全部实测打开检查，非推测）：

| # | 产物 | 字段 | 覆盖叶数 | 判定 |
|---|---|---|---|---|
| 1 | `reference/flyspeck/azure/results/urban/out/1/13000/2/13049/stdout`（azure 原 stdout） | `pass/mono/glue` 计数、`Time`、`Hash`、定理陈述；`Constructing a solution certificate... 1 2 3 ...` 是**百分比进度**，不是节点 | 0（无任何逐叶盒/路径） | 无 |
| 2 | `reference/flyspeck/azure/results/ineqs/ineqs*.txt`、`hashes*.txt` | 输入盒 + 定理 hash | 0 | 无 |
| 3 | `reference/flyspeck/text_formalization/nonlinear/prep.hl`/`break_case_log.hl`/`ineqdata3q1h.hl` | prep 切分结构、C++ informal 侧 cell 数（818/1422/1936/3536，非证书搜索） | 0 | 无（且是另一个引擎） |
| 4 | `~/c17_backup/lane_snapshots/qitnpea-hol-replay-w1/out/case_13031*.cert.json` | bb_arb 自有方法 19,234/15,535/14,676 叶证书 | 0（**不是** HOL 309 叶；D2 叶模型 DIFFERS） | 不可用作 HOL 叶 |
| 5 | `qitnpea-safe-cse-leaf-w1/out/first_pass_leaf.json` | 1 叶全通道 + 盒 + 路径（SAFE-CSE 重建） | **1** | 单叶模板 |
| 6 | `qitnpea-emitter-v2-w1/{out,src/data}/first_pass_leaf.json`、`lean/scripts/qitnpeaemit/data/first_pass_leaf.json` | 同 #5（SHA256 `94dfe2b2…` 三处逐字节相同） | **1** | 单叶模板 |
| 7 | `qitnpea-hol2-lean-leaf-w1/out/jet6_report.json` | 首叶 kit 通道/`hol_upper_ref`（= #5 的值，非真 HOL） | **1** | 单叶 |
| **8** | **`fat1-terminal-export-w1/out/result_tree_2028.json`（7.73 MB）+ `hol_events.jsonl`（6.77 MB）+ `RESULT_TREE_2028.tsv`/`TERMINALS_2028.tsv`** | **真实 instrumented HOL 运行导出的全树：495 节点 = 248 pass + 247 glue，逐节点 `domain{lo,hi,y,w}`（精确 base-200 ifloat）、`path`、`depth`、`axis_zero_based`、`split`、叶 `f/df/ddf/second_error/upper/lower`** | **248（case 13037 = `prep-QITNPEA1 1 2 ... split(3/4),2`）** | **可导出**（本车道已转成 schema，见 §3） |
| 9 | `reference/flyspeck/formal_ineqs/**`（verifier 源码） | 只含算法，不含 case 数据 | 0 | 无 |

**结论**：
- **case 13031 的 309 叶：没有任何持久化 per-leaf 数据，0/309。**
- 同族 **case 13037 的 248 叶有真实 HOL 逐叶数据**（#8），与 urban #13037 的
  248/247 及定理 hash `8bce332b…` 吻合（该车道自行验收：248/248 `second_error/upper/lower`
  精确复算一致）。这是唯一"真实 HOL 导出"的 per-leaf 资产。
- 所有"1 叶"资产（#5–#7）都是同一枚 SAFE-CSE **重建**首叶（非原证书成员）。

---

## 2. 问题 2：确定性重建可行性

### 2.1 复放器是否确定

是。`src/` 是 `qitnpea-safe-cse-leaf-w1/src/` 的逐字节副本（SHA256 见 `SHA256SUMS`）；
底层 `f200.py` 是 HOL `informal_nat/float/interval/atn/matan` 的**整数（base-200）镜像**，
无浮点状态；`taylor._POLY_CACHE` 每次装配前清空；DFS 用显式栈，顺序固定。
实测：`out/tree_13031_single` 与 `out/tree_13031_single_rerun` 两次全跑：

- `tree.json`（剔除 timing/cost 字段）SHA256 相同 `298582b2…`；
- 312 个叶文件逐字节相同（0 diff）；
- `leaves_index.json` 完全相同。

### 2.2 需要哪些输入、入口与命令

| 输入 | 值/来源 | 是否必需 |
|---|---|---|
| 根盒 | 定理陈述的 x 空间边界项在 pp=6 的区间求值（`leaf_reconstruction.eval_bounds`）；或真实导出树的 `root.domain` | 必需 |
| 分裂规则 | 最宽轴（`find_max` 严格 `>`、取首个最大）、中心二分（`mk_m_center_domain` 的 `add_float_hi`+`inv2`）、先 L 后 R | 必需 |
| pp / 深度 | `pp=6`（搜索全程固定；`find_p 1..6` 只属形式重验证阶段）、`max_depth=200`、`mono_depth=0` | 必需 |
| disjunct 顺序 | `f1` 先、`f2` 后；`f1` pass 即停（惰性不求 `lower`/`f2`） | 必需 |
| case 表 | 8 个 case 的根盒（prep 切分）；本车道只需 13031（无 facet） | 按 case |
| `f1/f2` 项 | `src/expr.py` 的 `E.F1/E.F2`（x 空间，逐字对齐 azure 打印式，§2.3 已验证） | 必需 |
| 常数 | `hminus ∈ [1.23175442209030439, 1.23175442209030439006]`、`pi` 1..18 位表 | 必需 |
| eps=1e-10 | 只在形式重验证阶段用；进 JSON 作 parity 记账 | 记账 |

入口（本车道新增，复用 `src/` 未改一行）：

```bash
cd /tmp/qitnpea-leafdata-recon
python3 -I scripts/tree_replay.py --case 13031 --out out/tree_13031_single
# 从真实 HOL 导出根盘重放（case 13037 对账用）
python3 -I scripts/tree_replay.py --case 13037 --from-export <result_tree_2028.json> --out out/tree_13037_safe
# CSE 消融（legacy = 原版逐位、已知不 sound）
python3 -I scripts/tree_replay.py --case 13031 --cse-mode legacy --out out/tree_13031_legacy
```

产物：`tree.json`（617 节点全记录）、`leaves/leaf_NNNN.json`（qitnpea-leaf-v1）、
`leaves_index.json`、`replay_summary.json`。

### 2.3 全树重放结果与 309 的硬判定

**case 13031（本车道，SAFE-CSE，pp=6，全树）**：

| 指标 | 值 |
|---|---|
| 节点 | 617（= 312 pass + 311 glue，完整二叉树） |
| 叶数 | **312**（f1 pass 311 + f2 pass 1） |
| 深度分布 | 6:10, 7:44, 8:68, 9:76, 10:72, 11:25, 12:11, 13:6 |
| 覆盖 | 叶盒两两内点不交，且体积和**精确**等于根盒体积（有理数逐位相等） |
| 首叶 | node 13 / depth 12 / 全左脊 / f1 / `upper = −61279551481/8000000000000` |
| 成本 | wall 38.78 s，CPU 38.61 s，峰值 RSS 36.4 MB |
| 原 azure | **309 pass / 308 glue** |

**Δ = +3 叶 / +3 glue**。这不是实现噪声，而是**原运行数据被污染**：

1. 用 `--from-export` 把 case 13037 的真实 HOL 根盒喂给同一复放器，得到 529 节点 /
   265 叶（原 495 / 248，Δ+17）。**495/495 个原树路径在重放树中都存在，且
   `lo/hi/y/w` 四组 ifloat、glue 轴、split 点全部逐位相同（0 mismatch）**；
   只有 17 个格子的判定不同（原 pass / 重放 split）。
2. 对 231 个"双方都是 pass"的叶比较通道：**f / df / upper 全部不同**（231/231）。
3. 用**独立 80 位 Decimal**（`scripts/eval_f1_hp.py`，逐字转写 azure stdout 的 f1 与
   `sphere.hl` 的 `delta_x/rho_x/delta_x4/dihatn_x/gchi/mm1/mm2`）在 4 个真实导出叶中心点求值：

| 叶 | Decimal f1（真值） | 原版导出 f | 本车道复放 f |
|---|---|---|---|
| 13037 `LLLLLLLLL` | −0.080415628177 | −0.0860724443 | −0.0804156307 |
| 13037 `RRRRRRR` | −0.169845117643 | −0.1865505012 | −0.1698451201 |
| 13037 `LLLRLLRRL` | −0.103890717500 | −0.1096148748 | −0.1038907196 |
| 13037 `RLRRLRL` | −0.137519626269 | −0.1478872113 | −0.1375196291 |

   梯度同判：真值 `∂1f1 = −1.634e−5`，原版导出 `−2.0226e−2`（差 3 个数量级），
   复放 `−1.634e−5`。
4. 另一方向：`--cse-mode legacy`（原版 CSE 逐位复刻）在**根格**就不可判，走到
   `max_depth=200`（199 glue / 0 pass）——它把原版 bug 施加在本车道的项形上，
   污染比原运行更重，**也不能复现 309**。

**判词**：原 309 叶依赖被污染的 `f/df` 值（CSE 级联改指），不是任何正确求值的搜索树；
原版工具链之外的任何重放都无法重建它。**309 叶集 = NOT-RECONSTRUCTIBLE**；
**sound 覆盖 = RECONSTRUCTIBLE（312 叶，确定性、精确分割、可审计）**。

> 该结论同时**关闭**了 `nli-campaign` §10.3.2 / §10.4 与 safe-cse DELIVERY §3 的
> UNRESOLVED："真实 azure 项形是否触发 legacy 怪癖" = **是，已触发，且量级为
> f 偏 0.006–0.010、∂1f1 偏 0.02**。原 HOL 正式（kernel）阶段为何仍能通过不属本卡
> （见 §6 未覆盖）；本卡只钉死"非形式搜索数据被污染"这一机器事实。

### 2.4 与首叶 `first_pass_leaf.json` 的逐字段对账

`scripts/cmp_first_leaf.py`：**19/19 检查全等，0 diff**（`out/cmp_first_leaf.json`）：
`node_id=13`、`depth=12`、12 步路径 (axis,side) 逐项、`pass_disjunct=0`、
`box.{lo,hi,y,w}` 的 6×4 个 `rat` 字符串与 `ifloat` 三元组、以及 pass 通道的
`upper/lower/error/f/df/ddf` 全部逐位相同。

---

## 3. 问题 3：最小 per-leaf schema（emitter v2 消费面）

**事实**：`jet6_v2.load_leaf()` 只读 `leaf['box'][k][i]['rat']`（`k∈{lo,hi,y,w}`，6 个
精确有理数字符串）。其余字段是审计/复放溯源，本车道定为**合同必需**（无自由变量、
端点精确有理、带 replay 溯源）。

```json
{
  "schema": "qitnpea-leaf-v1",
  "case": "13031",
  "leaf_index": 1,                  // 1-based DFS 叶序
  "global_node_id": 13,             // 1-based 前序节点号
  "depth": 12,
  "path": [{"axis": 2, "side": "L"}, ...],   // 12 项
  "path_str": "LLLLLLLLLLLL",
  "pass_disjunct": 0,               // 0=f1, 1=f2（现 emitter 只支持 0）
  "box": {
    "lo": [{"rat": "155203377339/25600000000", "ifloat": [false,1942040264105,45], "approx": 6.068875825328125}, ...×6],
    "hi": [...×6], "y": [...×6], "w": [...×6]
  },
  "upper": "-61279551481/8000000000000",
  "error": "357337694077/6400000000000",
  "channels_on": [ {upper,error,lower,f,df,ddf}, {…f2…} ],
  "counts": {"pass":312,"glue":311,"f1_pass":311,"f2_pass":1},
  "root": {"source": "analytic_eval_bounds", "pp": 6},
  "search": {"pp":6,"max_depth":200,"eps":1e-10,"find_p_range":[1,6],
             "split":"widest-axis center bisection (find_max strict >, first max)",
             "disjunct_order":["f1","f2"],"mono_depth":0,
             "replay":"qitnpea-leafdata-recon/scripts/tree_replay.py"}
}
```

- 机器可读规格：`out/leaf_schema.json`；样例：`out/schema_samples/leaf_0001_first.json`
  （首叶）、`leaf_0156.json`、`leaf_0312_last.json`、`leaf_0256_f2.json`（唯一 f2 叶）。
- **自动生成 309（实为 312）个文件**：`tree_replay.py` 一次全树 DFS 即写出
  `out/tree_13031_single/leaves/leaf_0001..0312.json` + `leaves_index.json`（无人工步骤）。
- 校验：`scripts/validate_leaf_schema.py` → 312/312 通过（`ifloat == rat`、`lo≤y≤hi`、
  `w == max(y−lo,hi−y)`、`len(path)==depth`）；248/248 真实导出叶（转 schema 后）同样通过。
- emitter 干跑：把 `leaf_0001_first`/`leaf_0312_last` 放进
  `emitter_probe/data/first_pass_leaf.json`（emitter 的 `/tmp` 副本）后
  `python3 -I emit_leaf_v2.py --limit 20 --out …` 均 RC=0（各 6,727 行）；输出
  `out/emit_dry_leaf_0001_first.lean`、`out/emit_dry_leaf_0312_last.lean`。
- **缺口（必须由下一张卡处理）**：① `leaf_0256` 走 f2，现 emitter 只有 f1 发射路径；
  ② 现 emitter 定理名/文件名为 `case13031_n13_pass_v2` 硬编码。

**真实导出侧**：`scripts/convert_export_tree.py` 把 case 13037 的真实 HOL 树无损转成同一
schema（`out/tree_13037_export/leaves/leaf_0001..0248.json`，248/248 通过校验，
0 个 f2 叶）。这就是"从现有产物导出 per-leaf 数据"的可运行样例。

---

## 4. 问题 4：成本、风险、不可重建时的最便宜补齐路径

### 4.1 实测（本机，零 Lean）

| 步骤 | 实测 |
|---|---|
| 全树重放 13031（617 节点，单 CSE 求值） | **38.78 s** wall / 38.61 s CPU / **36.4 MB** RSS |
| 全树重放 13037（从导出根，529 节点） | 34.98 s / 51.7 MB |
| legacy-CSE 消融（199 节点即 max_depth） | 0.57 s |
| 叶 schema 校验（312 文件） | < 1 s |
| kit 语义 slack 扫描 312 叶 | **94.5 s** / 21.2 MB |
| kit 语义 slack 扫描 248 真实导出叶 | 73.2 s / 20.4 MB |
| 33 个 kit 不可闭叶的修复分裂（≤4 层） | 41.3 s / 24.5 MB |

### 4.2 `[EST]` 外推

- **数据侧全 8 case** `[EST]`：8 × ~40 s ≈ 5.5 min（每 case 495–617 节点量级）+ kit 扫描
  8 × ~90 s ≈ 12 min ⇒ **< 20 min，单进程**。
- **Lean 侧（真正瓶颈）**：emitter v2 实测 **444 s/叶、峰值 9.55 GB、10.94 MB 源/叶**
  （416 节点，4 模块）。
  - 312 叶：**≈ 38.5 h 单车道串行**；按 AGENTS §4「同时 ≤3 Lean」= **≈ 12.8 h**；
    源 ≈ **3.4 GB**；模模块 ≈ 1,248 个。
  - 若用"kit 可闭"叶集（见 §5.4 实测 377 叶）：**≈ 46.5 h 串行 / ≈ 15.5 h@3**，源 ≈ 4.1 GB。
  - 对比 HOL 原 case：`Time 1003.303690 s` ⇒ Lean 侧 312 叶 ≈ **138×**（D5 OVER-BAND），
    这是**结构性**（LCF 不落 proof object vs DTT 逐字面量），必须单列 `STRUCTURAL-DIFF`
    并给可实现下界，不能当普通 parity 数字。

### 4.3 若坚持要"原 309 叶"的最便宜补齐路径

按实测成本排序：

1. **重跑一次真实 instrumented HOL（推荐，最便宜且权威）**：`fat1-terminal-export-w1`
   已有可用的 OCaml/camlp5 插桩导出链（`instrument/`、`REPLAY.sh`），单个 case 实测
   **386.6 s wall**（248 叶，含完整导出与独立验收），且定理 hash 与 urban 一致。
   把 `find_and_replace_all` 换成 SAFE-CSE（或关 CSE）后对 case 13031 重跑一次 ⇒
   得到**原算法 + 正确求值**的唯一权威树（预期 312 叶，本车道 Python 复放已给出预测），
   再用 `convert_export_tree.py` 转 schema。成本 ≈ 1 个 HOL 进程 10–20 min + 本车道
   脚本，**但需要用户明批动 HOL 工具链**（本卡零 Lean 也零 HOL）。
2. 保持现有 Python 复放（已交付 312 叶）：**0 额外成本**，但叶集是"正确求值的搜索树"，
   不是原证书成员。
3. 从 azure 侧重跑并导出盒：需要 azure/HOL 环境与 8 case 批量，成本远高于 #1，不建议。

**不建议**：试图用 legacy-CSE 复刻原树（实测在根格即 max_depth，不可行）。

---

## 5. 问题 5：验证证据（全部机器可复跑）

### 5.1 首叶逐字段对账

`out/cmp_first_leaf.json`：**19/19 全等**（见 §2.4）。

### 5.2 抽样叶（5 个）独立检查

`scripts/check_leaves.py`（`out/leaf_checks_13031.json`），抽 leaf 1/100/156/250/312：

| 检查 | 结果 |
|---|---|
| 路径→盒独立重算（standalone split，不经 tree_replay） | 5/5 全等（`rat` 与 ifloat） |
| 新鲜进程复判 | 5/5 `('pass', 0)`，`upper < 0` |
| SAFE-CSE on vs CSE off 全通道 | 5/5 逐位一致 |
| 记录的 `upper` 与重算 | 5/5 相同 |

### 5.3 全叶集形状/覆盖

- 312 个叶盒全部在根盒内；**任意两叶内点不交**（48,516 对全查，0 违例）；
- 体积和 == 根盒体积（精确有理数相等）⇒ 精确分割；
- `is_full_binary_tree`：pass = glue + 1。

### 5.4 kit 可闭性（emitter v2 现实消费面，实测）

用冻结 kit（`jet6_v2`，2^-256 roundOut）对 312 叶做 slack 检查：

| 结果 | 叶数 | 说明 |
|---|---|---|
| PASS（slack > 0，最小 +5.52e−5） | **279** | 可直接发射 |
| NOTPASS（slack ≤ 0，最差 −1.00e−2） | **27** | kit 的误差项比 informal 搜索更松（同盒 `errq/2` 大 ~5.8e−3），需再分裂 |
| ERROR（`atn |t| > 1` 断言） | **6** | kit 的 `atn_box` 只覆盖 `|t| ≤ 1`，这些叶的 atan 自变量到 1.06 |

修复实测（`scripts/kit_repair_split.py`，`out/kit_repair_13031.json`）：27 个 NOTPASS
**各分裂 1 次即 2/2 PASS**；6 个 atn-ERROR 需 2–4 层，仍有 **13 个子叶卡在 `|t|>1`**。
合计 kit 可闭叶集 = **364 PASS + 13 blocked = 377 叶**（不保证最小）。
→ 下一张卡的两条最小修法：① kit 的 `atn` 加 `atan(t)=π/2−atan(1/t)`（`|t|>1` 分支）；
② 或用 HOL 的 `eval_m_taylor_error` 精确三角和替换 kit 的 `errq` 以消除 27 个 NOTPASS。

### 5.5 真实导出对账（13037）

`out/cmp_13037_safe.json` + §2.3：495/495 路径、0 盒/轴/分割点差、17 判定差、
231/231 通道不同（污染）。这既证明**盒生成部分逐位忠实**，又证明**通道被污染**。

### 5.6 真实导出叶（248）的 kit 可闭性

`out/kit_slack_scan_13037_export.json`：PASS **214** / NOTPASS **22** / atn-ERROR **12**。
即：原树里有 34 个叶在当前 kit 下不可直接发射（其中 22 个是"污染 pass"，12 个是 atn 域外）。

---

## 6. 已覆盖 / 未覆盖 / 边界

**已覆盖**：产物普查（9 类）；全树确定性重放（13031 ×2 次 + 13037 从真实根）；
与已验收首叶 19/19 对账；5 叶抽样独立复算；312 叶覆盖/分割/不交；真实 HOL 495 节点
盒级逐位对账；污染裁定（80 位独立求值 ×4 叶 + 梯度）；schema + 312/248 校验 + emitter
干跑；kit 可闭性 312 + 248 两份扫描 + 33 叶修叶实测；成本实测与 `[EST]` 外推。

**未覆盖**：
- 原 HOL **正式（kernel）验证阶段**为何能在被污染的非形式树上通过（`m_p_verify_disj_raw0`
  用的是另一套 `mk_funs` 形式求值器；该求值器精度与 kit 的关系未测）。本卡只判非形式侧。
- 其余 7 个 case 的根盒/树（本卡只跑 13031 + 13037；命令与 schema 对 8 case 通用）。
- 原 309 叶的逐叶盒（不存在；只能由 §4.3 #1 重跑得到）。
- 13 个 atn 域外子叶的闭合（需 kit 扩展，属下一张卡）。
- Lean 侧任何编译/公理输出（零 Lean）。

**边界**：不判原命题、不判 HOL 路线、不判 case 闭合；312 叶是"正确求值的搜索树"，
不是原证书成员，也不预支 case/bank/债。`309` 与 `312` 的差已被归因为原运行数据污染，
但"原正式阶段仍通过"这一现象仍需另卡解释（见未覆盖第 1 条）。

---

## 7. 交付物清单（快照根）

`DELIVERY.md`（本文件）/ `Evidence.md` / `SHA256SUMS` /
`scripts/`（`tree_replay.py`、`cmp_export.py`、`cmp_first_leaf.py`、`check_leaves.py`、
`validate_leaf_schema.py`、`kit_repair_split.py`、`convert_export_tree.py`、
`eval_f1_hp.py`、`eval_f1_bc.bc`）/
`src/`（safe-cse 复放器逐字节副本 8 件）/ `emitter_probe/`（emitter v2 的 `/tmp` 只读副本 +
`kit_slack.py`、`scan_kit_slack.py`）/ `out/`（312 叶数据、13037 导出 248 叶、扫描结果、
schema、样例、干跑 Lean 片段、对账 JSON）/ `logs/`（每次运行 stdout/时间/RSS）。

## 8. 下一步最小工单（建议，不自动开工）

1. **`qitnpea-cse-fix-hol-export-w1`（零 Lean，需用户明批动 HOL 工具链）**：用
   `fat1-terminal-export-w1/instrument/` 的插桩链，把 `find_and_replace_all` 换成
   SAFE-CSE，重跑 case 13031 并导出全树 → `convert_export_tree.py` → 得到权威 312 叶
   数据集；顺带用 13037 复验（预期 265 叶）。预算：单 case ~7 min（实测 386.6 s）。
2. **`qitnpea-kit-atn-error-w1`（零 Lean）**：kit 的 `atn` 加 `|t|>1` 分支
   （`atan(t)=±π/2−atan(1/t)`），复扫 312 叶，目标 ERROR 6→0、377→更少。
3. **`qitnpea-emitter-f2-w1`（小）**：emitter v2 加 f2 发射路径（1 叶）与参数化叶名。
4. 之后才谈量产：按 §4.2，312–377 叶 × 444 s ≈ 13–16 h@3 lanes，须先给 PARITY CARD
   的 `STRUCTURAL-DIFF` 下界与用户明批。
