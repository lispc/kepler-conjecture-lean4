# DELIVERY.md — `c549-invguard-resplit-w1`（C549 G2：inv 守卫搜索重切）

日期：2026-11-30。**零 Lean、不发射证书、不改陈述、不判成本**（车道边界）。
工作区：本快照目录；主仓 **tracked 零改动**（收工 `git status --porcelain` 仅有 1 个**并发车道**的 untracked
`lean/Kepler/Text/TaylorSecond/NLI6/Cover6.lean`，非本车道；HEAD 随并发车道推进；
开工时仅有并发 docs 两条 `M`；`lean/scripts/qitnpeaemit` 的 `git diff` 为空；
仓库 `__pycache__` 为 ignored 且 mtime 未变；取证见 `logs/12_repo_status.log`）。
所有 Python 运行均以只读方式导入主仓（`-B` 禁用字节码写入），主仓只读。

## 0. 判词总表

| 任务 | 判词 | 关键数 |
|---|---|---|
| 1. 复现 v1 | **PASS（逐字节相同）** | 1,753/1,753 叶盒精确；upper 最大差 **0.0**；重跑 JSON SHA256 = `b5f8a42e…e3f0dcb` = 快照 v1 JSON |
| 2. 镜像 inv 守卫 + v1 审计 | **PASS（恰 3 叶，与 G1 同名逻辑一致）** | 坏叶 idx **80 / 506 / 1677**；均为 inv 的 **VBq（`Ib = round_out(VBq)`）通道**；其余 1,750 全过 |
| 3. 重切 | **PASS（未触 2,000 上限）** | 3 个坏叶 → 67/74/92 叶（+233），最终 **1,983 叶**；局部合成 vs 全量重跑 0 差异 |
| 4. 三检 + shard + diff | **PASS** | 体积比 **1.0**；内部重叠 **0**；中点树 **1,983/1,983** 可达（1,982 内部，最大深 **34**）；16 个 depth-4 shard 合计 1,983 |
| 5. 可发射性 | **PASS（全量）** | **1,983/1,983 emit_ok**；inv/sqrt/atn 域违规 **0**、区间 wf 违规 **0**；upper ∈ [−0.6891765446540008, −9.897009521588265e−05] |
| 6. 交付 | **完成** | 本目录；`SHA256SUMS`；`reproduce.sh`；0 symlink |

停止条件（复现失败 / 重切 >2,000 叶 / 发现第二处有效语义不一致）**均未触发**。
§9 记录一处**未触发**的镜像潜在域检查缺口（sqrt 严格正性），所有 1,753+1,983 叶均实测通过，不影响本表。

---

## 1. 输入、基线与环境（只读）

| 件 | 路径 | SHA256 / 说明 |
|---|---|---|
| v1 搜索脚本 | `SNAP/mv2-onebox-pilot-w1/work/search_c549.py` | `ac07c2d2…48d431`（`SNAP` = `~/c17_backup/lane_snapshots`） |
| v1 叶表 | `SNAP/mv2-onebox-pilot-w1/logs/c549_leaves.json` | `b5f8a42e…e3f0dcb`，1,753 叶 `{lo,hi,upper}` |
| Python 镜像 | `lean/scripts/qitnpeaemit/jet6_v2.py` | `62262563…c193de`（v1 脚本按硬编码路径直接 import 的仓库件；**mv2 快照本身不含镜像副本**） |
| 表达式 | `lean/scripts/qitnpeaemit/expr.py` | `ffb8d77f…321450`（`DIH1`、`F549 = DIH1 + 1·(−1.893)`） |
| G1 v1 三检 | `SNAP/c549-bridge-cover-recon-w1/logs/03_leaf_partition.log` | 1,753 partition：体积 1.0、0 重叠、1,753 全到达、深 34、16 shard `[1,75,81,95,96,99,101,106,106,113,116,119,138,150,171,186]` |
| G1 报告 | `SNAP/c549-bridge-cover-recon-w1/RECON.md` §2.7 / §4 R5 | 3 坏叶是**可发射性**问题；重切后叶数 ≥1,756，以重跑为准 |
| `audit_inv.py` 同名逻辑 | `SNAP/c549-precision-rightsize-w1/work/audit_inv.py` | 实际文件在 precision 车道（G1 `EVIDENCE.tsv:99` 引用同一结论）；本车道 1:1 复用其 spy 逻辑 |

口径：C549 = `dihatn_x x1..x6 − 1.893 < 0` on `[4, 3969/625]^6`；
叶测试 = M10（`upper = Jf.v.hi + sum2q + errq/2 < 0`）；
重切规则 = M19（最宽维 + 中点，`max(range(6), key=width)` 首个最大维）；
全部区间为 **2^-256 精确有理**（`round_out` 网格）。环境：Python 3.14.4 / arm64（`logs/00_env.log`）。

---

## 2. 任务 1 — 复现 v1（PASS，逐字节相同）

命令（快照脚本**未改一字**；它硬编码 import 仓库镜像并写 `/tmp/mv2-onebox-pilot-w1/logs/`）：

```
mkdir -p /tmp/mv2-onebox-pilot-w1/logs
PYTHONDONTWRITEBYTECODE=1 python3 -I work/search_c549_repro.py   # 172.3 s
python3 -I work/compare_v1.py
```

- 输出：`leaves: 1753  internal nodes: 1752  max depth: 34  unclosed: 0`
- 重跑 JSON 与 v1 快照 JSON **SHA256 相同**（`b5f8a42e…e3f0dcb`），即 1,753 个 `lo/hi` 字符串逐字节相同，
  `upper` 最大差 **0.0**（远小于允许的 1e-12）。证据：`logs/01_repro_search.log`、`logs/02_repro_compare.log`。

---

## 3. 任务 2 — 镜像 inv 守卫 + v1 审计（恰 3 叶）

### 3.1 修正（只改 `inv_box`，其余算子逐字不改）

lane 副本 `work/jet6_v2.py`（相对 `work/jet6_v2_orig.py`，统一 diff 见 `logs/03_patch.diff`）：

```python
def inv_box(I):
    if not (I.lo > 0 or I.hi < 0):
        raise AssertionError(
            ('invUnaryBox domain violated: need 0 < I.lo or I.hi < 0', I.lo, I.hi))
    iv = I.inv()
    ...
```

对应 Lean `Kepler.Text.TaylorSecond.InvSqrt.lean:37`
`noncomputable def invUnaryBox (I : QInterval) (h : 0 < I.lo ∨ I.hi < 0)`。
`j_inv` 对 **两个通道** 各调用一次 `invUnaryBox`（值通道 `J.v` 与膨胀通道 `VBqN J`，
`NLI6/Steps.lean:235/243`），所以 Python 侧对 `Ic` 与 `Ib = round_out(VB(A))` 的两次 `inv_box` 都必须过守卫。
跨零 ⇒ 抛 `AssertionError` ⇒ `eval_upper` 判 `inconcl` ⇒ 继续二分。**未改 stmt/其他 op**。

### 3.2 审计（`work/audit_v1.py`，三部分）

- **Part A（G1 `audit_inv.py` 同名 spy 逻辑）**：包住 `inv_box`、记录全部输入区间，
  `bad = not (lo > 0 or hi < 0)`。结果：**3/1,753 叶**坏，`[80, 506, 1677]`；其余 1,750 全过。
- **Part B（节点级全一元算子域扫描，未修改镜像）**：对每叶 DAG 的 `inv/sqrt/atn` 节点检查
  两个通道；坏叶仍恰为 80/506/1677，且**唯一违规项都是 `inv` 的 `VB` 通道**。
  sqrt（Lean 严格 `0 < I.lo` 与 `0 < V.lo`，两通道）与 atn（`−1 ≤ lo ∧ hi ≤ 1`，两通道）
  在 v1 全部 1,753 叶上 **0 违规**。
- **Part C（守卫后镜像）**：1,753 叶中恰 **3 叶 build 失败**（同一守卫），1,750 叶 build 成功且 `upper < 0`。
- v1 JSON 的 upper 与重算逐叶相同（0 个 float 不一致）。

3 个坏叶（idx = `c549_leaves.json` 列表 0 基下标，与 precision 车道 `i` 字段一致）：

| idx | v1 深 | 坏 inv 输入区间（float） | 宽度 |
|---:|---:|---|---:|
| 80 | 5 | [−5777.377961, 5906.018515] | 11,683.40 |
| 506 | 5 | [−5778.097912, 5906.738467] | 11,684.84 |
| 1677 | 4 | [−24684.248589, 24851.429362] | 49,535.68 |

机理：`arg = (−d4)/sqrt(4·x1·delta)` 的 inv 输入在 **值通道** 上恒正（真 sqrt 值 ≥ √2048 ≈ 45.25），
但 **膨胀通道** `VBq(sqrt)` 的二阶误差包络在宽盒上可达数千，跨零；Lean 的
`invUnaryBox (VBqN J) (dInvOK_vBN …)` 需要 `0 < VB.lo ∨ VB.hi < 0`，这 3 叶无法给出该 Or 证明
⇒ v1 的 `upper` 用了无效 inv 盒，**不可发射**，其 search 判定作废。精确有理端点见 `logs/inv_audit_v1.json`。

---

## 4. 任务 3 — 重切（1,983 叶，< 2,000 上限）

对 3 个坏叶所在分支，按**同一 M19 规则**（最宽维、精确有理中点 2^-256）继续 DFS 二分，
直到守卫后的叶测试通过（`build` 不抛域错误且 `upper < 0`）。深度帽 64 内无未闭叶。

- 局部重切（`work/probe_resplit.py`）：80 → **67** 叶（rel 深 5–7），506 → **74** 叶（6–7），
  1677 → **92** 叶（6–7）；合计替换 3 叶为 233 叶，净 +230；**最终 1,983 叶 < 2,000**。
- **全量守卫重跑**（`work/search_guard.py`，从根盒重新搜索，1,750 个好叶不动、3 个坏叶展开）：
  **1,983 叶 / 1,982 内部节点 / 最大深 34 / 0 未闭**，191.4 s。
- **交叉验证**（`work/check_v2.py`）：v1 好叶 + 3 个局部重切子树合成 v2，与全量重跑逐叶对比
  `missing=0 extra=0 upper_mismatch=0 depth_mismatch=0 path_mismatch=0`（1,983/1,983）。

叶数上限停止条件未触发（1,983 ≤ 2,000）；若按"新增叶"计也仅 +233。

---

## 5. 任务 4 — 最终叶表、三检、shard、v1→v2 diff

### 5.1 `c549_leaves_v2.json`

- 顶层 `{summary, leaves}`；每叶字段**恰为** `{idx, lo[6], hi[6], upper, depth, path}`。
- `idx` = 全量守卫搜索 DFS 顺序（0 基，先下后上）；`depth` = 从根盒的二分步数；
  `path` = `[[dim, side], …]`，`side 0 = 下半（hi[dim] = mid）`，`1 = 上半（lo[dim] = mid）`，按 M19 最宽维规则。
- `lo/hi` 为精确有理字符串；`upper` 为搜索侧 float（不参与 cover；cover 只需精确 `lo/hi`）。

### 5.2 三检（`logs/07_tree_checks.log`、`logs/tree_checks_v2.json`）

| 检查 | 结果 |
|---|---|
| 体积和 = 根体积（精确有理） | **True，ratio 1.0**（根 = `(3969/625−4)^6`） |
| 内部重叠（正体积交） | **0 对**（1,983 叶扫描） |
| 中点树全部叶可达 | **1,983/1,983**；1,982 内部节点；`path_ok=True`；0 error；最大深 **34** |
| 全部叶在根盒内 / 无零宽 | 是（构造保证 + 检查） |

### 5.3 16 个 depth-4 shard（dims x1,x2,x3,x4；bits = 各维下半/上半）

| bits | v1 count | v2 count | Δ |
|---|---:|---:|---:|
| 0000 | 81 | 147 | +66（v1 idx 80 所在 shard） |
| 0001 | 138 | 138 | 0 |
| 0010 | 171 | 171 | 0 |
| 0011 | 116 | 116 | 0 |
| 0100 | 95 | 168 | +73（v1 idx 506） |
| 0101 | 113 | 113 | 0 |
| 0110 | 150 | 150 | 0 |
| 0111 | 96 | 96 | 0 |
| 1000 | 119 | 119 | 0 |
| 1001 | 186 | 186 | 0 |
| 1010 | 106 | 106 | 0 |
| 1011 | 101 | 101 | 0 |
| 1100 | 106 | 106 | 0 |
| 1101 | 99 | 99 | 0 |
| 1110 | 1 | 92 | +91（v1 idx 1677 即该 shard 的单叶） |
| 1111 | 75 | 75 | 0 |
| **合计** | **1,753** | **1,983** | **+230** |

v1 的 16 个计数与 G1 `03_leaf_partition.log` 的 `[1,75,81,95,96,99,101,106,106,113,116,119,138,150,171,186]`
**多重集完全一致**（自重算，非抄录）。机器表：`logs/10_shards.tsv`。

### 5.4 v1 → v2 diff

- **保留 1,750 叶**（盒与 `upper` 逐字节不变）；
- **删除 3 叶**（80/506/1677；其 v1 `upper` 不可用，已由子树替换）；
- **新增 233 叶**（3 棵子树）。

| 坏叶 | v1 深 | 子树叶数 | 相对深度直方图 | upper 范围 |
|---:|---:|---:|---|---|
| 80 | 5 | 67 | {5:4, 6:49, 7:14} | [−0.49719524387774566, −0.004515994618243575] |
| 506 | 5 | 74 | {6:54, 7:20} | [−0.53121498145223933, −0.0031109194849435044] |
| 1677 | 4 | 92 | {6:36, 7:56} | [−0.59499077265777234, −0.0158897084688965] |

每棵子树的**完整叶列表**（v1 父 idx、v2 idx、绝对/相对深度、upper、path）见
`logs/09_bad_subtrees.tsv`（233 行 + 表头）；紧凑 diff 见 `logs/09_v1_v2_diff.log`。

注：v1 角叶（idx 1125，upper = −9.897009521588265e−05）保留，在 v2 中 idx **1264**（深 34）；
v2 的 `upper_min = −0.6891765446540008` 在 idx **988**（深 12）。最大深 34 不变（坏叶都在浅层，
子树最大绝对深度 5+7=12，远小于 34）。

---

## 6. 任务 5 — 可发射性审计（1,983/1,983）

`work/audit_v2.py` 对 v2 **每一叶**重建 DAG，并检查每个一元盒调用的两通道：

- `inv`：`0 < I.lo ∨ I.hi < 0`（`invUnaryBox`）；
- `sqrt`：`0 < I.lo` 且 `0 < V.lo`（`sqrtUnaryBox` 的 `hI/hV` 严格条件；`V` 为镜像算出的外盒）；
- `atn`：`−1 ≤ I.lo ∧ I.hi ≤ 1`（`atnUnaryBox` 的 `hR ≤ 1`，`R = max(|lo|,|hi|)`）；
- 所有节点 `v/g/e` 区间良构（`lo ≤ hi`）。

结果（`logs/08_audit_v2.log`、`logs/audit_v2_summary.json`、**`audit_v2.tsv`** 1,983 行）：

| 指标 | 值 |
|---|---|
| 叶数 / emit_ok | **1,983 / 1,983**（`all_emit_ok = true`） |
| build 失败 / `upper` 与 JSON 不一致 | **0 / 0** |
| inv、sqrt、atn 域违规 | **0、0、0** |
| 区间良构违规 | **0** |
| 一元 op 节点总数 | inv **3,966**（每叶 2：常数 inv(2) + inv(sqrt)）、sqrt **1,983**、atn **1,983** |
| upper | min **−0.6891765446540008**（idx 988）、max **−9.897009521588265e−05**（idx 1264） |
| slack（= −upper，正=裕量） | min **9.897009521588265e−05**、max **0.6891765446540008** |
| 深度分布 | 9:4, 10:319, 11:1187, 12:394, 13:31, 14:13, 15:6, 16:4, 17:7, 18–33 各 1, 34:2 |

`audit_v2.tsv` 列：`idx depth upper slack n_inv n_sqrt n_atn inv_bad sqrt_bad atn_bad wf_bad build_ok emit_ok`。
每行 `emit_ok=1` 即该叶的机器可发射证据（Lane 只到 search 侧；实际 Lean 发射/编译不在本车道）。

---

## 7. 交付物清单

| 文件 | 内容 |
|---|---|
| `DELIVERY.md` | 本文件 |
| `RESULT.tsv` | 机器可读总表：复现、patch、v1 审计、重切、diff、三检、16 shard、可发射性 |
| `c549_leaves_v2.json` | **最终叶表**：1,983 叶，`{idx,lo,hi,upper,depth,path}` + summary |
| `audit_v2.tsv` | 1,983 行逐叶全算子域审计（可发射性证据） |
| `logs/00_env.log` | Python/arch + 输入 SHA |
| `logs/01_repro_search.log` | v1 原样重跑（172.3 s） |
| `logs/02_repro_compare.log` | 逐叶对比 PASS（SHA 相同） |
| `logs/03_patch.diff` | `inv_box` 守卫统一 diff（唯一改动） |
| `logs/04_audit_v1.log` / `logs/inv_audit_v1.json` | v1 三部分审计（3 坏叶，精确区间） |
| `logs/05a_probe_80.log` / `logs/05b_probe_506_1677.log` | 局部重切探针 |
| `logs/06_full_guard_search.log` | 全量守卫搜索（1,983 叶，191.4 s） |
| `logs/07_tree_checks.log` / `logs/tree_checks_v2.json` | 三检 + 合成交叉验证 + diff + shard |
| `logs/08_audit_v2.log` / `logs/audit_v2_summary.json` | 可发射性审计汇总 |
| `logs/09_bad_subtrees.tsv` | 3 棵坏叶子树的全部 233 个新叶（父 idx/深度/upper/path） |
| `logs/09_v1_v2_diff.log` | 紧凑 v1→v2 diff |
| `logs/10_shards.tsv` | 16 个 depth-4 shard 的 v1/v2 计数 |
| `logs/11_finalize.log` | 最终产物生成 |
| `logs/12_repo_status.log` | 主仓状态（空）/HEAD/镜像 diff 空/仓库 pycache 未动 |
| `logs/13_reproduce_run.log` | `reproduce.sh` 端到端一次通过（rc=0，确定性 3 件 SHA 校验 MATCH） |
| `logs/14_sha_selfcheck.log` | 交付物 SHA256 全量自检（41/41 OK） |
| `work/*.py` | 复现/审计/重切/检查脚本 + 镜像副本（`jet6_v2.py` 已守卫，`jet6_v2_orig.py` 原样） |
| `SHA256SUMS` | 全交付物哈希 + 0 symlink 自检 |
| `reproduce.sh` | 一键重跑全部步骤 |

---

## 8. 复现

```bash
cd ~/c17_backup/lane_snapshots/c549-invguard-resplit-w1
bash reproduce.sh          # 约 10–14 min（视负载；本机首轮 v1 172 s + v1 审计 177 s + 守卫搜索 191 s + 审计 101 s + 其余；复跑 173 s/92 s）
```

`reproduce.sh` 依次：v1 原样重跑 → 逐叶对比 → v1 审计 → 3 叶探针 → 全量守卫搜索 →
三检/diff → v2 审计 → finalize；所有输出写入 `logs/` 与根目录。主仓只读，`/tmp` 仅用
`/tmp/mv2-onebox-pilot-w1/logs/`（v1 脚本硬编码路径）。

---

## 9. 停止条件、边界与遗留（如实标注）

- **停止条件全部未触发**：复现成功；1,983 ≤ 2,000；未发现影响叶表的第二处有效语义不一致。
- **快照差异（非语义）**：mv2 快照不含 `jet6_v2.py` 副本，原脚本按硬编码路径 import 仓库件
  （`62262563…c193de`，仓库单提交 `2cee63b7`，无本地改动）。本车道复制其字节到 `work/` 后只改 `inv_box`。
- **未触发的潜在域检查缺口（LATENT-NOTE，不判 stop）**：Python `sqrt_box` 只断言外盒**可靠性**
  （`V.lo² ≤ I.lo`、`I.hi ≤ V.hi²`），没有像 Lean `sqrtUnaryBox` 那样显式要求
  `0 < I.lo` 与 `0 < V.lo`（严格）；若出现 `V.lo = 0`，`IV.inv` 会抛 `ZeroDivisionError`（非
  `AssertionError`，搜索不会把它当 inconcl）。**本表未触发**：Part B 与 v2 审计对
  **所有 1,753 v1 叶和 1,983 v2 叶**的两个 sqrt 通道都实测 `I.lo > 0 ∧ V.lo > 0`（0 违规）。
  按工单"其余算子逐字不改"，未修此潜在项；若后续把 sqrt 前置条件也纳入搜索，建议同样加显式
  `I.lo > 0 and V.lo > 0` 守卫（并让 `eval_upper` 捕获 `ZeroDivisionError`）。
- **atn**：全部 1,983 叶两个通道均满足 `|·| ≤ 1`（0 违规）；kit `atnUnaryBox` 的 `r2/R2/R`
  参数与镜像一致（未发现问题）。
- **v1 的 3 个坏叶 `upper` 不可复用**：它们用了无效 inv 盒；本表已用子树替换。除此之外
  1,750 个保留叶的 `upper` 与 v1 逐字节相同。
- 本车道**不发射 Lean 证书、不改陈述、不判成本/带宽**；叶表是 search 侧最终产物，
  cover 树/装配必须使用本 `c549_leaves_v2.json`（G1 R5）。
- 与 G1 的关系：G1 `03_leaf_partition.log` 的 1,753 三检在 v2 上重现（1,983 版本，见 §5.2）；
  G1 `RECON.md` §4 R5 要求的"重切后叶数 ≥1,756、以重跑为准" 实测为 **1,983**。

## 10. 数字出处（只引用不抄）

- v1 复现/叶表：`logs/01_repro_search.log`、`logs/02_repro_compare.log`、`RESULT.tsv`。
- 3 坏叶与精确区间：`logs/inv_audit_v1.json`、`logs/04_audit_v1.log`。
- 1,983 叶/深度/upper：`logs/06_full_guard_search.log`、`c549_leaves_v2.json` summary。
- 三检/shard/diff：`logs/07_tree_checks.log`、`logs/tree_checks_v2.json`、
  `logs/10_shards.tsv`、`logs/09_v1_v2_diff.log`、`logs/09_bad_subtrees.tsv`。
- 可发射性：`audit_v2.tsv`、`logs/08_audit_v2.log`、`logs/audit_v2_summary.json`。
- 输入 SHA：`logs/00_env.log`；交付物 SHA + 0 symlink：`SHA256SUMS`。
