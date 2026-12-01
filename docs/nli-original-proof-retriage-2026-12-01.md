# NLI 454 债务 ↔ Flyspeck 原版证明方法 retriage（2026-12-01）

> 新增文件，不改既有文件。机读全量表：[`nli-original-proof-retriage-2026-12-01.tsv`](nli-original-proof-retriage-2026-12-01.tsv)。
> 生成器：[`scripts/nli_original_proof_retriage.py`](../scripts/nli_original_proof_retriage.py)。
> 实时债务数字仍以 [`priority-queue.md`](priority-queue.md) 文件头为准；本文件是生成时快照，不替任何 Lean 改动做落库/验收断言。

## 0. 范围与快照 caveat

- 用户点名范围：**454 open 债务**。生成时 HEAD = `55342a0bb`；工作树已含**非本报告产生**的未提交改动：
  - `lean/Kepler/Nli/Assembly/Nli.lean`：`nliLp_{4821120729,8631418063,8346775862}` 由 `:= sorry` 改为 `exact nliT11_*` 真证桥；
  - `docs/priority-queue.md` / `scripts/nli_debt_atlas.py`：对应半同步 re-pin。
- 因此本表把原 454 范围全覆盖为：**450 open + 4 closed_in_scope**。4 条 closed_in_scope =
  `nliRestFHBVYXZa`（`52002892` 已落库）+ 上述 3 条 LP 同 id 桥（生成时仅观察到工作树真证，未由本报告编译/验收）。
- 若那 3 条 LP 桥被回退，重跑生成器会把它们重新标回 open，总行数仍保持 454。
- 生成时 `python3 scripts/nli_debt_atlas.py --check` 失败于外部半同步残留（`open 子债 408 != 411` 的硬编码刹车）；按「只加文件」约束未修。本报告生成器不依赖该刹车，自检见 §5。

## 1. 判定规则（证明方法，不是消费关系）

数据源：

- 范围/族：`scripts/nli_debt_atlas.py` 的 split_map 口径 + 两个 Assembly NLI 源文件直扫（容忍闭件漂移）。
- 原版登记：`reference/flyspeck/text_formalization/nonlinear/ineq.hl`、`main_estimate_ineq.hl`、`ineqdata3q1h.hl`。
- 原版区间证明对象：`reference/flyspeck/text_formalization/nonlinear/prep.hl`（`prep-*`，含 split/Branching）。
- 六分量重构：`reference/flyspeck/text_formalization/nonlinear/mk_all_ineq.hl:90-99,216-236`。
- Kc 行专属装配：`reference/flyspeck/text_formalization/tame/ssreflect/KCBLRQC.vhl:637-746,748-878`。
- sharp 精确件：`reference/flyspeck/azure/flyspeck-nat/sharp_theorems.hl:102-231`、`sharp_ineqs.hl:266-389`。
- `formal_lp/hypermap/ineqs/lp_body_ineqs_data.hl` 与 `formal_lp/glpk/body.mod` 只用于判定 **LP 消费关系**；它们不把对应非线性不等式变成「LP 证书证明」。

方法词表：

- `INTERVAL` / `INTERVAL_BRANCH`：原版证明对象在 `prep.hl`（后者带 split/Branching），属区间算术/Taylor 分支定界。
- `SHARP_EXACT_PLUS_INTERVAL`：有 `Sharp` tag；原版含 `sharp_theorems.hl` 的精确 `prove` 等式 + `sharp_ineqs.hl` 的小区间案例。
- `LP_DATA_ARITH`：Kc `get_b_tame_ineq` 行；原版不是单一机器 ineq id，而是 `ineq_table`（anglesum/azim/tau 界）+ `lp_main_estimate` 的精确算术装配。
- `INTERVAL_REGISTRY`：`*Ids` 注册表影子；底层仍是 `lp_ineqs` / `kcblrqc_ineq_def` 的区间记录。

## 2. 头条结论

**这 454 条里没有一条原版是「逐条 LP 证书证明」。** 计数：

| original_proof_method | 行数 |
|---|---:|
| `INTERVAL` | 202 |
| `INTERVAL_BRANCH` | 224 |
| `SHARP_EXACT_PLUS_INTERVAL` | 2 |
| `LP_DATA_ARITH` | 24 |
| `INTERVAL_REGISTRY` | 2 |
| **合计** | **454** |

关键纠偏：

1. **`nliLp_*` ≠ 原版 LP 证明。** LP 族 124 行全部是 `lp_ineqs` 分量：被 LP 消费的非线性界，原版证明对象仍是 `prep.hl` 区间件。`Lp` / `Tablelp` / `Lp_aux` tag 只说明消费关系。23 个生成式 LP id（`ineq.hl:3312-3339` 的 `template_181212899`、`ineq.hl:3461-3546` 的 `iqd`）也都有 `prep-*` 区间变体。
2. **Kc 的 24 行不该再按「机器 ineq 对位 UNRESOLVED」找单一 registry id。** 原版配方是 `KCBLRQC.get_b_tame_ineq`：`KCBLRQC.vhl:689-738` 的 `lp_data` + `:741-746` 的求和 + `:754-809` 的 KCBLRQC 行装配；r>0 矛盾行见 `:721-735` 与 BDJYFFB `:815-878`。剩余 3 条 azim 是区间机器 ineq + 几何桥，1 条是 `*Ids` 注册表影子。
3. **Ox/T11/rest/tsk 仍基本是区间战役。** Ox 184 全为 `INTERVAL_BRANCH`（`prep-OXLZLEZ`，非 prep 合取由 `merge_ineq.hl:78-92` 从 `ineqdata3q1h.hl` 生成）。T11 76 区间 + 1 sharp；rest 37 区间；Tsk 3 区间 + 1 sharp。
4. **仅两条原版精确数学件**：`nliTskIYOUOBFsharpv2`（`TSKAJXY-IYOUOBF sharp v2`）与 `nliT11_OMKYNLT_3336871894`（`OMKYNLT 3336871894`）。它们不是普通 farm 件；原版含精确 `prove` 等式。

## 3. 计数表

family/status：

| family | open | closed_in_scope |
|---|---:|---:|
| Ox | 184 | 0 |
| LP | 121 | 3 |
| T11 | 77 | 0 |
| Kc | 28 | 0 |
| rest | 36 | 1 |
| Tsk | 4 | 0 |
| **合计** | **450** | **4** |

retriage_route：

| route | 行数 | 含义 |
|---|---:|---|
| `KEEP_INTERVAL` | 418 | 原版即区间；继续走区间/CERTTM2/同 id 桥，不要改投 LP 证书 |
| `LP_MAIN_ESTIMATE_ARITH` | 24 | Kc `get_b_tame_ineq` 算术装配行 |
| `GEOMETRY_PLUS_INTERVAL` | 3 | Kc azim：机器 ineq 区间 + Contravening/azim 几何桥 |
| `SHARP_EXACT` | 2 | 原版精确等式 + 小区间案例 |
| `REGISTRY_SHADOW` | 2 | `nliLpIneqsIds` / `nliKcblrqcIneqDefIds` |
| `DERIVED_REDUCTION_CANDIDATE` | 1 | `nliRestFHBVYXZv2a`（义务图已有 v2a ⇒ a 归约边） |
| `CLOSED_IN_SCOPE` | 4 | 见 §0 |

## 4. 对现有队列的直接含义

- **不要**把 `nliLp_*` 批量改投 LP certificate replay；原版没有给这些逐条非线性界 LP 证书。可做的是：同 id 桥（义务图 `existing_proof_candidate` / `shared_certificate_candidate`）、区间证书、或 Kc/LP 消费侧装配。
- Kc 24 行的下一步应是**复刻 `get_b_tame_ineq` 配方**：把 `KCBLRQC.vhl:689-738` 的 `lp_data` 行译成 Lean 算术装配表；这比继续寻找「每行一个机器 ineq id」更贴近原版。
- 三条 T11→LP 桥在工作树已落地为 `exact nliT11_*`；本表仅标 `closed_in_scope`。若落库，需同步 atlas/pq 的硬编码计数并重跑本生成器（不在本报告范围）。
- `5735387903` 仍是「一条机器证书 + LP 桥 + Kc 几何桥」的 co-schedule；`9563139965 d/e/f`、`5691615370`、`6762190381` 仍是双侧 open 的同 id 共证候选，且两侧原版方法都是区间。

## 5. 自检

已跑：

```bash
python3 -m py_compile scripts/nli_original_proof_retriage.py
python3 scripts/nli_original_proof_retriage.py
python3 scripts/nli_original_proof_retriage.py --check
```

结果：生成 `docs/nli-original-proof-retriage-2026-12-01.tsv`（454 行 + 表头），`--check` PASS；`low_confidence=0`。抽查覆盖：sharp 两件、生成式 LP/T11 id（`iqd` / `template_181212899` / `make_hex_ear`）、Kc `LP_DATA_ARITH` 行、rest 别名件（`PEMKWU→PEMKWKU`、`GLFVCVK4 2477216213 y4*`、`QITNPEA1`/`ZTGIJCF4` 生成循环）。

未做：未运行 Lean/Lake；未编译或验收工作树里那 3 条 LP 桥；未修改 `docs/priority-queue.md` / `scripts/nli_debt_atlas.py` / 任何 Lean 文件。
