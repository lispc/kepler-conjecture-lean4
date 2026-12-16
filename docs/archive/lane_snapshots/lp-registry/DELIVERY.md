# DELIVERY — lane `lp-registry`

日期：2026-11-06
开工 HEAD：`2ef062e8`（`goodList 波三`）
出 patch 的 base：`26b4f70`（`docs 基线 S 写档`，仅 docs 变更；
`git diff --stat 2ef062e8 26b4f70 -- lean/Kepler/Assembly.lean lean/Kepler/Assembly/IdLists.lean` 为空）
产物目录：`~/c17_backup/lane_snapshots/lp-registry/`
（`patch.diff` / `DELIVERY.md` / `Evidence.md` / `scripts/` / `logs/` / `artifacts/`）

## 1. 这一笔做了什么

把 LP 分量从**空量化恒真**改成**真实但未证**：

| 件 | HEAD | 本笔 |
|---|---|---|
| `idsLpIneqs` | `[]` | `IdLists.lpIneqsIds`（127 条，rfl 钉子 `lpIneqsIds_length`） |
| `CertifiedIneqHolds` | `certifiedIneqHolds_pilot`（表外 `True`） | `lpIneqProp`（127 条字面命题注册表） |
| `LpIneqs` | `AllCertified []` ≡ True | `∀ id ∈ 127, <该 id 的 HOL 不等式>`（真债） |
| `nliLpIneqs` | sorry（真空真） | **仍是 sorry**（127 条 G4 证书债务，本轮不证） |

新增文件 `lean/Kepler/Assembly/LpIneqProps.lean`（1714 行，**生成件**，勿手改）：

- `lpIneqStatement_000..126`：127 条 `∀ y1..y6 (或 x1..x6), box₁ → … → box₆ → body`，
  逐字转写 HOL `lp_ineqs` 的 `ineq [bounds] body`；
- `lpIneqTable : List (String × Prop)`：127 个 (id, 命题)；
- `lpIneqIds := lpIneqTable.map Prod.fst`，`lpIneqIds_eq : lpIneqIds = lpIneqsIds := rfl`；
- `lpIneqLookup` / `lpIneqProp`：查表谓词；
- `lpIneqLookup_isSome_of_mem_lpIneqsIds`：**LP 域内每个 id 必命中查表**
  （`#print axioms` = 标准三）——即 `False` 回落对 LP 域是不可达死代码；
- `lpIneqProp_eq_of_mem`：命中即得表内那条字面命题。

`Assembly.lean` 另加两条覆盖定理（真证，标准三）：

```lean
theorem lpIneqs_domain_covered {id : String} (h : id ∈ idsLpIneqs) :
    (lpIneqLookup id).isSome
theorem certifiedIneqHolds_eq_table_of_mem {id : String} (h : id ∈ idsLpIneqs) :
    ∃ q ∈ lpIneqTable, q.1 = id ∧ CertifiedIneqHolds id = q.2
```

## 2. 数据来源与机械转写（不是手抄）

- id 清单：`the_main_statement.hl:29-45` 的 `lp_ineqs` 过滤，物化为
  `IdLists.lpIneqsIds`（`gen_idlists.py` 生成，`lpIneqsIds_length = 127` rfl 钉子）。
  本车道又用**独立标签过滤**从原始 `tags` 重算一遍：得到同一 127 集合。
- 命题正文：`nonlinear/ineq.hl`（99 条，含 6 条 `let iXXXXX = {…}` 命名记录）
  + `nonlinear/main_estimate_ineq.hl`（5 条）
  + 程序化记录 **23 条**（`iqd` 17 条、`mk_iqd`/`template_181212899` 6 条），
  按源文本的 `templateC` / `template_181212899` / `define_dart` / `newdef`
  模板**机械展开**。
- 转写脚本（全部在 `scripts/`，可复跑）：
  `holparse.py`（HOL 项子集解析器）、`splitutil.py`、`build_registry.py`
  （注册表重建）、`emit_lean.py`（Lean 发射）、`xcheck.py`（独立对账）、
  `roundtrip.py`（Lean 文本回读比对）、`make_patch.py`（补丁生成）。
- `lpIneqProp` 依赖的 4 个缺失定义也按 sphere.hl / nonlin_def.hl 逐字补齐：
  `deltaX1`、`delta234X`、`delta4SquaredY = y_of_x delta4_squared_x`、
  `x1DeltaY = y_of_x x1_delta_x`。

## 3. 健全性（本轮最重要）

**顺序**：先把 127 条真命题填进 `lpIneqTable`，再让 `idsLpIneqs = 定义域`，
最后才允许 `False` 回落；「LP 域内必命中」由定理钉死。绝没有反过来。

**回落语义（用户 2026-11-06 裁决：域内分派）**：

```lean
def lpIneqProp (id : String) : Prop :=
  if id ∈ lpIneqIds then (lpIneqLookup id).getD False
  else if id = "3397113841" then ineqProp_3397113841
  else if id ∈ certLookupDomain then True
  else False
```

为什么不是"表外一律 False"：`CertifiedIneqHolds` 被六个分量共用。另外五个分量的
`nli*Ids : AllCertified …`（230/109/5/28 条）目前都是 sorry 骨架；若表外一律
False，这 372 条非 LP id 会让五条骨架从真空真变成**假命题**（`sorryAx` 造出
`False`），比现状更坏。域内分派保持它们原样（既有占位债务），LP 域则完全真化。
「LP 清单内 id 不落 `True`」不靠约定，靠 `lpIneqLookup_isSome_of_mem_lpIneqsIds`
+ `lpIneqProp_eq_getD_of_mem` 两条真证。

**试点键 `"3397113841"`**：它在 HOL 里是 `ineq.hl:2055` 的 `skip { … }` 记录
（不是 `add`，故根本不进 `!Ineq.ineqs`，也不在 `lp_ineqs`；其 Lp_aux/Tablelp
标签因此不生效——这条悬案本轮对账结清），故不入 127 条；但 `Assembly.certifiedIneqHoldsPilotCase`（已证的会师点）语句是
`CertifiedIneqHolds "3397113841"`。为不删/不改这条既有真定理，`lpIneqProp` 对它
特判到已证的 `ineqProp_3397113841`（真命题，不是 `True`）。它对 `LpIneqs` 无影响
（后者只量化 `idsLpIneqs`）。

**没有做的事**：没有用 `certifiedIneqHolds_pilot` / `allCertified_pilot` 闭合任何
东西；没有新增 sorry/axiom/native_decide/admit；没有改任何定理陈述；`nliLpIneqs`
与 `nliLpIneqsIds` 原样保留 sorry。

## 4. 验收实测（详见 Evidence.md）

| 项 | 结果 |
|---|---|
| `LpIneqProps` 独立 `lean -o` | RC=0，0 error（5.3 s） |
| `Assembly` 独立 `lean -o` | **RC=0，0 error**（89 s；warnings 均为存量） |
| Assembly `:= sorry` 行数 | **62 → 62**（`sorry` token 85 → 85，未变） |
| `#print axioms CertifiedIneqHolds` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms lpIneqProp` | 标准三 |
| `#print axioms certLookupDomain` | 无公理 |
| `#print axioms lpIneqs_domain_covered` | 标准三 |
| `#print axioms certifiedIneqHolds_eq_table_of_mem` | 标准三 |
| `#print axioms nliLpIneqs` / `nliLpIneqsIds` | `[…, sorryAx, …]`（**预期**，真债） |
| `example : idsLpIneqs.length = 127` | `rfl` 通过 |
| `example : idsLpIneqs = lpIneqsIds` | `rfl` 通过 |
| 127 条转写对账 | 99/99 正文 AST 与 g4e 独立解析器相同；36 条 bounds 也逐项相同；Lean 文本回读 **127/127** 与源 AST 相同；逐条 sha256 在 `artifacts/roundtrip_hashes.json` |
| `git apply --check patch.diff` | OK |

**根面**：按派单要求本车道**没有跑** `#print axioms the_kepler_conjecture_e2e`
（它读的是 olean 缓存，必须由编排者重编 `Assembly` + `Final` 后再读）。
本笔不新增任何公理名：新定理全部标准三，`sorryAx` 面不变（62 条 `:= sorry`），
故根面应保持 **587 native_decide + 标准三 + `sorryAx` = 591** 逐项不变。
`Assembly` 侧的实测面已给出（`nliLpIneqs` 的 axiom 集 = `[propext, sorryAx,
Classical.choice, Quot.sound]`，与改前同）。

## 5. 落库注意（给编排者）

1. **补丁构成**：`Assembly.lean`（+61/−30）+ 新文件
   `Kepler/Assembly/LpIneqProps.lean`（1714 行，纯新增）。新文件先 `git add -N`。
2. **闸**：这是**定义改写**（`CertifiedIneqHolds` 体、`idsLpIneqs` 体），不是
   sorry 消除。默认 `auto_gate.sh` 规则 2（删除行必须是 sorry 行）会拒；
   需要 DEF-FIX 模式 + 章程，或编排者按用户已批准的本工单人工放行。
   建议章程锚点：
   - `the_main_statement.hl:29-45`（lp_ineqs 定义）
   - `nonlinear/ineq.hl:2056`/`main_estimate_ineq.hl:1066`（正文条目样例）
   - `sphere.hl:838/842/848`、`nonlin_def.hl:418`（4 个补齐定义）
3. **重编**：落库后必须重编 `Assembly` 与 `Final` 再读根面（olean 公理名表缓存）。
4. **文档**：AGENTS §5.4 的对表（`docs/priority-queue.md` §1/§8）留给编排者；
   本车道未改主仓任何 tracked 文件。
5. **`decide`**：`certifiedIneqHoldsPilotCase` 的新证明里有一处
   `(by decide : ¬ ("3397113841" ∈ lpIneqIds))`——内核 `decide`（非
   `native_decide`），实测 0.9 s；若闸的禁用词扫描只认 `native_decide` 则无碍。

## 6. 已知差距 / UNRESOLVED

- **127 条命题本身未证**：`nliLpIneqs` / `nliLpIneqsIds` 仍是 sorry。本轮只把
  "空量化恒真"换成"真实但未证"，没有闭合任何一条不等式。
- **28 条没有 g4e 独立解析器对账**：5 条 `main_estimate_ineq.hl` + 23 条程序化
  记录。它们走的是本车道的源文本解析/模板展开 + Lean 回读；回读只能证明
  "发射器没写错"，不能独立证明"源解析没读错"。已人工抽检 4 条
  （`2151506422`、`181212899 0`、`6987934000`、`JNTEFVP 1`），与 HOL 源逐项一致。
  若要更强保证，需给这 28 条补独立解析器（g4e JSON 目前只覆盖 ineq.hl 的 181 条）。
- **其余五个分量仍是占位**：`certLookupDomain` 内非 LP 键回落 `True`（现状未变）。
  把全局回落改成 False 的前提是五分量各自真化，见 §3。
- **`lpIneqProp` 的试点键特判**：`"3397113841"` 不是 HOL `lp_ineqs` 成员，属
  历史试点资产；若将来删除 `certifiedIneqHoldsPilotCase`，该特判可一并去掉。
- **文件规模**：生成件 1714 行 > AGENTS §7 的 ~450 行止损线。这是 127 条数据的
  机械产物（127 × ~11 行 + 表），不是手写证明；无结构性卡死。特此说明。
