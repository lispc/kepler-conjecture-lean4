# DELIVERY — uagbody-w1：`UAGHHBM_p30` 本体真证（LA30 Section H）

- 车道：uagbody-w1；工单：`UAGHHBM_p30`（LA30:1578，HOL UAGHHBM.hl:2501-4099，账面 EST 800–1,300）
- 基线：HEAD `5f7c511a`（K14 kit 已入，b/ 从该 HEAD 复制）
- 结果：**真证完成，零 sorry/axiom/native_decide 新增，陈述一字未改，K14 新增段零改动**

## 验收证据（全部亲跑）

1. LA30 直编（`lake env lean -R /tmp/uagbody-w1/b`，nice 19）：**RC=0，error 0**，
   且无 `declaration uses sorry` 警告（`logs/compile.log` 仅一行 RC=0）。
2. 同模块拼接探针（文件尾 `#print axioms`，`-R /tmp/uagbody-w1`）：
   `'Kepler.Text.UAGHHBM_p30' depends on axioms: [propext, Classical.choice, Quot.sound]`
   （`logs/probe_splice.log`）。
3. 跨模块 farm 探针（symlink farm 镜像主仓 .lake，LocalAuto30.olean 换本车道版，
   `import Kepler.Text.LocalAuto30`）：
   `'Kepler.Text.UAGHHBM_p30' depends on axioms: [propext, Classical.choice, Quot.sound]`
   （`logs/probe_farm.log`）。
4. `git apply --check`（HEAD blob  scratch 仓）PASS，apply 后与本车道 b/ 逐字节一致。

## 数学结构（HOL 2501-4099 瀑布式 case split 的 Lean 化）

按 `subdivV39` 的 if 链五级分支（`unfold scsArrowV39` + 外层 `by_cases` 链，
每分支先证 `hmem : ∀ t, t ∈ subdivV39 s i j c ↔ …`）：

| 分支 | 条件 | list | isScs 件 | MMs 转移件 |
|---|---|---|---|---|
| A | c ≤ a i j | [s] | hs′ | em 重言 |
| B | ¬A, c ≤ am | [cs2] | kit cs2（hbm = c≤am≤bm，用 hch 链） | c<dist：`MM_IS_NOT_1EMPTY_SUBDIVISION_p30`（hge=c≤am）；dist=c：`MM_IS_NOT_2EMPTY_SUBDIVISION_C_EQ_AM_p30`（ham/hdc 由 am≤dist≤c 夹逼，edge 用主定理 `hne` 排除） |
| C | ¬A, ¬B, c < bm | [cs1, cs2] | kit cs1（am<c）+ kit cs2（c<bm） | dist≤c：`MM_IS_NOT_2EMPTY_SUBDIVISION1_p30`→cs1；c<dist：`MM_IS_NOT_2EMPTY_SUBDIVISION_p30`（am<c）→cs2 |
| D | ¬A, ¬B, ¬C, c < b | [cs1] | kit cs1 | dist≤bm≤c：`MM_IS_NOT_1EMPTY_SUBDIVISION1_p30`→cs1 |
| E | 全否 | [s] | hs′ | em 重言 |

「Sections D–G edge-regime 记账」= 上表 MMs 转移列：全部消费在案 13 条引理 +
K14 kit 两条 private 件；唯一的 `dist = c`（即 HOL `c = am`）edge 子分支由
`hne` 把 edge 情形排除后走 Section G 全套。本体证明约 150 行（PLAN 见 PLAN.md）。

## 战术级教训（本轮实烧）

- `Set.nonempty_iff_ne_empty` 方向：`Nonempty → ≠∅` 是 `.mp`，Nonempty 构造 `⟨ww, h⟩`
  喂给 `.mpr` 会报「expected type `?m = ∅ → False` 不是归纳类型」（一轮 6 错）。
- 匿名构造子 `⟨a, by tac; exact b, c⟩` 里的 `by` 块会吞掉后续逗号元素
  （parse error: unexpected identifier; expected '⟩'）——多元素匿名构造子一律
  `refine ⟨a, ?_, ?_⟩` 拆开或给 by 块加括号。
- lean `-R` 根对符号链接穿透校验：源文件须实拷进 root 下的 Kepler/Text/ 布局，
  否则报 "input file must be contained in root directory"。

## 工件

- `patch.diff` — a/b 同路径 `lean/Kepler/Text/LocalAuto30.lean`，index `d925685..a011574`，
  +172/−19；删除面 = UAGHHBM_p30 的 NEEDS 注 + 1 条 `sorry` + 头部三行状态注
  （与 K14 kit 先例同口径）。
- `LocalAuto30.lean` — 本车道 b/ 全量备份（1588→1742 行）。
- `logs/` — compile.log（RC=0）、probe_splice.log、probe_farm.log（双标准三）、compile_olean.log。
- `PLAN.md` — 分段与分支-引理映射表。
- 工作区留存：`/tmp/uagbody-w1/{b,src,out,farm,probe.lean,probe_splice.lean,*.sh}`。

## 主仓状态

`git status`：**零改动**（tracked 干净）。.lake 未动（olean 在 /tmp 侧，farm 全是 symlink）。

## UNFIXED / 风险

- 无 UNFIXED 件。验收以编排者闸为准：岛协议 RC=0/0 err + 亲跑 `#print axioms`
  已双路自证，根面影响待编排者闸批后确认（本件纯 Text 锥内，无 shard 面）。
