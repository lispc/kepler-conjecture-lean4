# DELIVERY — tskasm-prep-w1（TSKAJXY 全盒装配，非 Lean 材料全套）

日期：2026-11-16。**纯 Python 车道：全程零 lean**（kernel 波槽位未触碰）。
主仓 tracked 零改动；未 commit / 未 push。工作区 `/tmp/tskasm-prep-w1`
（快照为本目录，两侧内容一致，validate.py 两侧各跑全绿）。

## 0. TL;DR

1. **叶子清单 6,612 = 5,012 old + 200 族 A 子叶 + 1,400 族 B**（`LEAVES.tsv`），
   每行含 module/tag/family/源路径/6 维精确有理盒/`_pos`·`_check` 定理名/状态；
   命名与盒对**源文本**与 **canonical（cert.json / FAMSPLIT_BOXES）** 两路
   6,612/6,612 全对上。
2. **覆盖树重建 100% 通过**（`TREE.json`）：T6512 复现 cert 的 6,512 叶/13,023 节点；
   100 父叶 → 200 子盒替换后 T6612 = 6,612 叶/13,223 节点，仍是 tskCertBox 的划分
   （逐节点精确 tile + swap/直重建双路规范形同构）。**cert 树与 famsplit 盒一致**，
   工单停工条件未触发。`SPLIT_COVERAGE.tsv` 100 行全 True。
3. **`IMPORT_TEMPLATE.lean`**：6,612 条 import，按 old/A/B 分组排序。
4. **装配方案定稿（`ASSEMBLY_PLAN.md`）**：方案 X —— 新增 134 行泛型 `PosTree`
   （叶 = 已证 `_pos` 定理；`HullTree.lean` 机械孪生）+ **199 个 shard**（cap 48，
   23,020 行）+ 630 行骨架 + 48 行收尾，共 **202 模块 / 23,832 行 / 397 个
   decide 位点**；全部源码已生成在 `assembly_out/`（可编译文本，非草稿）。
   装配净预算 5–8 h 串行（另需族 A 200 叶内核重放 1.4–1.7 h）。
5. **独立复核**：`validate.py` → **`VALIDATE_OK`**（174,135 项断言、0 失败、
   0 跳过；6,612 个源文件逐一核过）。

## 1. 交付文件

| 文件 | 内容 |
|---|---|
| `LEAVES.tsv` | 6,612 叶台账（13 列，含 box_lo/box_hi 6×`num/den` 与 kbox/thm 双 True 旗标） |
| `TREE.json` | 13,223 节点覆盖树（归一化 dyadic 盒、切维、父子 id、叶 tag；counts + 深度直方图） |
| `SPLIT_COVERAGE.tsv` | 100 父叶 → 双子叶覆盖核对（5 项检查全 True） |
| `IMPORT_TEMPLATE.lean` | 6,612 import（old 5,012 / A 200 / B 1,400 分组） |
| `ASSEMBLY_PLAN.md` | 方案裁定、模块拆分、编译策略、风险表、两处人拍板位点 |
| `CLOSE_SKELETON.lean` | 收尾模板（Part 1 closer 全文 + Part 2 骨架摘录；唯二 TODO：`tsk_atan1_eval` 桥、`tsk_box_eq` rfl 复核） |
| `SHARDS.tsv` | 199 shard → 叶 tag 全表 |
| `assembly_out/` | **可编译 Lean 源**：`PosTree.lean`、`shards/`(199)、`TskXLLIPLS.lean`、`PackIneqTskXLLIPLSClose.lean`、`stats.json` |
| `validate.py` + `VALIDATE_OK` | 独立交叉校验器与其通过标记 |
| `b_src/` | 族 B 1,400 叶**源文件备份**（原仅存 /tmp 池内） |
| `pool_missing58/` | **58 枚仅存于 /tmp 的 B 族 olean 备份**（见 §3 风险） |
| `scripts/` `logs/` | `common.py` + 01–04 号脚本与运行日志（数字全可复算） |
| `EVIDENCE.md` / `STATUS.md` / `MANIFEST.sha256` | 证据、状态、校验和 |

## 2. 给编排者的下一步（kernel 波收线后）

1. 族 A 200 叶内核重放（直编逐叶串行，1.4–1.7 h）→ olean 入池。
2. 合并三路 olean（5,012 内核波产物 + 200 族 A + 1,400 族 B —— **B 的 58 枚
   从 `pool_missing58/` 取**）。
3. 按 `ASSEMBLY_PLAN.md` §4 顺序：PosTree → 探针 100/500/6,612 → 199 shard
   逐个直编（**禁 lake build**）→ 骨架 → close → `#print axioms` 亲跑
   （`TskXLLIPLS_pos` 与 `packIneqTskXLLIPLS` 必须 = 标准三）。

## 3. 风险与移交注记

- **池缺口（已缓解）**：`rulep-replay-w1/pool_olean` 快照缺 6385..6442 共 58 枚
  B 族 olean（`/tmp/rulep-replay-w1/pool` 里才有）——已备份，MANIFEST 有 sha256。
- 两处生成器不可替人拍板的证明位点（`CLOSE_SKELETON.lean` 头注）：
  `tsk_atan1_eval`（`rfl` 优先 / `simp only [IExpr.evalReal, transReal]` 兜底）与
  `tsk_box_eq := rfl` 复核；都不等价则停工报告，不许改陈述。
- `PosTree.lean` 为新增独立模块（不修改任何既有文件），与 `HullTree.lean` 同构，
  无 axiom/sorry/native_decide；`assembly_out/` 全树 grep 无禁造声明。

## 4. 纪律核查

| 项 | 状态 |
|---|---|
| 启动 lean | 0 次；未触碰 `/tmp/lean_global_lock` |
| 主仓 tracked | `git status --porcelain` = 0 |
| commit/push | 无 |
| 并发/优先级 | 单进程串行，`nice -n 19`，无后台 worker |
| 止损 | ~1.5 h 完成（限 24 h）；STATUS.md 按阶段覆盖写 |
| 覆盖树校验 | 100% 通过方交付（两侧 VALIDATE_OK） |
| 伪造 | 无；每个数字附脚本+日志，validate.py 独立复算 |
