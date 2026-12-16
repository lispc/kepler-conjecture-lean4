# sf83-draft-w1 交付（2026-10-29 收工）

仓 `~/repos/kepler-conjecture-lean4`。任务书 HEAD `b09442ec`；实测收工 HEAD **`01840d09`**（夜间有前进；LA35 两件行号 :1155/:1169 未变，patch 以上下文匹配落位，对 01840d09 `git apply --check` 实测 PASS）。主仓零改动；唯一 untracked `lean/Kepler/A2QITNPEAGlue.lean` 全程未触碰。

## ① 两件对照表

| 件 | HOL 正本（HS 槽） | Lean HEAD | Lean stack7 | 修前冻结 | 修后冻结 | 结论（漂移后果） | 判 |
|---|---|---|---|---|---|---|---|
| `CARD_FF_EQ_CARD_SLICE_FF_p35` | QKNVMLB.hl:9059（HYP 支 :9065 `HYP (vec 0,V,E UNION {{v, w}})`） | :1155（hHS :1159） | :4415（hHS :4419） | `IsHypE_p35 V E HS` | `IsHypE_p35 V (E ∪ {{v, w}}) HS` | `ncard FF = ncard fv + ncard fw - 2`；纯 E 下塌缩 k = 2k−2 型，k≥4 **为假** | A |
| `CARD_SLICE_FF_LE_3_p35` | QKNVMLB.hl:9122（HYP 支 :9128 同） | :1169（hHS :1173） | :4429（hHS :4433） | 同上 | 同上 | `3 ≤ ncard fv ∧ 3 ≤ ncard fw`；纯 E 下退化 `3 ≤ ncard FF` 换皮（真但非 HOL 内容） | A |

逐槽对账：HOL 八支中七支同名同序对齐（变量 `v w` 直接对应），唯一漂移槽 = HS 冻结；HEAD 全文件纯 E 形仅此两处，五处同形 kit（HEAD :555/:575/:594；stack7 :1242/:1277/:1974/:2310/:2333，另 :2556 存在式 `{{v, w}}`）全增广——同文件自证漏改。详见 `PROPOSAL-83.md` (a)(b)。

## ② patch 路径与两基线 apply-check

| patch | 基线 | apply-check |
|---|---|---|
| `$S/sf83-draft-w1/83-cardff-ishype-HEAD.patch` | pristine 主仓 HEAD `01840d09`（复算基线快照 `head/lean/Kepler/Text/LocalAuto35.lean.orig`） | **HEAD-APPLYCHECK-PASS**（`git -C <主仓> apply --check`，不落盘） |
| `$S/sf83-draft-w1/83-cardff-ishype-stack7.patch` | `/tmp/LA35_stack7.lean` 复刻目录 `stack7-check/lean/Kepler/Text/LocalAuto35.lean`（pristine 副本，可复算） | **STACK7-APPLYCHECK-PASS**（`git -C sf83-draft-w1/stack7-check apply --check`） |

规格：diff -u、头 `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/lean/Kepler/Text/LocalAuto35.lean`、无时间戳；各 2 hunk、+8/−4；只动两 hHS 槽 + docstring FIDELITY 注，体保持 sorry。工作副本 `head/`、`stack7/`（各含 `.orig` + 修后件）留存可复算。归档落库名：`docs/statement-fix-proposals-patches/83-cardff-ishype.patch`（取 HEAD 版）。

验证：修后全文件直译两基线均 **exit 0**（探针 `/tmp/sf83-w1-check-head.lean`、`/tmp/sf83-w1-check-stack7.lean`，均含尾部 `#check @CARD_FF_EQ_CARD_SLICE_FF_p35` / `#check @CARD_SLICE_FF_LE_3_p35`，stdout 打印两件新陈述 `… → IsHypE_p35 V (E ∪ {{v, w}}) HS → …`）；`sorry` 计数不变（head 27→27、stack7 12→12）。

## ③ 消费面

- Lean 代码外部消费者 **零**：全树 grep 两件名，仅 LA35 自身（:44/:1155/:1169/:1179）+ 文档提及（priority-queue.md、scouts/m1-ledger.tsv、fidelity-audit-v2.tsv、patches/54 注记）+ 构建产物 .ilean。
- HOL 消费者：QKNVMLB3 证明体四处（:9868-9870、:9954-9956、:10056-10058、:10133-10135），HS 实参一律字面 `hypermap (HYP (vec 0,V,(E UNION {{u, w}})))`——**HOL 消费点传的就是增广 E，重冻结为 `E ∪ {{v, w}}` 是唯一保真选择**。
- 修后破坏面零（两件全 sorry、无已证消费者）；填体前置（`QKNVMLB3_LE4_p35`/`Eq4_p35` 装配链）由此扫清。

## ④ 推荐叠加顺序 + 闸命令

**推荐：先于一切用 HEAD 版**（`83-cardff-ishype-HEAD.patch` 落库归档为 `83-cardff-ishype.patch`）。理由：
1. 本条触面（:1154-1180 带）与 LA35 五 kit + 三层叠加层不相交（stack7 中该带文本逐字节同形、仅整体偏移 +3260）——先落不与任何叠加 hunk 冲突，且让叠加层与后续填体车道直接继承保真基线；
2. HEAD 版对 pristine 主仓 apply-check 已实测 PASS，落库路径最短（归档 → 闸一次）；
3. stack7 是窗口中间态，若叠加窗流产，HEAD 版已独立成立，不绑定窗口命运。

互斥约束：**两 patch 触同一带，不可先后都打**。若编排者坚持叠加序，则 LA35 五 kit + 三层全部落库之后再 apply stack7 版（此时 HEAD 版作废）——该序把 SF-83 与叠加层绑在同一窗口，回滚面大，故不推荐。

闸命令（lean/ 下，主闸）：
```
GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/83-cardff-ishype.patch SF_ITEM=83 LANE_FILES=Kepler/Text/LocalAuto35.lean THM=CARD_FF_EQ_CARD_SLICE_FF_p35 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_FF_EQ_CARD_SLICE_FF_p35
```
（建议复闸：同 env 换尾参 `… auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_SLICE_FF_LE_3_p35`，覆盖第二件；两闸 PASS 后同一提交，commit message 标「SF-83」+ 授权依据。）

## ⑤ 纪律披露

- `git status --short` 原文（开工 = 收工，唯一行）：`?? lean/Kepler/A2QITNPEAGlue.lean`（未触碰）。
- 工具调用 19 次（限额 50）；墙钟：起 2026-10-29 ~06:35、收 07:07，约 32 分钟（限额 1h）。
- 零 lake 子命令（A2 持锁未碰）；未触 `lean/.lake/`（LEAN_PATH 只读引用其 build lib）；探针均 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>` 单进程；未 `open Classical`。
- token：见编排者计量。
- 中间产物：`/tmp/sf83-w1-check-{head,stack7}.lean`（直译探针）；lane 目录：`PROPOSAL-83.md`、`83-cardff-ishype-HEAD.patch`、`83-cardff-ishype-stack7.patch`、`EJRCFJD-SIZING.md`、本文件、`head/`、`stack7/`、`stack7-check/`。
