# DELIVERY — sf84-draft-w1（SF-84 起草：LA24 B1 MM×4 结论槽成员式 → 正本非空式）

- 状态：**立案草案完工**（主仓 tracked 零改动；零 lake 调用；零 A2 锁接触）
- 基线：主仓 HEAD `a3575c98`（la24-otmtotj-w2 完工入档）；来源快照：la24-otmtotj-w2 ③/PLAN
- 交付：`PROPOSAL-84.md`（§84 全文）+ `84-la24-mm-nonempty.patch`（HEAD 版，执行件）+ `84-la24-mm-nonempty-stack.patch`（stack 版，备用互斥）

## ① 判定

**误植成立，立案，分级 A**（移植误植 · 结论槽非 HOL 内容 · 语义不等价且单向）。HOL 四件（OTMTOTJ.hl:223/:337/:462/:535）结论逐字为非空式 `~(MMs_v39 scs_5M2 = {})`，Lean 冻结为成员式 `v ∈ MMsV39 scs5M2`。`MMsV39` = BBindex 达 min 的 BBprime2 + 侧条件（LA1:411/:665/:686），成员式是「该 v 达 min」的更强断言：Lean⇒HOL 平凡成立，HOL⇏Lean（witness 可异于 v）——**不是等价改写，不立 NO-CASE**。

## ② 对照表

| 件 | HOL 正本（OTMTOTJ.hl） | Lean HEAD（LocalAuto24.lean 结论行） | 判 |
|---|---|---|---|
| `MM_5I1_IMP_MM_5M2` | :223 结论 `~(MMs_v39 scs_5M2 ={})` | :338 `v ∈ MMsV39 scs5M2` | ✗ 结论槽漂移 |
| `MM_5I2_IMP_MM_5M2` | :337 同上 | :352 同左 | ✗ |
| `MM_5I3_IMP_MM_5M2` | :462 同上 | :366 同左 | ✗ |
| `MM_5M1_IMP_MM_5M2` | :535 同上 | :380 同左 | ✗ |

两假设槽（`MMs_v39 scs_5Ix v` + 对角 cstab 界）逐字对应 ✓，唯一漂移槽 = 结论。佐证：HOL 消费点（:733/:797/:862/:925，B3 BERAK 带）一律非空式存在式解构；同文件 `MM_5I3_IMP_MM_5M1`（:991，hl:1238 同型）正确取 `(MMsV39 … : Set (ℕ → V3)) ≠ ∅`；LA29/LA33 全族 `≠ ∅`。全树 grep 四件名零 term 级消费者（仅 HOL 正本文件 + LA24 自身 :335-388/:713 注记）。

## ③ patch / 叠加 / 机检

- **机检**：HEAD + HEAD 版 patch 修后全文件直译 **exit 0**（`/tmp/sf84-probe.lean`，单进程 lean 探针，墙钟 4:17）；尾部 `#check @…` ×4 打出新形 `∀ v ∈ MMsV39 scs5Ix, (∀ i j, scsDiag 5 i j → cstab ≤ dist (v i) (v j)) → MMsV39 scs5M2 ≠ ∅`；源级 sorry 58→58 不变（体保持 sorry）。
- **HEAD apply-check**：`git apply --check` 实测 **PASS**（HEAD `a3575c98`）。
- **叠加态 dry-run**（/tmp/sf84-stack = HEAD + kit-la24-B1 ✓ + kit-la24-B5easy ✓ + CASE-kit import 段模拟 + SF-80 `80-k3-builder.patch` ✓ 依次 plain apply 成功）：
  - HEAD 版 **plain FAIL**（kit-la24-B1 填体消去首 hunk 前导上下文 `sorry`+DISCHARGES 两行，`patch failed: …:332`）；
  - HEAD 版 **`git apply -3` N/A**（规范化 diff -u 无 index 行，无 blob 亲缘；scratch 无 .git）；
  - HEAD 版 **`patch -p1 --fuzz=2` PASS**（实改复核：新结论 ×4 + FIDELITY ×4 全落位）；
  - **stack 版 plain PASS**（`84-la24-mm-nonempty-stack.patch` 于 /tmp/sf84-verify 复刻态实测）。
- 结论：**HEAD 版先于一切 la24 kit 落**；kit 已落窗口取 stack 版，两形互斥（同 §83 判例）。真 CASE kit 为 md 内嵌段（import :47 后 + :1124-1206 体替换 + C1 前 private 节），皆在本案 hunk 带 :332-395 之外，模拟其行号平移后 dry-run 结论不失真。

## ④ 闸命令（编译窗执行；THM 可换四件之任意一，复闸三次）

```
GATE_MODE=STATEMENT-FIX SF_PATCH=docs/statement-fix-proposals-patches/84-la24-mm-nonempty.patch SF_ITEM=84 LANE_FILES=Kepler/Text/LocalAuto24.lean THM=MM_5I1_IMP_MM_5M2 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto24.lean MM_5I1_IMP_MM_5M2
```

（落库时两 patch 归档复制到 `docs/statement-fix-proposals-patches/`——本案零主仓改动，归档由编排者执行。）

## ⑤ 纪律

- **git status（收工原文）**：

```
?? lean/Kepler/A2QITNPEAGlue.lean
```

（唯一 untracked 即允许保留件；tracked 零改动，`lean/.lake/` 零触碰，未删任何文件。）
- **调用/墙钟**：~27 次工具调用 / 墙钟 ~55 分钟（限额 50 / 1h，未触顶）。
- **token**：见编排者计量。
- 风险注记：四件 DISCHARGES 注记（`BB_5Ix_IS_BB_5M2 + MM unfold`）修后过时（真路线 = XWNHLMD_MM 链），本案不动，随填体改写；成员式冻结形不可证（非 HOL 内容），体不得填——重冻结是 B3/B5-root 填体前置扫障。
