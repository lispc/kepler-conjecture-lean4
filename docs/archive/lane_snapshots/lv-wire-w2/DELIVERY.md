# DELIVERY — lane `lv-wire-w2`（LV 程序收尾接线波）

- 日期：2026-11-04（续 275 窗口）
- 车道任务：Assembly `textCapstone` 体内一条 Assembly kit 统一接线 lv7/lv34/lv56 五具已落库 capstone。
- 验证基线：开工单基线 HEAD `480bf8ea`；**kit 最终验证基线 HEAD `a90d292e`**（窗内编排者先后落库 `20a26066` = lv12-w1、`a90d292e` = lv8-w1 收尾，见 Evidence「窗内并发事件」）。kit 已 rebase 到最新 HEAD 验证，`git apply --check` 对 `a90d292e` PASS。

## 交付物
- `kit.diff`：lean/Kepler/Assembly.lean 单文件、单 hunk、恰 5 行插入（+5/−0），其余零改动。
- `Evidence.md`：全量验证证据 + 根因链 + 事故/偏差披露。
- `logs/`：基线/kit 编译日志与 RC、公理探针输出、宇宙级根因探针与复现文件。

## kit 内容（textCapstone 体内，锚 = `have hpa21 := pa21_capstone_w1` 之后、`have hmain` 之前）
```lean
  have hla22 := la22_capstone_w1
  have hla13 := la13_capstone_w1.{0}
  have hla9 := la9_capstone_w1.{0, 0}
  have hla18 := la18_capstone_w1
  have hla34 := la34_capstone_w1
```

## ⚠ 唯一偏差（须编排者裁决，其余逐字符合工单）
工单规定的逐字文本 `have hla13 := la13_capstone_w1` / `have hla9 := la9_capstone_w1` **无法编译**（lean 4.32.2）：

- 根因：lv34-w1 落库的两具 capstone 陈述含自由宇宙级，声明时被 Lean 自动泛化为宇宙参数——`#check @` 实证 `la13_capstone_w1.{u_1}`、`la9_capstone_w1.{u_1, u_2}`（LA13 内 `PeriodicP13`/`Periodic2P13` 两条 conjunct 的 `∀ {α : Sort _}` 束缚级不受约束）。`have h := <名>` 于调用点生成未解宇宙 metavariable → `failed to infer universe levels in 'have' declaration type`。已脱离 Assembly 单独复现（logs/probe_univ.lean / probe_univ.out）；la22/la18/la34/lv12 的 la36/la38/lv8 的 pa21 均单态，逐字 have 全部可编译。
- 处置：两行补最小显式实例化 `.{0}` / `.{0, 0}`（两 capstone 的宇宙参数不受约束 → 任意实例化同一 Prop，语义零变化，标准 Lean 消费式）。其余 3 行逐字。
- 编排者选项：(a) 接受本 kit（推荐——编译闸已过，语义零变）；或 (b) 退回 lv34-w1 重落单态陈述版 capstone 后本 kit 改回逐字文本（hunk 不变，仅去 `.{0}`）。

## 锚位说明（工单后备条款启用）
工单首锚 = `have hcap := localconcl_wire_capstone_w2` 行后。窗内 lv12-w1（hla36/hla38）与 lv8-w1（hpa21）自带接线已占用该槽位，按工单后备条款将本块改挂 textCapstone 体内另一既有 `have` 行（`hpa21`）之后——与 lv12/lv8 行 hunk 级相接但零重叠，落库合并零冲突。

## 验证结论（详 Evidence.md）
| 闸 | 结果 |
|---|---|
| 基线 Assembly standalone `lean -o /tmp/lvwire/Assembly_base.olean`（HEAD `480bf8ea`） | **RC=0** |
| 基线重验（HEAD `20a26066`，lv12 落库后） | **RC=0** |
| kit Assembly standalone（HEAD `a90d292e`，`lean -o /tmp/lvwire/Assembly_kit.olean`） | **RC=0，0 error**（等价手核：插入块仅增 5 条局部 have，`hcap.1 hmnt` 主链与其余证明体零触碰） |
| 五 capstone `#print axioms` 探针 | **5/5 恰标准三 `[propext, Classical.choice, Quot.sound]`，零 sorryAx，RC=0** |
| `git apply --check kit.diff`（对最新 HEAD `a90d292e`） | **PASS** |
| 收工 porcelain | **净**（本车道 tracked 零改动；kit 只存于本快照） |

## 预期 cone 增量（官方地图由编排者落库后收口）
lv7 +135 + lv34 +387 + lv56 +324 ≈ **+846**（名义 850 诚实折价；cone 2,080,274 → ~2,081,120）。本波纯接线，SORRIED/AXIOM 面预期不变（134/624）。

## 铁律遵守
- lake / 农场 / G4 / auto_gate / 官方地图：全程未跑；olean 全部落 /tmp；LEAN_PATH 按 `/tmp/lfainteg/asm_check/leanpath.txt`；nice -n 19 串行。
- docs/queue/TSV/viz：零触碰。
- 主仓 tracked 零改动：Assembly.lean 已 `git checkout --` 还原，收工 `git status --porcelain` 净（见 Evidence）。
