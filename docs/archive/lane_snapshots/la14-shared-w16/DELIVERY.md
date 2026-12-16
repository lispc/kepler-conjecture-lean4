# la14-shared-w16 交付

## 一句话结论

LA16 的 XIVPHKS 段（832 行、29 个声明、零 sorry）已**逐字**迁入新共享模块
`Kepler.Text.XivphksKit`，LA16 改为 `import Kepler.Text.XivphksKit` 并删除重复段
（删除面 = 832 行被搬移代码 + 仅过时注释）；kit 与 LA16 standalone 编译均 RC=0，
LA16 own-sorry 仍 11，`FSQKWKK_p16` / `XIVPHKS_p16` / `XIVPHKS_SHIFT_p16` 的
`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`，三件 `#check`
新旧逐字节同。LA9 公开化**按编排者指示未开工**（侦察见 §5）。

## §1 新模块内容清单

文件：`lean/Kepler/Text/XivphksKit.lean`（873 行，其中迁入段 832 行；
SHA256 `b8ffa3e77c4e055a14f6393d06eff0ccd5c4f70ac9bd8d43dc28343c0ff72e6a`）

- import 面（6 行）：
  `Kepler.Text.LocalAuto5`、`Kepler.Text.LocalAuto7`、
  `Kepler.Text.TopologyFan`、`Kepler.Geom.Aff`、`Kepler.Geom.Azim`、`Mathlib`。
- `set_option maxHeartbeats 5000000`（与 LA16 原设置一致）、
  `namespace Kepler.Text`、`open Kepler.Geom Set Classical`。
- 声明（29 个，全部保持原名，含 `_p16` 后缀；内容逐字来自 LA16 523–1354 行）：
  - cross3/dot3 代数 kit（16 个 `private theorem`）：
    `w13_cross3_add_left/right`、`w13_cross3_smul_left/right`、
    `w13_cross3_self`、`w13_cross3_neg_left`、`w13_cross3_anticomm`、
    `w13_cross3_cross3`、`w13_dot3_add_left/right`、`w13_dot3_smul_left/right`、
    `w13_dot3_comm`、`w13_dot3_sub_left`、`w13_cross3_dot_self_left`；
  - 共线/三重积与 sine-of-azim kit（10 个 `private theorem`）：
    `w13_exists_smul_of_collinear3_zero`、
    `w13_cross3_eq_zero_of_collinear3_zero`、
    `w13_triple_eq_zero_of_collinear3_zero_left`、`w13_triple_cyclic`、
    `w13_triple_eq_zero_of_collinear3_zero_right`、
    `w13_cexp_cos_re`、`w13_cexp_sin_im`、
    `w13_sin_azim_eq_pos_mul_triple`、`w13_sin_pos_iff_triple_pos`、
    `w13_sin_neg_iff_triple_neg`、`w13_fsqkwkk_origin`；
  - 公版（3 个）：
    `FSQKWKK_p16`（HOL `FSQKWKK`）、`XIVPHKS_p16`（HOL `XIVPHKS`，
    Lemma 7.143）、`XIVPHKS_SHIFT_p16`（HOL `XIVPHKS_SHIFT`）。
- 新模块 `grep -c sorry` = 0；未新增/搬移任何 sorry。

## §2 LA16 删除面逐行

`la16_refactor.patch`（相对开工工作树；已验证与 HEAD `92cfd2ae`/`59701272`
的 LA16 字节相同）为 `+22 / −842`。删除面分三类，逐行可核对：

1. **832 行被搬移代码**：base 文件 523–1354 行（`/-! ## Section B: XIVPHKS.hl`
   到 `exact (main k j hj1 hjk).2`）。这 832 行与 `sectionB.txt`
   **字节相等**（verify.log A1 = True），并与新模块内 832 行**字节相等**
   （verify.log A2 = True）。无需逐行重列，`la16_refactor.patch` 与
   `sectionB.txt` 即逐行对照；另由声明集比对确认 LA16 减少的 29 个声明
   **全部 29 个**出现在 kit 中（verify.log C：`all in kit: True`，
   `new decls added to LA16: []`）。
2. **11 行过时注释**（同 diff 内重写为新注释，非声明）：
   - 文件头 FILE MAP 2 行（原 `Section B (XIVPHKS): FSQKWKK_p16, ...`），
     改为“moved verbatim to `Kepler.Text.XivphksKit`”；
   - 文末 Coverage note 9 行（原把 `FSQKWKK/XIVPHKS/XIVPHKS_SHIFT` 列为
     sorried 且计数 16），改为移入 Proved 列表并更新计数。
   diff 统计的 −842 = 831（hunk3；其中 1 行空行被 diff 对齐为上下文）+ 2 + 9。
3. **新增行 22** = `import Kepler.Text.XivphksKit` 1 行（hunk2）+ 指路注释
   7 行（hunk3；8 行文本中有 1 空行与旧空行被 diff 对齐）+ 文件头注释 3 行
   （hunk1）+ 文末 Coverage note 11 行（hunk4）。
4. 声明名不消失：`#check` 新旧（旧 LA16 olean vs 新 kit）三件输出
   **逐字节相同**（`logs/check_old.log` 与 `logs/check_new.log` diff 为空，
   `CHECK_BYTE_IDENTICAL`）。语句未改一字。

## §3 无环论证

- kit 的 import 面闭包（`probes/closure.py`，`logs/closure_scan.log`）：
  - `LocalAuto5`：70 个模块，不含 LA14/LA16/LA27/LA9；
  - `LocalAuto7`：79 个模块，不含 LA14/LA16/LA27/LA9；
  - `TopologyFan`：19 个模块，不含上述；
  - `Geom.Aff`：7 个；`Geom.Azim`：5 个；均不含上述。
- 因此 `La14 → XivphksKit` 无环（LA14 已 import LA5/LA9，不含 LA7；
  经 kit 还顺带获得 `AZIM_DIHV_SAME_STRONG`）。
- LA16 → kit 方向单向；kit 闭包不含 LA16。LA16 原本的
  `LocalAuto16 → LocalAuto27 → LocalAuto14` 路径保持不变，但 kit
  不经该路径，故新消费者从 kit 取件时不成环。

## §4 验证记录

| 项 | 结果 | 日志 |
|---|---|---|
| `XivphksKit` standalone `lake env lean` | RC=0（仅 linter warnings） | `logs/kit_c1.log` |
| kit 产出 olean（`-o .lake/build/...`，供 LA16 import） | RC=0 | `logs/kit_c2.log` |
| LA16 standalone `lake env lean`（import 新 kit） | RC=0 | `logs/la16_c3.log` |
| LA16 own-sorry | 11（`declaration uses sorry` 恰 11 条） | `logs/la16_c3.log` |
| kit sorry | 0 | `logs/verify.log` G |
| `#print axioms`（时/kit 两侧） | 三件均 `[propext, Classical.choice, Quot.sound]` | `logs/kit_axioms.log`、`la16_c3.log` |
| `#check` 三件新旧 | 逐字节同 | `logs/check_{old,new}.log` |
| patch 对 HEAD 树 apply-check | OK，且应用后与当前文件 identical | 本报告 §2 |
| 无环闭包扫描 | 全部 False | `logs/closure_scan.log` |

注：`la16_c1.log`/`la16_c2.log` 为过程失败记录（c1：kit olean 尚不存在；
c2：指路注释漏写 `-/`），均已修复，最终以 c3 为准。

## §5 LA9 公开化结果（本轮未做）

按编排者中途指示“LA9 公开化若未开始就跳过”，**本轮未改动 LA9 任何一行**。侦察记录：

- LA9 私有件：`lean/Kepler/Text/LocalAuto9.lean:631`
  ```
  private theorem fw5_continuousAt_dihV (a b c : V3)
      (hab : ¬ Collinear ℝ ({0, a, b} : Set V3))
      (hac : ¬ Collinear ℝ ({0, a, c} : Set V3)) :
      ContinuousAt (fun q : V3 × V3 × V3 => dihV 0 q.1 q.2.1 q.2.2) (a, b, c)
  ```
- LA14 **已经** `import Kepler.Text.LocalAuto9`（LA14:61），故在 LA9 内加一个公版
  转发（不改私有件）后 LA14 可直接消费；LA9 闭包不含 LA14/16/27（同上扫描），
  无环。
- 建议下一波公版名：`REAL_CONTINUOUS_ATREAL_DIHV_COMPOSE`，体为
  `fw5_continuousAt_dihV a b c hab hac`（一行转发）。本轮未落库。

## §6 预算自报

约 50 次工具调用、约 35 分钟；自有并发 ≤2；未运行 `lake build`、`auto_gate.sh`
或官方地图仪器。2-strike 记录 1 次：指路注释漏 `-/` 导致 LA16 一次编译失败，
一次修复后全绿。

## §7 风险与纪律声明

- **纪律事件（如实声明）**：本轮直接把改动落在主仓工作树
  （`M lean/Kepler/Text/LocalAuto16.lean` + 新文件
  `?? lean/Kepler/Text/XivphksKit.lean`），未使用 `/tmp` 隔离施工后搬运；
  施工副本同时保留在 `/tmp/la14-shared-w16/`。编排者已指示不回滚、按主仓
  工作树验收（新文件按 intent-to-add 处理）。
- **HEAD 飞行**：开工 HEAD `f507e34e`（当时 LA16 的 w14 改动尚未提交）；
  工作中 w14 落库为 `92cfd2ae`，随后对表提交 `59701272`。已核对：
  `git show 92cfd2ae:...LocalAuto16.lean` 与 `git show 59701272:...` 均与
  本车道 base 快照**字节相同**，故 `la16_refactor.patch` 对当前 HEAD 树
  apply-check 通过且复现当前文件（`REPRODUCED_IDENTICAL`）。
- **工作树他车道改动**：`M lean/Kepler/Text/LocalAuto34.lean` 为 la34-w9
  在飞改动，非本车道，未触碰。
- 本车道在 `.lake/build/lib/lean/Kepler/Text/XivphksKit.olean` 留下了 olean
  构建产物（未跟踪、构建目录），供 LA16 standalone import；官方 `lake build`
  会正常重建。
- LA16 的 11 条既有 sorry 与 NEEDS 注释原样保留；kit 未新增/搬移 sorry；
  三件公版语句逐字冻结，`_p16` 名不变，下游 import LA16 仍可无感使用。

## §8 产物位置

`~/c17_backup/lane_snapshots/la14-shared-w16/`

- `DELIVERY.md`（本文件）
- `XivphksKit.lean`（新模块最终全文）
- `LocalAuto16.lean`（LA16 最终全文）
- `LocalAuto16.base.lean`（开工 base，与 HEAD 字节相同）
- `sectionB.txt`（被搬移 832 行原文）
- `la16_refactor.patch`（+22/−842，已 apply-check）
- `logs/`：`kit_c1`、`kit_c2`、`la16_c3`、`check_old`、`check_new`、
  `kit_axioms`、`closure_scan`、`verify`、`final_status`
- `probes/`：`closure.py`、`verify.py`、`make_la16.py`、`update_comments.py`、
  `ProbeOld.lean`、`ProbeNew.lean`、`ProbeAxioms.lean`

最终 git status（HEAD `59701272`）：

```
 M lean/Kepler/Text/LocalAuto16.lean
 M lean/Kepler/Text/LocalAuto34.lean      (la34-w9，非本车道)
?? lean/Kepler/Text/XivphksKit.lean
```

最终 SHA256：
`XivphksKit.lean` `b8ffa3e7…2e6a`；
`LocalAuto16.lean` `77ee1cd2…30db`。
