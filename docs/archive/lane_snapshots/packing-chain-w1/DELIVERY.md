# DELIVERY — packing-chain-w1 (Lean 4.36 Wave 1-B)

- 车道：`packing-chain-w1`
- 基线：主仓 `~/repos/kepler-conjecture-lean4` @ `8de76453`（主工具链 4.32.2）；
  车道期间编排者 docs-only 推进到 `f9ba8cba`（`8de76453` 仍是祖先，patch 范围四文件保持 pristine，
  `git apply --check` 在 `f9ba8cba` 上复验 RC=0）。
- 工作副本：`/tmp/packing-chain-w1/repo`（rsync 复制式，排除 `.lake`/`.git`；无 symlink）
- 主仓 tracked 文件：**本车道零写入**（只读；`git status` 里出现过的 `docs/*`、`lean/Kepler/Assembly.lean`
  改动均来自本车道之外的并发进程，见 §6 备注；patch 范围四文件全程 pristine）
- 无 commit / 无 push / 无 subagent / 无联网 / 无 `lake build` / 无 `auto_gate.sh` / 无地图仪器

## 1. 改动清单（4 hunks / 3 文件，全部 proof-body）

| 文件:行 | 改动 | 类别 |
|---|---|---|
| `lean/Kepler/Text/PackingAuto6.lean:1251` | `(fun k => …)` → `(setOf (fun k => …))`（补右括号 `:1256`） | proof-body（`NUMSEG_SUBSET_INDUCT` 的谓词参数） |
| `lean/Kepler/Text/PackingAuto6.lean:1795` | `simp [Equiv.Set.image_apply]` → `rfl` | proof-body |
| `lean/Kepler/Text/PackingAuto7.lean:3275` | `rfl` → `try rfl` | proof-body |
| `lean/Kepler/Text/PackingAuto8.lean:295` | `(setOfList xl -ᵥ setOfList xl)` → `Set.image2 (fun p q : V3 => p -ᵥ q) (setOfList xl) (setOfList xl)` | proof-body（局部 `have hgens` 的类型，不在声明陈述中） |

- `PackingAuto14.lean`：**未改动**（4.36 无法起编，见 §3）。
- patch：`patch.diff`（`a/lean/… b/lean/…` 双侧；`git apply --check` 在主仓与基线树均 RC=0）。
  SHA256 = `2a2ddcfbc730102355718b7f7ceb1380e864308c442c37d394f0c433295cd9d4`（全量见快照 `SHA256SUMS`）。
- 声明陈述零改动；无新增 `axiom`/`sorry`/`admit`/`native_decide`；未动 `maxHeartbeats`/`maxRecDepth`/`debug.skipKernelTC`。

## 2. 双版本验证（除刻意复现与 §3 BLOCKED 外，全部 RC=0 / error=0）

| 目标 | 4.32 | 4.36 |
|---|---|---|
| PackingAuto6（18） | RC=0, 0 err, 40.44 s, 6.03 GB | RC=0, 0 err, 24.52 s, 6.14 GB |
| PackingAuto7（19） | RC=0, 0 err, 22.78 s, 6.07 GB | RC=0, 0 err, 33.05 s, 6.16 GB |
| PackingAuto8（本车道修） | RC=0, 0 err, 5.12 s, 5.69 GB | RC=0, 0 err, 4.16 s, 5.85 GB |
| PackingAuto8（修前复现） | — | RC=1, `:295:18 synthInstanceFailed: VSub ?m (Set V3)`，6.26 s, 5.84 GB |
| PackingAuto14（4.36） | （4.32 旁证 RC=0, 48.68 s, 6.09 GB） | **RC=1，缺 `Kepler.Text.PackingAuto12` olean（首个缺失模块）** |

公理对照（`#print axioms` / 私有走 `collectAxioms` 后缀探针）：**全部 = `[propext, Classical.choice, Quot.sound]`**，
与原 4.32 olean、与 4.36 新 olean 三方一致。唯一含 `sorryAx` 的是 `Kepler.Text.YIFVQDV`
（Auto7 既有 sorry，orig/patched/4.36 完全相同，非本车道引入）。明细见 `Evidence.md` §4/§6。

Auto8 的修法另附机器佐证（`Evidence.md` §4.2）：4.36 下两侧显式标注
`((s : Set V3) -ᵥ (s : Set V3))` **仍**报同一 `VSub ?m (Set V3)` 实例错（neg_annot 探针 RC=1）；
而 `s -ᵥ s = Set.image2 (fun p q : V3 => p -ᵥ q) s s` 在 4.36（开 `open scoped Pointwise`）与
4.32 均 `rfl` 通过 ⇒ 替换式 = instance 定义展开，双版本 defeq。

## 3. PackingAuto14 @4.36 — BLOCKED（缺上游 olean，按工单停手）

- pool436（prepend）已有 4.36 的 2/5/6/7/8/Polytope，但**没有 PackingAuto10/11/12**。
- 直编 4.36 的机器报错（原文）：
  `Kepler/Text/PackingAuto14.lean:57:0: error: object file '/tmp/packing-chain-w1/pool436/Kepler/Text/PackingAuto12.olean' of module Kepler.Text.PackingAuto12 does not exist`
- **第一个缺失模块 = `Kepler.Text.PackingAuto12`**；其自身 import 的 `PackingAuto10`/`PackingAuto11`
  同样不在 4.36 pool（即 Auto12 也起不了编）。按工单不绕、不自行铺 10/11/12。
- 因此 **Auto14 的 11 处 `Equiv.ofBijective_apply` 在 4.36 下是否需改动 = UNRESOLVED（未测到 elaboration）**，
  不能写成“无需改动”。
- 旁证：4.32 下用本车道产出的 patched pool432（Auto6/7/8 新 olean）直编 Auto14：RC=0, 0 err,
  48.68 s, 6.09 GB ⇒ 本车道的 3 处 proof-body 改动对 4.32 下游无破坏。

## 4. 车道纪律执行记录

- 池：`pool432` = 主仓 `.lake/build/lib/lean/Kepler/` 的复制式副本（9,352 olean）+ 本车道 4.32 新件；
  `pool436` = `lean436-blockers-w1/pool436candidate` 的复制式副本（99 olean）+ 本车道 4.36 新件。
  两池 `find -type l | wc -l` = **0**。主仓 `.lake` 仅读。
- 踩坑并已按 §7.1-19 修正（供后续车道复用）：pool 作为 LEAN_PATH **首个含 `Kepler/` 的 entry 会独占解析**，
  只放单个 olean 会报 `object file '<pool>/Kepler/Text/<Dep>.olean' … does not exist`；
  pool 必须是完整 `Kepler/` 树。另：主仓 `.lake/…/Kepler/LP/W6Align/W6Align` 是历史自指 symlink，
  复制进池后已删除（未跟链、未改主仓）。
- 并发：同一时刻只跑 1 个 lean；每编译前 `source ~/c17_backup/orch_guard.sh && guard_wait`；
  全部 `nice -n 19`；驱动脚本无 `exec` 且内嵌 `[ "$PPID" = 1 ] && exit 90`。
  实测 guard 放行时全局 lean 数 = 0–1（另一条车道 `planarity-split-w1` 的 lean 偶发在跑，未干预）。
- 峰值 RSS 6.16 GB（单进程），远低于 24 GB 总闸。

## 5. 交付内容

```
/tmp/packing-chain-w1/
  patch.diff              # 3 文件 / 4 hunks
  DELIVERY.md             # 本文件
  Evidence.md             # 机器证据（原文日志行、公理输出）
  logs/                   # 全部编译/探针日志（含 §Evidence-7 列出的作废尝试）
  probes/                 # 公理探针与根因佐证探针源文件
  run_lean.sh run_probe.sh probes_round1.sh probes_round2.sh   # 驱动（无 exec、guard、孤儿自检）
  patched-sources/        # 本车道 4 个文件的成品副本（仅参考，patch 为准）
SHA256SUMS                # 快照根
```

## 6. DIFFERS / UNRESOLVED

- **DIFFERS: 无**（3 处改动均为 proof-body 等价改写，陈述与公理集不变）。
- **UNRESOLVED-1**：PackingAuto14 @4.36 未编译（首个缺失 `Kepler.Text.PackingAuto12`），
  11 处 `Equiv.ofBijective_apply` 的 4.36 行为未测。适用范围仅“当前 4.36 固定 LP + 当前 pool436”，
  不构成对 Auto14 或其证明路线的任何否定。
- **UNRESOLVED-2**：PackingAuto10/11/12 的 4.36 适配不在本工单范围（未尝试，未判否）。
- 备注（不作为拒绝理由）：车道期间主仓出现本车道之外的改动——18:24 两处 docs 修改
  （随后被编排者以 `d060b1c3`/`2e193888`/`f9ba8cba` 三笔 docs commit 收编）、以及
  `lean/Kepler/Assembly.lean` 的一处 M（18:31 观察到，非本车道产物）。本车道对主仓零写入，
  交付文件与这些改动不重叠。

## 7. 落库步骤（给编排者）

1. `cd ~/repos/kepler-conjecture-lean4 && git apply --check /tmp/packing-chain-w1/patch.diff`（已验 RC=0）
2. `git apply /tmp/packing-chain-w1/patch.diff`
3. 闸：`cd lean && bash scripts/auto_gate.sh Kepler/Text/PackingAuto6.lean GLTVHUM_lemma1`
   （及 Auto7/Auto8 对应声明；注意 §4 roots 步已禁用，只认模块 build + 岛协议 + 亲跑 `#print axioms`）
4. 公理探针可复用 `probes/disc_Auto{6,7,8}.lean`（导入模块 + `#print axioms` + 私有后缀 `collectAxioms`）。
