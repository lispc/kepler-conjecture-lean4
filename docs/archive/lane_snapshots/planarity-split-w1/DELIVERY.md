# DELIVERY — `planarity-split-w1`

车道：Lean 4.36 升级 Wave 1-A · `Text.Planarity` 5M heartbeats 闭环
基线：主仓 `8de76453`（主工具链 4.32.2）；工作副本 `/tmp/planarity-split-w1/repo`（`rsync` 复制式，主仓 tracked 零改动）
交付者：ZCode 车道 agent；日期 2026-11-26

## 0. 结论（一句话）

`lean/Kepler/Text/Planarity.lean` 在 **不改动 `azim_cone_of_combo` 签名/陈述、不改 `maxHeartbeats`
（仍为第 24 行的 5,000,000）、不新增任何公理/sorry/native_decide** 的前提下，**4.32 与 4.36 双版本
RC=0 / `error:`=0**；公理三路对照（原 4.32 / 候选 4.32 / 候选 4.36）逐条一致，全集 =
`[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。

## 1. 根因（机器证据）

`azim_cone_of_combo` 单体声明的 elaboration 成本在 4.36 下 **6,582,885 heartbeats**
（`#count_heartbeats in`，4.36 实测：`logs/probe_orig_436.log:27`），超出文件第 24 行
`set_option maxHeartbeats 5000000` 的 1.32 倍 ⇒ 5M 下 timeout；提高上限到 20M 才能过
（前任车道 `logs/planarity_hb20M_file_436.log`：253.15 s / RC=0）。

拆分后同一组声明的总成本降到 **240,127**（6 条声明 + 调度体之和），最大单声明 **233,573**（4.67% of 5M，21× 余量）。
关键点：成本不是可加的——单体声明里 `linear_combination`/`linarith`/`simp only` 面对的是
含 `set θv` 局部定义与 ~30 条假设的大上下文，逐块隔离后每块回落到十万量级。

## 2. 改动（只此一个文件）

`lean/Kepler/Text/Planarity.lean`（补丁：**新增 245 行 / 删除 170 行 = 净 +75 行**；被替换的声明区域为
主仓 1805–2007 行 → 候选 1805–2080 行；区域外另有前任 2 处单点适配，第 3 处 `congr 1` 修在
替换区域内部、已保留）：

| 新 private 声明 | 旧行→新行 | 4.36 heartbeats | 4.32 heartbeats |
|---|---|---|---|
| `sin_sub_combo1` | 新增，1806 | 230 | 82 |
| `sin_sub_combo2` | 新增，1814 | 200 | 82 |
| `azim_combo_frame` | 新增，1824 | 2,184 | 752 |
| `azim_combo_axis_false` | 新增，1868 | 1,716 | 240 |
| `azim_combo_off_align` | 新增，1920 | 1,869 | 360 |
| `azim_combo_off_bounds` | 新增，1981 | 233,573 | 162 |
| `azim_cone_of_combo`（**签名/陈述逐字不变**，只重写证明体） | 2067 | 355（调度体） | 314 |

心跳数字来源：`probe/Split3.lean` 探针模块（证明体与交付文本逐字相同，仅 `cexp_*` 私有名加了 `_p`
后缀），`#count_heartbeats in` 实测；原始日志见 `Evidence.md` §3。4.32 一列是信息性对照，
验收线只有 4.36@5M。

拆分切点（对应工单指定的两组）：
- **表示层**（`hzline`/`k1`/`k2`）= `azim_combo_frame`；三角恒等式 `trig1`/`trig2` 提为
  `sin_sub_combo1`/`sin_sub_combo2`；`hE1`/`hcon`/`linarith` 收口 = `azim_combo_off_bounds`。
- 两个分支各自独立：在轴分支 `azim_combo_axis_false`（结论 `False`），离轴分支
  `azim_combo_off_align`（相位对齐 + `e1`/`e2`）+ `azim_combo_off_bounds`（E1/E2 + 区间）。
- 证明体级别的死代码顺带删除：`hp1`/`hp2`（`axis_perp` 结果）、`hwrep`/`hvrep`
  （`rep_of_zOf` 结果）在原体中声明后从未使用；删除不涉及任何陈述。
- 附带保留前任 3 处 4.36 源适配（本补丁已内含，`11-planarity-436-elab.diff` 可视为被取代）：
  `:83` lambda 显式标注 `(y : V3)`；`:860` 全组件显式 `(({v, w} : Set V3) ∩ …) = ((∅ : Set V3))`；
  `:1977 → 新 2035` `congr 1` → `conv_lhs => rw [show …]`。

## 3. 双版本编译（2/2 PASS）

| 目标 | 命令要点 | RC | `error:` | wall | 峰值 RSS |
|---|---|---|---|---|---|
| 候选 4.32 | `lean -M 16384 -j 1 -o pool432/Kepler/Text/Planarity.olean` | **0** | **0** | 34.71 s | 3.30 GB |
| 候选 4.36 | 同上，toolchain 4.36.0，文件自带 5M（未临时调高） | **0** | **0** | 34.54 s | 3.32 GB |

日志：`logs/cand_split_432.log`、`logs/cand_split_436.log`（含完整 LEAN_PATH 与 `/usr/bin/time -l`）。

下游可加载性（接口未变，非全树构建）：
- `Kepler.Text.VectorAngleLemmas`（直接 `import Kepler.Text.Planarity`）在 4.32 与 4.36 下
  对新 olean 均 RC=0（`logs/downstream_vecangle_432.log` / `_436.log`）。

## 4. 公理三路对照（3/3 PASS）

探针：`probe/Ax_orig432.lean`、`probe/Ax_cand432.lean`、`probe/Ax_cand436.lean`
（105 条公开定理逐条 `#print axioms`；私有声明由 `probe/DiscoverPriv.lean` suffix 发现后按
`#print axioms` 同款 `collectAxioms` + 同格式输出）。日志：`logs/ax_orig432.log`、
`logs/ax_cand432.log`、`logs/ax_cand436.log`；比对脚本输出见 `Evidence.md` §4。

- 105 条公开定理：三路 **逐条一致**，全部 `[propext, Classical.choice, Quot.sound]`。
- 私有 `azim_cone_of_combo`：三路一致 `[propext, Classical.choice, Quot.sound]`。
- 6 条新 private 声明：4.32 / 4.36 均为 `[propext, Classical.choice, Quot.sound]`。
- 三路出现过的公理并集 = `{propext, Classical.choice, Quot.sound}`；**无 `sorryAx`**、无
  `native_decide` 公理、无其它非标准公理。

## 5. 边界与合规

- 未改任何既有声明的签名/陈述；`azim_cone_of_combo` 的 6 行签名+陈述与 HEAD 逐字相同（见 patch 上下文行）。
- 未改 `maxHeartbeats` / `maxRecDepth`（文件内 `set_option` 仍只有第 24 行一条）。
- 未新增 `axiom`/`sorry`/`admit`/`native_decide`/`debug.skipKernelTC`；未改 import 面。
- 主仓 tracked 零改动（`git status --porcelain` 0 行）；未 commit/push；未建 subagent；未联网；
  未跑 `lake build`/`auto_gate.sh`/地图仪器/证书农场/`lake update`；无 symlink（池内继承的
  1 条主仓 `.lake` 自指链接已删除，见 Evidence §5）。
- 同一时刻仅 1 个 lean；全部 `nice -n 19`、`-M 16384 -j 1`；驱动 `probe/run_lean.sh` 无 `exec`，
  内嵌 PPID=1 孤儿自检 + 三槽信号量 + `orch_guard`。
- 诊断期用过 `#count_heartbeats`（探针文件，不进交付）与临时 `-o` 诊断池；**交付文件保持 5M**。

## 5.1 HEAD 漂移（如实记录）

本车道开工时主仓 HEAD = `8de76453`；收线时已由编排者推进到 **`0a7d55cb`**
（`Docs: Wave 1-B/C landings and GoodList drift localization`）。该区间内 `lean/Kepler/**/*.lean`
只改了 4 个文件：`Assembly.lean`、`Text/PackingAuto6/7/8.lean` —— **均不是 `Planarity` 的依赖**
（Planarity 只 import `Kepler.Text.TopologyFan` 与 `Kepler.Geom.Coplanar`；PackingAuto* 是 Planarity
的下游）。`git diff 8de76453 0a7d55cb -- lean/Kepler/Text/Planarity.lean` 为空；
`git apply --check patch.diff` 对 **新 HEAD `0a7d55cb`** 复检 **RC=0**。

## 6. 落库指引

```
# 在基线 8de76453 上（主仓根）
git apply --check /tmp/planarity-split-w1/patch.diff   # 本车道已实测 PASS
git apply /tmp/planarity-split-w1/patch.diff
# 编排者闸（§5 流程）：auto_gate 的 Text roots 全量构建步禁用，只认模块 build + 岛协议 + 亲跑 #print axioms
```
`patch.diff` 双侧 `a/lean/... b/lean/...`，只含 `lean/Kepler/Text/Planarity.lean` 一个文件，
3 个 hunk（`@@ -80,7 +80,7 @@`、`@@ -857,7 +857,8 @@`、`@@ -1801,208 +1802,282 @@`）。

## 7. DIFFERS / UNRESOLVED

- **DIFFERS（列级，语义等价）**：证明体拆分产生的 7 条新 private 常量（6 条新声明 +
  `azim_combo_frame._abel_1_1` 辅助），均为 `private`，不进入任何公开接口；公开面（105 定理 +
  签名）逐字不变。**无陈述改动、无定义改动 ⇒ 不触发 SF / DEF-FIX 通道**。
- **DIFFERS（器级，不影响验收）**：私有声明在 olean 中的 mangled 下标因文件内私有计数变化而
  平移（仅此类名变化）；全库 grep 确认无任何模块引用 `_private.Kepler.Text.Planarity.*`。
- **UNRESOLVED**：无。5M + 双版本 + 公理三路全部满足。
- 备注（非本车道职责）：4.36 全库切换仍受 `GoodList` Decidable 实例漂移等阻塞项影响
  （见 `lean436-blockers-w1/STATUS.md`），本车道只闭环 `Text.Planarity` 一件。
