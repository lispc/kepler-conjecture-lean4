# DELIVERY — lane `iyouobf-hl23-assembly-w1`

> 车道：hL23 值槽的**最后一段**——34 叶 B&B 全量 + 表达式桥 + 装配 + `Nli.lean`
> 接线，把 `nliTskIYOUOBFsharpv2` 从 `sorry` 闭成真证（SORRIED −1）。
> 工作目录 `/tmp/iyouobf-hl23-assembly-w1`；快照
> `~/c17_backup/lane_snapshots/iyouobf-hl23-assembly-w1/`。
> 工具链：Lean 4.32.2（`lean/.lake` 池复制式 island，0 symlink）；单 Lean /
> `nice -n 19` / 无 `lake build` / 无 auto_gate / 无地图仪器。
> 基线 = 编排者落库后的 HEAD（`7458413ab` → 现值 `e512975a3`；`Nli.lean` 的接线上下文未变，
> 两基线文件 = 原 `6bf2690b7` + 已落库的 `AtanHalf.lean` / `Hl23Leaf2.lean`；本 patch
> **不含**这两个基线文件；其 SHA256：
> `AtanHalf.lean 545916c4…c241358df0`、
> `Hl23Leaf2.lean eb2b3dac…60b0e2e2d9`）。主仓 tracked/untracked 零改动
> （成品只经 patch 交付）。

## §0 一句话判词

**hL23 闭环**：`Hl23Fun`（359 节点证书 DAG 的闭式桥）→ `Hl23Align`（359 形状 +
`FoldPS` 折叠）→ 34 叶（33 新发射 + 复用已验 `Hl23Leaf2`，每叶 `decide +kernel`，
min slack **+1.198e-3**，全部 tag 10）→ `Hl23Root`（`PosTree6` 34 叶覆盖 +
`coversB := rfl` + 端点包含）→ `hl23_bank : bank_TSKAJXYIYOUOBFsharpv2`
（`IysSlotsCond.bank_TSKAJXYIYOUOBFsharpv2_of_l23 hL23`）→ `Nli.lean` 1 行接线
（`:= Kepler.Text.Hl23Root.hl23_bank`）。全链 axioms 标准三、零 `sorryAx`。

## §1 Phase 0：桥路线选择（详见 `BRIDGE_DECISION.md`）

两条路线对比，**选 (b) 生成式**：

| | (a) TM-hull `IExpr` 复用 | (b) 生成式（本车道） |
|---|---|---|
| 桥 | 有界探针：重放落库 `tsk_eval` 的 166 KB 重 `dsimp` = **5.62 s / 5.73 GB, rc=0**（PASS） | **实测已证**：`Hl23Fun.lean` **10.9 s / 5.92 GB**，标准三 |
| 证书 | 需新发射 halfatn4 变体 base（~400–500 KB）+ 从头打 `checkPosTMHullC` 覆盖网（旧 rung-128 表示已被 `tsk-l23-reemit-w1` 判死：748 条带 / 403 叶中 172 叶 kernel 假） | 34 叶 B&B 表**已存在**（tight-atan 快照），单叶已验；零 checker 改动 |
| 风险 | 表示层重打 + replica 对表 + 叶数未知 | 纯生成；商 62 DAG 节点 / 104 节点树 |
| 决定 | 否（桥 PASS 但证书层被 reemit-w1 的表示墙支配） | **是** |

探针证据：`logs/probe_tskeval.{progress,time,out}`。

## §2 桥：`Hl23Fun.lean`（纯新增，桥本体）

359 节点证书 DAG 的树展开 **205,162 节点**（6 个 `halfatn4` 链被 18 处 dih 复用），
不能整体 `rw` 展开。本文件把 DAG 在 **8 个原子**处折叠：

| 原子 | 个数 | 子树树大小 | 桥法 |
|---|---:|---:|---|
| dih（`16*atan(halfatn4 t)`） | 6 | 11,100 / 11,748 / 11,586（×2） | `AtanHalf.atan_halfatn4_eq` + `halfatn4` 7k 节点 defeq（`hl23_halfatn_eq` ×4）+ base-t `ring`（133–141 节点） |
| `deltaX`（volY） | 1 | 87 | `ring` |
| `lmfun(y4/2)` | 1 | 7 | 展开 + 商侧 `ring` |

- 商：**62 个 DAG 节点 / 104 节点树**（`simp only` 展开到 8 原子，再逐个原子写）。
- 6 个 dih lemma：`dihY tuple = π/2 + atan (bridge arg)`，经
  `T11Pilot.Common.atn2_eq_arctan` + `div_eq_mul_inv` + `hl23_two_two`；
  每个 dih 的 sqrt 因子按 AST 折叠（`(4*(x0*x0))` 或 `16`）。
- 桥终式 `Fcert_eq_target`：商展开 + 6 `hl23_atom_*` + `hl23_delta_atom` +
  `hl23_lm_atom` + `gamma4fgcy` 展开 + 6 `hl23_dih_*` + 3 条 `lmfun` 分支
  （`linarith`）+ `ring_nf`。

实测（`logs/hl23fun.{time,out}`）：**rc=0，10.92 s wall，5.92 GB peak**（带 `#print` 的最终源 `logs/hl23fun_final.*`：9.69 s / 5.92 GB）；
`#print axioms`（探针日志 `logs/probe2ax.out` + 文件尾）：
`Fcert_eq_target / hl23_dih_A / hl23_atom_A / hl23_base_A` 全部
`[propext, Classical.choice, Quot.sound]`。

## §3 折叠对齐：`Hl23Align.lean`（纯新增）

- `ps0..ps358`（每节点 `PShape6`）、`spList`、`templateShapes`、`sp k = spList.drop k`；
- `accK : Nat → List ((Fin 6 → ℝ) → ℝ)`（`accK k = [f_{k-1},…,f0]`，359 方程 + catch-all）；
- 359 条 `hstp{k} : fStepPS (accK k) ps{k} = some f{k} := rfl`；
- 359 条 `g{k}` + 平衡 `Eq.trans` 树 → `hfoldPS : FoldPS fStepPS spList [] = some (accK 359)`；
- `leaf_target_pos`：形状匹配 + `checkNLI6` 通过 + 根盒 `sub` 界 ⇒
  `∀ x ∈ box, 0 < targetFun x`（经 `leaf_ff_pos` + `Fcert_eq_target`）。

实测：**rc=0，31.9 s / 6.65 GB**；`hfoldPS` / `leaf_target_pos` 标准三。

## §4 34 叶（Phase 1）

- **33 个新发射叶** `Hl23Leaf{0,1,3..33}.lean`：每叶 359 节点（首节点 = 前置零），
  4 端点定理 + `mkCtx` + `hl23l{i}Check : checkNLI6 preC cert = true := by decide +kernel`
  + `hl23l{i}_target`；450 行/叶。
- **leaf 2 复用已落库 `Hl23Leaf2.lean`**（tight-atan 基线，含 3 个负控
  `NegSign`/`NegPush`/`NegAtan5`（坏 atan 参数），全部 `= false`）；节点与重生成
  逐字段一致（首 359 行对表 0 mismatch）。
- min slack **+1.198e-3**（leaf 2，发射器 1e-12 网格语义；次低 leaf 26 +2.491e-3、
  leaf 8 +2.519e-3；最高 leaf 13 +2.090e-2），全部 tag 10。
- 实测（`logs/hl23leaf*.{time,out}`，串行）：leaf 0 62 s，campaign（32 叶，
  12:49:18–13:18:35）**29.3 min**，avg **54.9 s**（min 44 / max 66），每叶
  ~10.4–11.2 GB；逐叶 `rc=0`；`Check=[propext]`、`target=标准三`（29+ 份打印全绿）。

## §5 装配：`Hl23Root.lean`（纯新增）

- 34 叶 B&B 树（从 tight-atan 的 34 叶表**重建** B&B 分裂树：33 内部节点，
  每节点 = `Box6` 的精确一维切分）；
- `hl23Tree : PosTree6 (fun x => 0 < targetFun x)` + `hl23Tree_coversB := rfl`
  （67 节点一次性 kernel 归约）；
- `root_pos : ∀ x, b0.mem x → 0 < targetFun x`（`PosTree6.covers_point`）；
- `hL23`：`2hplus ≤ y1 → y1 ≤ √8 → 2.05 ≤ y4 → y4 ≤ 2·hminus →
  0 < gamma4fgcy y1 2 2 y4 2 2 lmfun`。
  **U5 已补**：`√8 ≤ 2828427124747/10^12`（`sqrt_sq` 平方）+ `2·hminus ≤ 2.46352`
  （`nb17_two_hminus_bounds`）+ `2hplus = 2.6508`（`iys_two_hplus`）；
- `hl23_bank : bank_TSKAJXYIYOUOBFsharpv2 := bank_TSKAJXYIYOUOBFsharpv2_of_l23 hL23`。

- **实测**：`Hl23Root.lean` rc=0，5.72 s / 6.84 GB（`logs/hl23root.*`）；
  `hL23` / `hl23_bank` axioms：
```
'Kepler.Text.Hl23Root.hL23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Hl23Root.hl23_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## §6 `Nli.lean` 接线（1 行 + 1 import）

```diff
+import Kepler.Text.TaylorCert.Hl23Root
...
-theorem nliTskIYOUOBFsharpv2 : bank_TSKAJXYIYOUOBFsharpv2 := sorry
+theorem nliTskIYOUOBFsharpv2 : bank_TSKAJXYIYOUOBFsharpv2 :=
+  Kepler.Text.Hl23Root.hl23_bank
```

陈述/定义零改动；`nliTskIYOUOBFsharpv2` 的 FQN 与类型不变。

## §7 验收（`#print axioms` 原文）

七槽 + 条件 bank（改动前即在库，`logs/slotax.out`）：
```
'Kepler.Text.iysS2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.iysS3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.iysS5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.iysS6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.iysS1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.iysS4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.iysL1'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.bank_TSKAJXYIYOUOBFsharpv2_of_l23' depends on axioms: [propext, Classical.choice, Quot.sound]
```
（`hl23_bank` / `hL23` / 最终 `Kepler.Assembly.nliTskIYOUOBFsharpv2` 的原文见
`Evidence.md` §E6–E7 与 `logs/`。）

最终验收（`logs/acceptance.out`，`Probe/Acceptance.lean`；Nli.lean rc=0，
82.90 s / 12.80 GB）：
```
'Kepler.Assembly.nliTskIYOUOBFsharpv2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Hl23Root.hL23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Hl23Root.hl23_bank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## §8 纪律核对

- 主仓 `git status --porcelain`：仅车道前既有的 ` M docs/priority-queue.md`
  （他车道在飞）+ 基线未跟踪的 `AtanHalf.lean` / `Hl23Leaf2.lean`；本车道零改动。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；单 Lean 串行 + `nice -n 19`；
  护栏实测 lean ≤3 / 单进程 RSS ≤ 11.2 GB / pressure 1。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；未动 certtm / D 层 /
  `Nli.lean` 的其它行。
- 未设 subagent 超时。
- 池新鲜度：基线两件 olean 均晚于其源（`Hl23Leaf2.olean` 12:02:45 > 源 11:57:32；
  `AtanHalf.olean` 11:57:39 > 源 11:57:32；island pool = 12:17 主池 `cp -cR` 复制，
  0 symlink）。
- **发现（给编排者）**：落库后的 HEAD `7458413ab` 的 `Nli.lean` import 了
  `T11Pilot.RT5550839403`，但主仓 `.lake` **没有** t11-mainonly 群的 olean
  （`F/AlignP/SB/CT/RT5550839403` + 83 叶全缺；两池均 149 文件同数）。为跑
  `Nli.lean` 的验收，本车道在 island 内按 HEAD 源增量补编了该 import 锥
  （`logs/t11_fleet.log`）。编排者重建主池时需要把这群补上，否则 `Nli.lean`
  单模块编译会报缺 olean。

## §9 快照

`~/c17_backup/lane_snapshots/iyouobf-hl23-assembly-w1/`：`patch.diff`（36 新文件 +
Nli.lean 1 处改动）、`BRIDGE_DECISION.md`、`DELIVERY.md`、`Evidence.md`、`logs/`、
`scripts/`（生成器 + Phase 0/1 工具）、`lean/`（可落库文件原样）、`SHA256SUMS`
（0 symlink）。

## §10 UNRESOLVED

- 无（U5 已闭）。备注：leaf 2 复用基线模块（其 3 个负控即本车道的模块级拒绝控）；
  若基线落库时 `Hl23Leaf2`/`AtanHalf` 内容有变，需重跑 `Hl23Root` 的形状/端点对表。
