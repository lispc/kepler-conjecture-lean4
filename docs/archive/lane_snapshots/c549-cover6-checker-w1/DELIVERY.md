# DELIVERY — `c549-cover6-checker-w1` (C549 G3：QR 版覆盖检查器 + 16 叶 pilot，零落库)

日期：2026-11-30。车道：`c549-cover6-checker-w1`。工作区 `/tmp/c549-cover6-checker-w1/`；
交付快照本目录。**主仓 tracked 零改动、零落库、不 push、不设超时。**

- 主仓 HEAD：车道开工 `78dc590f`（`git status --porcelain` 空）；期间编排者 docs-only 提交把
  HEAD 推进到 `a802a480` → `08e0b936`（只动 `docs/`，代码面未变）；本车道最后一次观测
  `git status --porcelain` = 0 行（`logs/09_git_status.log`）。
- 工具链：Lean **4.36.0**（commit `611c117b`）+ Mathlib `fc4f59e577`（`logs/08_toolchain.log`）。
- 4.36 岛：`/tmp/c549-cover6-checker-w1/island/leanroot` = `/tmp/c549-leaf-assembly-w1/island/leanroot`
  的 `cp -Rc` 复制（APFS clone；4.4 GB；`find -type l` = 0）。只读式引用主仓 `.lake` 的
  `packages/`（经 `work/baselp.txt`），未写主仓。
- 编译护栏：每次编译 source `~/c17_backup/orch_guard.sh` + `guard_wait`（`GUARD_LEAN_MAX=3`），
  单车道并发 1 个 lean。

## 0. 判词总表

| 件 | 判词 | 关键证据 |
|---|---|---|
| 覆盖检查器 `Box6` / `splitOK(B)` / `PosTree6` / `coversB` / `covers_point` | **GO** | 单文件岛 rc=0，0 error / 0 warning（`logs/02_cover6_build.log`） |
| 16 叶 pilot（`[2,63/25]^6`，深度 4 中点切分，抽象叶假设） | **GO** | `pilot_coversB : (pilotTree h).coversB = true := by rfl`，rc=0 |
| 闭合树 `decide +kernel` | **GO** | `Audit.pilot_coversB_decide`，rc=0（`logs/05_decide_probe.log`） |
| 负向探针（坏切分） | **GO** | `Audit.badTree_coversB_false : badTree.coversB = false`，rc=0 |
| `#print axioms PosTree6.covers_point` | **标准三** | `[propext, Classical.choice, Quot.sound]`（`logs/10_axiom_audit.log`） |
| `#print axioms Pilot.pilot_root` | **标准三** | 同上 |
| `sorryAx` | **0** | 四个审计行均无 `sorryAx`；全文无 `sorry`/`axiom`/`admit`/`native_decide` |
| 独立数据校验（Python，不依赖 Lean） | **PASS** | 31 盒、15 个精确切分、切点 = 精确中点、16 叶二进制序（`logs/07_boxes_independent.log`） |
| `patch.diff`（纯新增） | **GO** | 双侧头 `a/lean/... b/lean/...`；主仓 `git apply --check` PASS |
| 单件行数 | **264 行** ≤ 450 | `logs/06_static_checks.log` |
| 主仓 tracked 改动 | **0** | `logs/09_git_status.log` |
| 交付物 symlink | **0** | 本目录 `find -type l` = 0 |

**一句话**：QR 端点覆盖检查器落地形态（264 行）与 16 叶 pilot 全部 GO；`covers_point` 与 pilot
根定理公理面 = 标准三，零 `sorryAx`；16 叶全覆盖一次内核归约 `coversB = true`（`rfl`）与闭合
树 `decide +kernel` 双路线均 PASS，坏切分被 checker 拒绝。

## 1. 交付物清单

| 路径（本目录） | 内容 |
|---|---|
| `patch.diff` | 270 行纯新增 patch，新文件 `lean/Kepler/Text/TaylorSecond/NLI6/Cover6.lean`（`@@ -0,0 +1,264 @@`） |
| `lean/Kepler/Text/TaylorSecond/NLI6/Cover6.lean` | 落库源文件副本（264 行 / 11,237 B / sha256 `7cdbbc4f…29a5`） |
| `probes/ProbeCover6Base.lean` | 基线 import（测导入开销） |
| `probes/ProbeCover6Decide.lean` | 闭合树 `decide +kernel`、坏切分负探针、表达式大小审计（`run_cmd`） |
| `work/gen_pilot.py` | pilot 数据生成器（31 盒 + 树 + 定理骨架；header 为手写 `work/header.lean`） |
| `work/verify_boxes.py` | 独立 Python 数据校验（精确有理数，无 Lean） |
| `work/compile436.sh` | 4.36 单文件岛编译包装（guard_wait + `/usr/bin/time -l`） |
| `work/compile436_mainpool.sh` | 主仓 `.lake` 4.36 池（只读）落地就绪复核编译包装 |
| `work/baselp.txt` / `work/header.lean` | 编译依赖路径 / 检查器手写部分 |
| `logs/` | 全部编译、探针、静态检查、公理审计、git 状态日志 |
| `SHA256SUMS` | 本目录全部文件哈希（本文件生成后重算） |

## 2. 文件结构与设计（`Cover6.lean`）

行号（源文件）：

- `:47` `structure Box6`：`lo hi : Fin 6 → QR`（`QR` = `Wt0JetKit:30` 的 offset-denominator
  精确有理数 `n/(d+1)`）。`Box6.mem b x := ∀ i, ((b.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((b.hi i).toQ : ℝ)`。
  端点 `6.3504 = 3969/625`（分母 625，非 2 的幂）因此可精确承载；比较全是 `Int`/`Nat`
  结构等价，无 `Dyadic.ble` 的 `2^(Δe)` 重算、无实算术、无 `Rat` 规范化。
- `:65` `splitOK b bl br d c`（Prop）：非切维 `i ≠ d` 时两子盒四端点 = 父盒；切维 `d` 上
  `bl = [b.lo d, c]`、`br = [c, b.hi d]`（切点闭区间共享）。
- `:72` `splitOKB`（Bool）：`List.finRange 6` 逐维 `decide` 的镜像（与 `CertBool.splitOKB`
  同型；不用 `IExpr`/`DInterval`）。
- `:79` `splitOKB_sound`：Bool → Prop 桥（同 `CertBool` 证明模式）。
- `:90` `inductive PosTree6 (P : (Fin 6 → ℝ) → Prop)`：
  `leaf (b) (h : ∀ x, b.mem x → P x)` | `node (b) (d) (c) (l r)`；不携带任何证书类型、
  不依赖 `sRoot`/`NLICert`。
- `:97` `box`、`:103` `coversB`（叶 `true`；节点 `splitOKB … && coversB l && coversB r`）。
- `:111` `covers_point (t) (hcov : t.coversB = true) {x} (hx : t.box.mem x) : P x`：
  结构归纳；节点处 `by_cases : x d ≤ c.toQ` 选左右子盒并搬运 6 维成员关系；叶子直接返回
  `h x hx`。**不做** `CellSound.checkCell` 式的 1,756 项 `List.all` 合取，也不碰 `sRoot`。
- `:149–257` `Pilot`：16 叶 pilot（§3）。
- `:260–263` 公理审计 `#print axioms`（splitOKB_sound / covers_point / pilot_coversB / pilot_root）。

设计口径说明（与 G1 RECON §3.2 一致）：**kernel checker 只检查"父盒 = 左右子盒在切点处的
精确切分"**（覆盖可靠性只需这一条）；"切点是 QR 中点"是生成器不变量，本 lane 在 pilot 上用
独立 Python 精确校验（§3），不把它塞进 `splitOKB`（否则未来 G2 重切若选非中点切面会被
误拒，而中点性对可靠性并非必要）。

## 3. 16 叶 pilot（`Pilot`，源文件 `:149` 起）

- 根盒 `[2, 63/25]^6 = [2, 2.52]^6` —— 即 `lpIneqStatement_089`
  （`∀ y∈[2,2.52]^6, dihY y < 1.893`）的 y 空间盒。
- 深度 4：第 k 层切第 k 维（k=0..3），切点一律精确中点 `(2 + 63/25)/2 = 113/50`
  （`QR ⟨113,49⟩`）；维 4、5 保持整段。16 个叶盒 = 16 个深度 4 shard，端点只用三个
  精确字面量 `2/1`、`113/50`、`63/25`。
- 31 个盒（1 根 + 14 内部 + 16 叶）全部显式 `mkBox q2 qc qH` 字面量；`leafBox : Fin 16 → Box6`
  按二进制序 `0000 … 1111`。
- 每叶 `P` 是**抽象假设**：`h : ∀ j : Fin 16, ∀ x, (leafBox j).mem x → P x`（`P` 任意）。
- `pilot_coversB : (pilotTree h).coversB = true`：**`rfl`**（一次内核归约；见 §4 的 `decide`
  自由变量限制）。`pilot_root : boxR.mem x → P x`：`PosTree6.covers_point` 直接返回叶定理。
- 独立 Python 校验（`work/verify_boxes.py`，输出 `logs/07_boxes_independent.log`）：
  31 盒解析、15 个内部节点的切分逐维精确、根 `[2,63/25]^6`、切点 = `(lo+hi)/2` 精确、
  16 叶名 = 二进制序、`leafBox` 向量顺序一致 —— **PASS**。

## 4. 编译与测量（4.36 单文件岛；含 guard）

| # | 内容 | rc | wall | peak RSS | 备注 |
|---|---|---:|---:|---:|---|
| 1 | `Cover6.lean`（首版，pilot 用 `by decide`） | 1 | 6.89 s | 5.89 GB | `decide` 拒绝自由变量（`:244`）；`covers_point` 实参序错（2 个 error）；审计被 `sorryAx` 污染——**作废，非交付结果** |
| 2 | `Cover6.lean`（终版，`rfl` + `(x := x)`） | **0** | **3.86 s** | **5.90 GB** | **0 error / 0 warning**；4 条审计行=标准三（同一声明集首编为 13.30 s，冷缓存） |
| 3 | `ProbeCover6Base.lean`（仅 import） | 0 | 3.63 s | 5.86 GB | 导入基线（Wt0JetKit+Mathlib olean 加载） |
| 4 | `ProbeCover6Decide.lean`（首跑） | 0 | 4.49 s | 6.13 GB | `value?` 漏 `allowOpaque`（仅 size 行缺） |
| 5 | `ProbeCover6Decide.lean`（终跑） | 0 | 3.77 s | 6.14 GB | 2×`decide +kernel` + size 审计 + 3 个 def |
| 6 | `Cover6.lean`（主仓 `.lake` 4.36 池，只读） | **0** | **3.72 s** | **5.90 GB** | 落地就绪复核：LEAN_PATH 指向主仓 `.lake`，失败时不可能走到审计；审计输出与 #2 逐行一致（首跑 4.06 s） |

- **16 叶 `decide` 成本**：探针 5 − 基线 3 = **+0.14 s / +0.28 GB**（上界；含两次 `decide +kernel`、
  size 审计与 3 个额外 def）。即 15 内部节点 / 16 叶的 QR 覆盖检查内核成本 ≪ 0.1 s/树，
  比 `HullTreeC` 的 3.32 s/节点（`docs/priority-queue.md`）低若干量级（机制不同：无 dyadic 重算）。
- **`decide` vs `rfl`**：Lean 4.36 的 `decide` tactic 在 `preprocessPropToDecide`
  （`Lean/Elab/Tactic/Decide.lean:21-33`）硬拒含自由变量的目标，`+kernel` 也同样拒绝
  （`+revert` 会变成对函数类型的全称量化、无 `Decidable` 实例）。因此抽象叶假设的 pilot 用
  `rfl`（与 `decide` 走同一内核归约，证明项见下）；**闭合副本**（`P := fun _ => True`）用
  `decide +kernel` 实测 GO。
- **项大小**（`exprSize`，构造子计数，`mdata` 擦除；`logs/05_decide_probe.log.out`）：

| 常量 | type | value | 解读 |
|---|---:|---:|---|
| `Pilot.pilotTree` | 57 | **845** | 31 盒 × 12 端点 + 15 内部节点 + 16 叶的树字面量 |
| `Pilot.pilot_coversB` | 69 | **67** | `rfl` 证明项极小：计算不在项里，在内核归约 |
| `Pilot.pilot_root` | 77 | **93** | 调 `covers_point` 的装配项 |
| `PosTree6.covers_point` | 59 | 7,363 | 泛型检查器证明项 |
| `splitOKB_sound` | 49 | 10,113 | Bool→Prop 桥证明项 |
| `Audit.pilot_coversB_decide` | 25 | **1** | `decide +kernel` 落成内核 aux lemma 的常量引用 |
| `Audit.badTree_coversB_false` | 25 | **1** | 同上（负探针） |

- **落地就绪复核**：同一源文件用主仓 `.lake` 的 4.36 Text 池（只读；`Wt0JetKit.olean` /
  `Wt0RoundKit.olean` 均在）作 `LEAN_PATH` 编译 rc=0（`logs/11_mainpool_build.log`），
  四条审计行与 #2 逐行一致 —— 落库不依赖 lane 岛副本（岛只用于不写主仓的预防）。
- 产物：`Cover6.olean` 521,336 B（`island/.../NLI6/Cover6.olean`）。
- 注：#2 同一声明集首编 13.30 s、终版复编 3.86 s（差异为文件/进程缓存）；均含导入
  （3.63 s 基线）+ 264 行 elaboration + `covers_point`/`splitOKB_sound` 证明 elaboration
  + 4 条 `#print axioms` 遍历；`rfl` 的树归约本身是 845 构造子的线性归约，
  由 #4/#5 的 +0.14 s 上界可见其量级。

## 5. 公理面（原文，`logs/10_axiom_audit.log`）

```
'Kepler.Text.TaylorSecond.NLI6.splitOKB_sound' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.PosTree6.covers_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Pilot.pilot_coversB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.Pilot.pilot_root' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `covers_point` 与 pilot 根定理 = **标准三**（`propext, Classical.choice, Quot.sound`），
  与工单要求一致；`splitOKB_sound` 是子集 `[propext, Quot.sound]`。
- `pilot_coversB` 的标准三来自**陈述类型**里的 `ℝ` 值 `mem` 定义（`ℚ → ℝ` cast 面），
  不是证明项引入：证明值仅 67 构造子；`Audit.pilot_coversB_decide` 的 `decide +kernel`
  证明值是内核 aux lemma 的常量引用（size 1）。
- **零 `sorryAx`**；全文无 `sorry` / `axiom` / `admit` / `native_decide` 实际使用
  （唯一命中是文件头第 30 行的 trust 声明文字，`logs/06_static_checks.log`）。
- 未 `set_option maxRecDepth` / `maxHeartbeats`（仅 `autoImplicit false`）；树深 4、默认深度。

## 6. 边界与后续（工单 §3 对照）

- **不做**：1,756 叶树生成、`sRoot`/叶证书接线、依赖 G2 输出 —— 均未做，符合边界。
- **16 shard 方案（供 G4/最终装配）**：若整树单次 `decide` 超预算，按 G1 RECON §3.2
  深度 4 切 16 个 shard（真实叶表叶数 `[1,75,81,95,96,99,101,106,106,113,116,119,138,150,171,186]`，
  sum 1,753；每 shard ≤186 叶 / ≤371 内部节点），每 shard 一个 `coversB` 小 `decide`/`rfl`，
  顶层 16 叶树再一次。本 pilot 就是该拓扑的均匀实例（深度 4 沿维 0..3 切、维 4/5 整段），
  `PosTree6` 对任意 `Box6`/切点泛型，可直接承载非均匀 shard 盒。
- **规模测量（1,756 叶）不在本车道**：本 lane 只给机制与 16 叶成本；`R4` 的整树/分片实测留给
  后续 gate，不得据 16 叶外推成"整树一定 O(秒)"（按 16 叶上界与线性节点数的 [EST] 仅供预算，
  需实测）。
- **中点性**：见 §2 末尾（生成器不变量，Python 精确校验；checker 只要求精确切分）。
- 工具链：本 lane 全部 4.36；岛为外部 `/tmp` 池的复制（`c549-leaf-assembly-w1`），
  复现方式见 §7，不依赖该池长期存在。

## 7. 复现

```bash
# 1) 4.36 岛（复制式，禁 symlink）
mkdir -p /tmp/c549-cover6-checker-w1/island
cp -Rc <main>/.lake/build/lib/lean /tmp/c549-cover6-checker-w1/island/leanroot
# 2) 生成源（header 手写 + gen_pilot 生成 pilot 数据）
python3 -I work/gen_pilot.py island/leanroot/Kepler/Text/TaylorSecond/NLI6/Cover6.lean work/header.lean
# 3) 编译（guard_wait；单文件岛）
bash work/compile436.sh Kepler/Text/TaylorSecond/NLI6/Cover6.lean logs/02_cover6_build.log
# 3b) 落地就绪复核（主仓 .lake 4.36 池只读）
bash work/compile436_mainpool.sh
# 4) 闭合 decide 探针 + 项大小
bash work/compile436.sh ProbeCover6Decide.lean logs/05_decide_probe.log
# 5) 独立数据校验
python3 -I work/verify_boxes.py island/leanroot/Kepler/Text/TaylorSecond/NLI6/Cover6.lean
# 6) patch 检查
cd <main repo> && git apply --check <snapshot>/patch.diff
```

## 8. 工单逐条对照

1. **新文件 / Box6 / PosTree6 / coversB / covers_point**：完成（§2；264 行；命名空间
   `Kepler.Text.TaylorSecond.NLI6`，路径 `lean/Kepler/Text/TaylorSecond/NLI6/Cover6.lean`
   = G1 RECON §3.2 推荐路径）。
2. **16 叶 pilot + 抽象假设 + `coversB = true` + 公理审计 + wall/RSS/项大小**：完成（§3–§5）。
3. **边界**：遵守（§6）。
4. **交付物**：`patch.diff` / `DELIVERY.md` / `GATE.md` / `logs/` / `SHA256SUMS`，0 symlink（本目录）。

## 9. UNRESOLVED / 说明

- 1,756 叶整树/16 shard 的实际 `decide` 成本未测（工单边界明确排除）；16 shard 方案见 §6。
- 首版 `by decide` 的失败是 **tactic 层自由变量限制**，不是内核不能归约：闭合副本
  `decide +kernel` 与抽象版 `rfl` 均 rc=0。落库形态用 `rfl`。
- 岛 `/tmp/c549-leaf-assembly-w1/island/leanroot` 是另一车道的 /tmp 池；本 lane 用 `cp -Rc`
  复制为自有池（0 symlink），未写回该池、未写主仓 `.lake`。
