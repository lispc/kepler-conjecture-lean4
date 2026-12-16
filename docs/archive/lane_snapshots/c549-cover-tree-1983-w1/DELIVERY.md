# DELIVERY — `c549-cover-tree-1983-w1`

C549 G5 前置：**1,983 叶 cover 树生成 + 16 shard 装配**（零落库）。
基线 `HEAD = a5369168fcc7649d2195e1009613a54d16ccc...`（准确
`a5369168fcc7649d2195e1009613a54d16bbb2b0`，2026-11-30；收工时外部 HEAD 已推进至
`7d42ddb5`，纯新增目录无冲突面）。所有编译：单文件岛、`nice -n 19`、
`-j 1 --threads=1`、默认选项、每件 `guard_wait`、本车道串行 ≤1 lean。
**未跑 `lake build` / `auto_gate.sh`；主仓 tracked 零改动（收工 porcelain = 0 行）。**

## 0. 结论

| 项 | 结果 |
|---|---|
| **判词** | **PASS**（4.32 主闸 18/18 + 4.36 复核 18/18 双绿，0 error，0 `sorryAx`） |
| 交付形态 | 18 个新 Lean 模块（`CoverTree1983/`：Base + 16 shard + Root），1,983 叶 → 16 shard → 根，全 `#print axioms` = 标准三或更好（`covers` 类），0 `sorryAx` |
| patch | `patch.diff`：18 文件 **+5,918 / −0**（纯新增）；shadow repo（基线 `a5369168`）`git apply --check` PASS；双侧头 `a/lean/... b/lean/...` |
| 语句/定义改动 | **零**；零 `axiom`/`sorry`/`admit`/`native_decide`/`set_option`（静态检查 `logs/21_static_checks.log`） |
| 数据校验 | Python 精确有理 C1–C10 全 PASS（`logs/10_validate.log`）：16 shard 盒 = v2 depth-4 精确中点切分、计数对 `10_shards.tsv`+summary 双表、零内部重叠（16 盒 + 1983 叶）、体积精确分划（和 = 根体积）、满二叉 trie、QR 字面量 ≤6 位 |
| 成本 | 单 shard wall **4.88–6.62 s**、RSS **5.55–5.68 GB**（其中 Mathlib.Tactic 导入基线 5.19 GB，对照件 `Base.lean` 无树同基线）——**远低于 60 s / +4 GB 再分线** |
| 叶证明 | 抽象假设 `∀ j : Fin N, ∀ x, (leafB j).mem x → P x`（P 任意）——**不依赖 G4、不碰 `sRoot`** |
| 交付 symlink | **0** |

## 1. 交付物清单

```
patch.diff                    18 文件纯新增（lean/Kepler/Text/TaylorSecond/NLI6/CoverTree1983/）
GATE.md                       验收闸（判词表 + 原文 + 失败史勘误）
DELIVERY.md                   本文件
SHA256SUMS                    全部交付文件哈希
work/gen_cover_tree.py        生成器（整文件重发；读 v2 JSON → 18 模块）
work/gen_probe_root.py        闭合根树 decide 探针生成器
work/validate.py              精确有理数据校验（C1–C10）
work/static_checks.py         行数/禁词/注释平衡静态检查
work/extract_costs.py         成本表提取
work/chain*.sh / compile*.sh / env432.sh / env436.sh   岛协议脚本（guard_wait 内嵌）
work/ProbeRootTrue.lean       闭合根树探针（#eval + decide +kernel）
work/ProbeCoverTree1983Size.lean  exprSize 项大小探针
work/probe_def.py             def 阶段二分探针生成器
logs/                         全部编译/审计/校验原始日志（4.32 + 4.36 + 探针）
```

## 2. 生成的 Lean 面（供 G5 直接接线）

模块 FQN 前缀 `Kepler.Text.TaylorSecond.NLI6.CoverTree1983`：

```lean
-- ShardXXXX.lean（XXXX = 0000..1111，v2 bits = dims x1..x4 下/上半）
ShardXXXX.shardBox     : Box6
ShardXXXX.leafB        : Fin N → Box6                    -- N = 该 shard 叶数（147/138/171/116/168/113/150/96/119/186/106/101/106/99/92/75）
ShardXXXX.shardTree    (h : ∀ j : Fin N, ∀ x, (leafB j).mem x → P x) : PosTree6 P
ShardXXXX.shard_coversB (h) : (shardTree h).coversB = true            -- by rfl
ShardXXXX.shard_covers  (h) (x) (hx : shardBox.mem x) : P x          -- covers_point

-- Root.lean（16 叶树 = 16 shard 事实；骨架 15 内部盒 boxR/box0..box111）
Root.rootTree   (e0..e15 : ∀ x, ShardXXXX.shardBox.mem x → P x) : PosTree6 P
Root.root_coversB / Root.root_covers                              -- 16 叶 covers_point 组合
Root.root_covers_full (h0..h15 : 逐 shard 叶假设族)                 -- 1,983 叶假设直达根盒
```

G5 接线：G4 叶模块落地后，把 `h0..h15` 换成各 shard 的 `leaf_pos` 族即可；
`root_covers` 只吃 16 个 `shard_covers`。**叶证明全部抽象假设，桥在 G5。**

## 3. 关键设计决定（含工单注明项）

1. **x 空间口径**：G3 pilot 的字面量是 y 空间盒 `[2, 63/25]^6`；本车道 `Cover6`
   API 不变、字面量为 x 空间 `[4, 3969/625]^6`（= y 盒平方像，`(63/25)² = 3969/625`
   精确），与 v2 叶表（`lo ≥ "4"`）和 C549 `P` 定义域（`dihatn_x` on
   `[4, 3969/625]^6`，G2 DELIVERY §口径）一致。
2. **分块 `leafB`（V4）**：单一大数组的 `getElem` 归约是 N 深递归，会打爆 elaborator
   默认递归预算（default `maxRecDepth`）→ 整树 `rfl` 失败（实测 V0：75 叶 149 节点
   PASS、92 叶起全灭；V1/V2 两种替代布局 def 阶段即灭，见 GATE §3 失败史）。
   V4 = `leafB` 挂在 ≤16 元素 `chunkNN` 数组的 if-链上，每叶盒归约 ≤16 格 +
   小 div/if，16/16 全过。**这是数据布局修法，未抬任何 option**（工单禁
   `set_option`、G1"不抬 option"均遵守）；也没有为绕墙新增 axiom/sorry
   （`coversB` 仍是单条 `by rfl` 的 kernel 归约）。
3. **chunk 边界上的闭盒语义**：`coversB`/`splitOKB` 用闭盒端点相等（切面共享），
   与 G3 pilot 同构；Python 校验的"零内部重叠"用开区间判据，与 G2 三检同口径。
4. **4.32 主闸 + 4.36 复核**：两工具链各 18/18 rc=0。4.36 池 = 主仓 `.lake`
   APFS clone（只读使用）；4.32 池 = `.lake-432` clone + 本车道重编的
   `Wt0JetKit`/`Cover6`/18 模块 olean。**两池 0 symlink**（4.32 池剔除了上游遗留
   的 `shadow/` 4 symlink）。
5. **Root 深度 bug（已修，勘误入档）**：`gen_root` 叶层条件曾误写 depth-3，
   Root 树只挂 8 个 shard；闭合 `decide` 探针 `#eval` = false 定位后修正为
   depth-4 并加生成器断言（16 叶/15 节点/`e0..e15` 全被引用）。

## 4. 边界遵守（工单"不做"清单）

* 不做叶证书（G4 在飞）——叶证明为抽象假设 ✓
* 不做 A4-align（已 GO，他车道）——未触碰 `sRoot`/`F549` ✓
* 不做 `nliLp` 接线（G5 主车道）——未 import `Nli.lean`，零接线 ✓
* 主仓 tracked 零改动；不落库；本车道只写 `/tmp` 与快照 ✓

## 5. 复现

```bash
# 数据校验（纯 Python，无 Lean）
python3 -I work/validate.py                      # → logs/10_validate.log PASS
# 生成（整文件重发）
python3 -I work/gen_cover_tree.py                # → island/leanroot/.../CoverTree1983/*.lean
python3 -I work/static_checks.py                 # → logs/21_static_checks.log PASS
# 4.32 闸（前置：pool432 = .lake-432 clone；见 work/env432.sh / chain.sh / chain2.sh / chain3.sh）
bash work/chain.sh && bash work/chain2.sh && bash work/chain3.sh
# 4.36 复核（pool436 = .lake clone；work/env436.sh / chain436.sh）
bash work/chain436.sh
```
（文件头均有 lane 名与日期；`guard_wait` 编排者脚本路径 `~/c17_backup/orch_guard.sh`。）

## 6. UNRESOLVED / 移交

* 无 BLOCKED 项。
* G5 提示：`root_covers_full` 的 16 个叶假设族的 Fin 维度 = 各 shard 叶数（见 §2），
  发射器按 `logs/10_validate.json` 的 per-shard `leaves` 分组即可。
* 本车道 pool432/pool436 含 18 模块的 olean，可供编排者亲跑 `#print axioms`
  （工单要求编排者亲跑验收命令；本报告 §GATE 1.2 为车道侧记录）。
