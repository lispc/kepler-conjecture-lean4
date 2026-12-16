# DELIVERY — `wt1-phaseb-glue-w1`（Route B 叶定理 → 外层叶覆盖 发射层原型）

2026-11-24。状态：**交付完成（本车道范围内）**，无 `sorry` / `axiom` /
`native_decide` 新增，主仓 tracked 零改动（唯一落库候选见 §7 `patch.diff`）。

---

## 1. 交付物清单

| 文件 | 内容 | 机器验证 |
|---|---|---|
| `lean/Kepler/Text/TaylorSecond/Glue.lean` | **内核引理族** 12 条（`box_glue` 粘合 + 剖分转移 + 子盒包含 + 字面量运输） | RC=0，12/12 恰标准三，2.2–3.1 s / 2.45 GB |
| `scripts/gen_glue.py` | 发射器（`wt1-glue-tree-v1` → `boxes` / `glue` 两模块） | 9/9 负测试拒绝；产出 5 个 Lean 模块全部 RC=0 |
| `scripts/tree_from_artifacts.py` | **真实树重建器**：`original_path.json` 外层 comb + events jsonl 内层 split 记录 → 规范 JSON | 重放 597 pass / 588 glue（与审计重跑逐 case 一致）；15873/15874 终端盒逐位核对 True |
| `scripts/make_toy_tree.py` + `lean/.../GlueToyLeaves.lean` | 玩具闭环（2 层合成树 + 平凡函数手工叶证明） | 3 模块 RC=0，11/11 恰标准三 |
| `scripts/make_bench.py` | 生产规模合成树（597 叶，同形算术） | 3 模块 RC=0，606/606 恰标准三，0 `sorryAx` |
| `scripts/selftest_gen_glue.py` | 发射器校验层负测试 | 9/9 PASS |
| `scripts/{run_lean_one,compile_one,build_island}.sh/.py` | 单 lean 护栏 + 岛协议 | 见 §5 |
| `GLUE_SPEC.md` | 规格：叶合同 / 命名 / JSON schema / 三层结构 / 规模 / 正确性论证 / 未覆盖 | — |
| `patch.diff` | `Glue.lean` 纯新增落库补丁（双侧 `a/lean/... b/lean/...`） | `git apply --check` RC=0（主仓仍零 dirty） |

---

## 2. 三数（RC / error / axioms）原文

### 2.1 内核 `Glue.lean`

```
RC=0 log=.../logs/Kepler.Text.TaylorSecond.Glue.log
        3.05 real         1.74 user         1.50 sys
          2446868480  maximum resident set size
'Kepler.Text.TaylorSecond.mem_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.update_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.update_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.mem_box_update_hi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.mem_box_update_lo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.box_update_hi_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.box_update_lo_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.box_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.mem_box_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.box_subset_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.box_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.mem_box_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`error` 行数 = 0（`grep -c error` = 0）。

### 2.2 玩具闭环（发射器本身与 w1F2 数学解耦）

三模块 `GlueToyBoxes` → `GlueToyLeaves`（手工叶定理）→ `GlueToyGlue`（发射器产出）：

```
RC=0  GlueToyBoxes   2.9 s / 2.46 GB   error=0
RC=0  GlueToyLeaves  2.88 s / 2.47 GB   error=0
RC=0  GlueToyGlue    3.01 s / 2.47 GB   error=0
'…wt1toy_glue_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_Top' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_AL' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_ARL' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_ARR' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_BLL' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_BLR' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_BR' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_TopL' depends on axioms: [propext, Classical.choice, Quot.sound]
'…wt1toy_glue_TopR' depends on axioms: [propext, Classical.choice, Quot.sound]
```

玩具树覆盖三种叶形状（扁平字面量 + `≤c ∧ c<0`；def 盒 + `<0`；def 盒 + `≤c ∧ c<0`）
与 `tree_ref` 外层（顶层 L/R 引用两棵树根），**因此发射器的全部分支都走到了**。

### 2.3 真实树 boxes 模块（597 叶真实 split 记录 + 真实 60–65 位有理数）

```
RC=0  Wt1Boxes  16.4–19.3 s / 3.28–3.30 GB   error=0  （两次实测区间）
1204 [propext, Classical.choice, Quot.sound]        ← 1204 条 vals 全部同一集合
'…wt1g_vals_C15866' … '…wt1g_vals_TopR'（首末各两条见 logs/Wt1Boxes_axioms_summary.txt）
```

0 条 `sorryAx`。真实 `Wt1Glue`（1204 条节点定理，8,542 行）**未编**——缺真叶定理，
见 §6.2；其成本由同形合成树代表（下）。

### 2.4 生产规模合成粘合层（597 叶）

```
RC=0  BenchBoxes   15.9–17.2 s / 3.28 GB   error=0
RC=0  BenchLeaves  16.4–16.6 s / 3.14–3.16 GB   error=0
RC=0  BenchGlue     4.1–4.4 s / 2.60 GB   error=0
606 [propext, Classical.choice, Quot.sound]（uniq -c 全部同一集合）
sorryAx 计数 = 0
```

---

## 3. 发射规模（真实树，`out/real_stats.json`）

```
内层  597 叶 + 588 内部          （与审计重跑 597/588 逐 case 一致）
外层  9 tree_ref 叶 + 7 内部      （B0 comb 6 + B1 comb 1）
顶层  2 tree_ref 叶 + 1 内部      （x4 @ 6.3504 = m4 横切）
合计  1204 节点 = 608 叶 + 596 内部；1204 条 vals + 1204 条 glue + 3612 defs
```

| 产物 | 行数 | 编译 |
|---|---:|---|
| `Wt1Boxes.lean`（真实） | 24,686 | 16.4–19.3 s / 3.29 GB |
| `Wt1Glue.lean`（真实，未编） | 8,542 | （同形合成：4.1 s / 2.60 GB） |
| 合计 | **33,228** | ≈ 23 s（真实 boxes + 同形 glue） |

每节点 ≈ 20.5 行（boxes）/ 7.1 行（glue）；每叶分摊 ≈ 55 行。

---

## 4. 关键结论

1. **粘合层是廉价的一层**：596 个内部节点（含外层 comb 与 m4 横切）的定理合计
   4.1 s / 2.6 GB 编译，每节点 7 行、零逐节点算术（def 同形 ⇒ delta 匹配）。
2. **一条内核引理就够**：`box_glue` 对任意实数割点成立，所以"内层中点二分"、
   "外层原版分数割（0.2239/0.3327/…）"、"m4 横切 6.3504" 三种规则共用同一条
   粘合规则与同一个发射器分支。
3. **m4=0 / m4=1 不是两个命题**：两基盒在 x4 上互补（其余坐标相同），顶层一次
   横切即把 9 个外层叶并回全域盒 `[hm2, 702674064/10^8] × [4, hm2]²`。
   ⇒ 最终定理 `wt1g_glue_Top` 覆盖整个 wt1 三维域。
4. **真实数据可重放**：从只读工件（`original_path.json` + 9 个 events jsonl）
   重建出的树，内层计数与审计重跑逐 case 相同，且 15873/15874 的终端盒
   逐位相等——说明"只重放 split 记录、不重算几何"的发射口径与数据自洽。
5. **成本分解**：叶定理（真 `w1F2` 证书）不在本车道量程内；本车道证明的是
   **发射层本身不是瓶颈**（4 s 级），数值成本集中在 boxes 的 1204 条精确值引理
   （19 s，且每条独立、深度无关、可增量重算）。

---

## 5. 纪律

- 单 lean 进程、`nice -n 19`、`memlim --rss-gb 12 --name wt1glue-*`、
  编译前 `orch_guard`（lean 数 ≤3 ∧ RSS ≤24 GB ∧ pressure <2）；
  **未跑 `lake build` / `auto_gate.sh` / 地图仪器**；未派 subagent；未设超时。
- 岛协议：`build/build/lib/lean/Kepler/...` 为**复制式**（0 symlink，
  `find -type l | wc -l` = 0），只含源码 import 闭包内的 olean（Basic + 本轮新增），
  `LEAN_PATH` 前置；主仓 `.lake` 只读未写。
- 主仓 tracked 零改动：`git status --porcelain | wc -l` = 0（全程复核）。
- `PYTHONHASHSEED=0`（重建器/发射器无哈希迭代依赖，仍按纪律设置）。
- 未碰 `/tmp/wt1-leaf-chain-w1/`（只读）、`/tmp/wt1-close-w1/`、certtm、AGENTS.md。
- 无新增 `axiom` / `sorry` / `admit` / `native_decide`；`Glue.lean` 与全部产出
  的 `#print axioms` 均为恰标准三。

---

## 6. 勘误与未覆盖（按 AGENTS §7.2 口径，限定"当前表示/当前引擎"）

### 6.1 ERRATA（工单 §A 的陈述方向）

工单写 `x ∈ Box lo hi → x j ≤ mid → x ∈ Box (update lo j mid) hi`，**该式不成立**：
`Box (update lo j mid) hi` 是**上**半 `[mid, hi j]`。正确配对（已实现并被审计）：

```
x ∈ Box lo hi → x j ≤ m → x ∈ Box lo (update hi j m)        -- 下半
x ∈ Box lo hi → m ≤ x j → x ∈ Box (update lo j m) hi        -- 上半
```

`Glue.lean` 头注释与 `GLUE_SPEC.md` §1 同处记录。

### 6.2 未覆盖

1. **597 条真叶定理不在本车道**：`Wt1Leaves` 由叶车道产出。本车道用玩具
   （手工叶证明）与生产规模合成叶（`BenchLeaves`）验证发射器闭环；
   真 `w1F2` 叶证据接入后**无需改发射器**，只需重发射 + 编 `Wt1Glue`。
2. **`Wt1Glue.lean`（真实）未编**（RC/error 数缺）；其形状与成本由
   `BenchGlue`（同形、同叶数）代表。这是"缺输入"而非"卡点"。
3. **`w1F2 < 0` → Kepler 目标的上桥**不在本车道（`wt1g_glue_Top` 已把域级
   `w1F2 < 0` 做出来）；QZECFIC-wt1 汇合属 close/assembly 车道。
4. **7/9 例外层盒缺终端盒逐位核对**（只有 15873/15874 有 `root_box` dump）；
   其余 7 例只到 `path_root_to_leaf` 的分数链层。data 车道补齐后可 9/9。
5. **内层割点=中点**依赖 W1 的 `firstmax` 规则（记录只给轴）。若未来内层改用
   非中点割，必须把 `mid` 写进 JSON（`rule: "fraction"`），否则发射器按中点
   重建并因角点校验失败而报错（保护，不是漏洞）。
6. 玩具/合成文件里的 `toyF` / `benchF` 是验证用的假谓词，**不拟落库**。

---

## 7. 落库候选

`patch.diff`（184 行，双侧 `a/lean/... b/lean/...`，新文件）：

```
lean/Kepler/Text/TaylorSecond/Glue.lean   （178 行，12 定理，全标准三）
```

`git apply --check` 在 `4f9c9e2d` 工作树上 RC=0；apply 后主仓 `git status`
应为 `A  lean/Kepler/Text/TaylorSecond/Glue.lean` 一条（无 `D`、无 `tmp/` 未跟踪）。
本车道**未**自行 apply（主仓零改动原则）。玩具/合成模块属证据，留在快照。

---

## 8. 复跑

```bash
cd ~/c17_backup/lane_snapshots/wt1-phaseb-glue-w1 && shasum -a 256 -c SHA256SUMS
# 全链复跑：脚本以 /tmp/wt1-phaseb-glue-w1 为工作车道（脚本内 LANE 常量），
# 先把快照的 scripts/ 与 lean/ 还原到该目录，再跑（需要主仓 olean 池；
# 单 lean + guard + memlim，约 2 min）
cp -R scripts lean /tmp/wt1-phaseb-glue-w1/ && cd /tmp/wt1-phaseb-glue-w1 && bash scripts/run_all.sh
# 只重建真实树并发射（不编译）
PYTHONHASHSEED=0 python3 -I scripts/tree_from_artifacts.py out/real_tree.json
PYTHONHASHSEED=0 python3 -I scripts/gen_glue.py --tree out/real_tree.json \
  --out-boxes out/Wt1Boxes.lean --out-glue out/Wt1Glue.lean \
  --resolved-out out/real_resolved.json --stats-out out/real_stats.json
```
