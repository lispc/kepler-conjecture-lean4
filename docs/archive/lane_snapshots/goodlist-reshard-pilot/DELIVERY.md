# goodlist-reshard-pilot — 施工 + 测量交付

**一句话结论：23 条 `goodList*` 公理可以用「100 图/片 + kernel `decide +kernel`」消掉。
已实做并验收 3 条（`goodListTri00` / `goodListQuad00` / `goodListQuad01`，Tri+Quad 全类
1,262 图、14 个内核分片）；根面预期 `624 → 621`。余 20 条（Pent 17 + Hex 3，18,453 图
= 185 片）按实测速率外推 **1.10–1.24 核时**。判 **FEASIBLE**（阈值 100 核时，余量 ≈80×）。**

测量/施工日期 2026-11-06，开工时 HEAD `1722b7cb`，交付时 HEAD **`59229e30`**
（期间只落了一笔 `docs/e2e-reachability-map.tsv` 写档；`git diff --stat 1722b7cb..59229e30
-- lean/Kepler/Assembly lean/Kepler/Graphs lean/scripts` **为空** ⇒ 本车道全部输入面未变，
patch 在 `59229e30` 上 `git apply --check` 仍 **RC=0**）。
Lean `v4.32.2`，macOS arm64 / 12 核 / 36 GB。
主仓 **tracked 文件零改动**（工作树里 `M lean/Kepler/Text/LocalConcl.lean` 是**另一车道**的，
不是本车道；本车道只写 `/tmp/glreshard/` 与 `~/c17_backup/`）；未跑 `lake build` /
`auto_gate.sh` / 地图仪器；Lean 并发恒 1，全部 `nice -n 19`；单进程 RSS 红线 8 GB
由看门狗强制执行（见 §6 一次触线记录）。

---

## 0. 协议（岛协议的正确用法，含一条踩坑）

`lake env` 只能在主仓跑，所以先只读捕获一次 `LEAN_PATH`：

```sh
cd <repo>/lean && lake env printenv LEAN_PATH > /tmp/glreshard/LEAN_PATH.txt   # 2.76 s
```

**踩坑（对后续车道有用）**：`LEAN_PATH=<lane>/lib:$(cat LEAN_PATH.txt)` 这种"叠加目录"
**不工作** —— Lean 4.32 只会用**第一个**能覆盖该模块路径的搜索根：叠加目录先放会在
`GoodListDefs` 上报 "object file does not exist"，后放则在自建模块上报同样的错
（两个方向都试过，`-R` 加不加都一样）。`docs/e2e-reachability-map.md:561` 说的
"镜像文件是 `.lake` 的**硬链接**"就是这个原因：正确做法是**把整个搜索路径并成一个
硬链接农场**：

```sh
FARM=/tmp/glreshard/farm; mkdir -p $FARM
IFS=:; for e in $(cat LEAN_PATH.txt); do for c in "$e"/*; do
  b=$(basename "$c"); [ -e "$FARM/$b" ] || cp -al "$c" "$FARM/$b"; done; done
```

之后所有编译都是 `cd <lane>/src && LEAN_PATH=$FARM nice -n 19 lean -o $FARM/<Module>.olean <Module>.lean`
（模块名 = 相对 cwd 的路径，自建模块与主仓同名时先 `rm -f` 目标 olean 断开硬链接，
本车道对主仓 olean 的链接数实测 `2 → 1`，主仓文件本体未动）。

看门狗（`scripts/run_one.sh`，产物在快照里）：每 0.4 s 采 `ps -o rss=`，
超 **8 GiB 立即 SIGKILL**，超时（600 s）SIGKILL，输出 `wall_s / peak_rss_gb / rc / axioms`。

---

## 1. 任务 1：最小 `goodList*` 公理的量化

挑的是 **`goodListTri00`**（最小，`TriData` 全类 **9 图**，1 片）与
**`goodListQuad00` / `goodListQuad01`**（1000 / 253 图）。

| 公理 | 覆盖图数 | 现分片粒度 | 现 `native_decide` 墙钟 | 现峰值 RSS | `#print axioms`（现状） |
|---|---|---|---|---|---|
| `goodListTri00` | 9 | 1 片（全类） | **1.39 s** | 1.41 GB | `[propext, Quot.sound, goodListTri00._native.native_decide.ax_1_1]` |
| `goodListQuad00` | 1000 | 1 片 | **2.28 s** | 1.42 GB | `[propext, Quot.sound, goodListQuad00._native.native_decide.ax_1_1]` |
| `goodListQuad01` | 253 | 1 片 | **1.85 s** | 1.42 GB | `[propext, Quot.sound, goodListQuad01._native.native_decide.ax_1_1]` |

（1.4 GB 是 import 底噪；native 净成本 ≈1.0 s/1000 图。三类公理合计 23 条 =
Tri 1 + Quad 2 + Pent 17 + Hex 3，覆盖 **19,715 图**，不是 23,000 —— 见 §7 勘误。）

---

## 2. 任务 2：重切试验（Quad 全类，13 × 100 图，逐片独立进程）

**内核分片版（最终交付字节，`decide +kernel`）** —— 13 片全部 RC=0：

| 片 | 图数 | 墙钟 (s) | 峰值 RSS (GB) | rc | axioms |
|---|---|---|---|---|---|
| QuadS00 | 100 | 19.84 | 7.45 | 0 | `[propext, Quot.sound]` |
| QuadS01 | 100 | 20.33 | 7.63 | 0 | `[propext, Quot.sound]` |
| QuadS02 | 100 | 20.83 | 7.66 | 0 | `[propext, Quot.sound]` |
| QuadS03 | 100 | 20.33 | 7.54 | 0 | `[propext, Quot.sound]` |
| QuadS04 | 100 | 20.31 | 7.55 | 0 | `[propext, Quot.sound]` |
| QuadS05 | 100 | 20.91 | 7.41 | 0 | `[propext, Quot.sound]` |
| QuadS06 | 100 | 24.12 | 7.55 | 0 | `[propext, Quot.sound]` |
| QuadS07 | 100 | 21.45 | 7.50 | 0 | `[propext, Quot.sound]` |
| QuadS08 | 100 | 20.36 | 7.35 | 0 | `[propext, Quot.sound]` |
| QuadS09 | 100 | 22.74 | 7.52 | 0 | `[propext, Quot.sound]` |
| QuadS10 | 100 | 21.81 | 7.47 | 0 | `[propext, Quot.sound]` |
| QuadS11 | 100 | 20.78 | 7.56 | 0 | `[propext, Quot.sound]` |
| QuadS12 | 53 | 12.76 | 4.84 | 0 | `[propext, Quot.sound]` |

- 合计 **266.57 s / 1,253 图** ⇒ **0.2127 s/图**，平均 20.51 s/片；最慢片 24.12 s（≤600 s 上限）。
- **单片≤100 图是硬上界**：峰值 RSS 稳定在 **7.35–7.66 GB**，离 8 GB 红线只剩 0.3 GB。
  不要再往上加粒度（200 图大概 15 GB，会违反车道红线，也是上一轮 1000 图 >601 s 的同一原因）。
- 复现性：同一批代码用另一套模块名独立重跑一遍，13 片用时 256.75 s（0.2049 s/图），
  两轮差 ±10% —— 计数器波动，不是 bug。

**速率抽检（另外两类，各 1 片 100 图）**：

| 片 | 图数 | 墙钟 (s) | 峰值 RSS (GB) | rc | axioms |
|---|---|---|---|---|---|
| HexS 前 100 图 | 100 | **19.66** | 6.91 | 0 | `[propext, Quot.sound]` |
| PentS 前 100 图 | 100 | **21.04** | 7.28 | 0 | `[propext, Quot.sound]` |

⇒ 四类同构，**0.20–0.21 s/图** 通用，外推有底气。

**Tri（最终字节）**：`GoodListShardTriS00` = **3.19 s / 2.18 GB / RC=0 / `[propext, Quot.sound]`**
（对照：`native_decide` 版 1.39 s）。

---

## 3. 组合定理（纯内核，不引入任何公理）

**关键设计教训**：不要在"原公理级"把 10 个 100 图片串成 `(QuadData.take 1000).all ...`。
那样最外层 `l` 被推成 `QuadData.take 1000`，每一层都要证
`(QuadData.take 1000).drop 100 =?= QuadData.drop 100` 这种**大具体列表的 defeq**：
实测 200k heartbeats 秒爆（`maxHeartbeats 0` 后）**59.87 s 冲到 8.0 GB，被看门狗 RSS_KILL**
（`logs/comp2.err`，证据保留）。**必须按"类"串**（生成器现在就是这么做的）：

```lean
theorem allGoodQuad : QuadData.all goodListB = true :=
  all_of_take_drop goodListQuadS00
      (all_of_take_drop goodListQuadS01
      ( ... (goodListQuadS12))))   -- 13 层
```

最外层 `l = QuadData`，每层只需证 `(QuadData.drop k).drop 100 =?= QuadData.drop (k+100)`
（100 个 cons 的 defeq），代价可忽略：

| 对象 | 墙钟 | 峰值 RSS | rc | `#print axioms` |
|---|---|---|---|---|
| `allGoodQuad`（13 片组合，逐字取自重生成的 `GoodListAll.lean`） | **2.39 s** | 1.47 GB | 0 | **`[propext, Quot.sound]`** |
| `allGoodTri`（1 片） | 含在 `GoodListAll` 的 12.31 s 内 | — | 0 | 同上 |
| 整个 `GoodListAll`（含 20 条 Pent/Hex native 分片 import） | **12.31 s** | 2.36 GB | 0 | 见下 |

`#print axioms goodListArchiveAll`（**打上本 patch 之后**，实测）：

```
[propext, Quot.sound,
 goodListHex00..02._native.native_decide.ax_1_1,      (3)
 goodListPent00..16._native.native_decide.ax_1_1]     (17)
```

即 **Tri/Quad 的 3 条 native 公理已从闭包里消失，彻底没有 `sorryAx`、没有 `Lean.ofReduceBool`**；
剩下 20 条 native 公理就是还没重切的 Pent/Hex。

---

## 4. 任务 3：替换 patch

`patch.diff`（19 个文件：2 改 + 3 删 + 14 增，`+389 / −88`），HEAD `1722b7cb`，
**`git apply --check` RC=0**（只 check，未应用）。

内容：

1. **删** `GoodListShardTri00.lean` / `GoodListShardQuad00.lean` / `GoodListShardQuad01.lean`
   （3 条 `native_decide` 公理的载体；陈述**逐字搬运**到新文件）。
2. **增** `GoodListShardTriS00.lean`（9 图）、`GoodListShardQuadS00..S12.lean`（12×100 + 53 图）
   —— 各 1 个 `set_option maxRecDepth 1000000 / maxHeartbeats 0 in theorem … := by decide +kernel`。
3. **改** `GoodListAll.lean`：import 换 14 条，`allGoodTri` 指 `goodListTriS00`，
   `allGoodQuad` 变 13 层 `all_of_take_drop` 链；**`allGoodQuad` / `allGoodTri` / `goodListArchiveAll`
   三个陈述一字未动**。
4. **改** `scripts/gen_goodlist_shards.py`：新增
   `KERNEL_RESHARD = {"Tri": 100, "Quad": 100}` + `slice_size()` + `S` 中缀命名；
   命中该表的类自动生成 `decide +kernel` 分片（含两个 `set_option`），其余类**逐字节不变**。
   校验：重跑生成器后 `GoodListShardPent00/Pent16/Hex00/Hex02` 与仓库现有文件
   **逐字节相同**（`diff` 无输出）⇒ 零附带改动；本 patch 的 14 个新文件就是该生成器的
   **原样输出**，我编译的也是这 14 个文件本体（`diff -q` 全 IDENTICAL）。

**根面预期：624 → 621**。被砍掉的 3 条（`#print axioms` 里的名字）：

- `goodListTri00._native.native_decide.ax_1_1`
- `goodListQuad00._native.native_decide.ax_1_1`
- `goodListQuad01._native.native_decide.ax_1_1`

> 注：`#print axioms` 是**去重公理名集合**，所以这里减的是 3 条**公理名**；
> `allGoodQuad`/`goodListArchiveAll` 这些定理名照旧存在（陈述不变），不再贡献公理。

**闸的问题（需编排者裁决，本车道不动 `auto_gate.sh`）**：本 diff 的删除面是
`native_decide` 声明，**不是 sorry**；`auto_gate.sh` 规则 2 要求"删除必须吃 sorry"，
`GATE_MODE=REWIRE` 又要求"不得删声明头"，两条都对不上。需要一个
`GATE_MODE=AXIOM-ELIM`（或人工验收）：建议的机械判据 = 「删除文件里的定理陈述必须
逐字出现在新增文件里 + 新增面零 `native_decide`/`sorry`/`axiom` + 组合定理
`#print axioms` ⊆ 标准三」。我已把这三条都实测过。

---

## 5. 任务 4：16 条 `*_top_*` / `*_archive_pre` 的形状（只看不改）

它们在 `Kepler/Graphs/Cert{Tri,Quad,Pent,Hex}.lean`，每类 4 条 `native_decide`
（另外 `*_top_closed` / `*_top_final_archive` / `*_archive_pre_iso` 是从它们推出的
**定理**，不是公理；4 类 × 4 = **16**，与根面计数吻合）：

| 公理 | 形状 | 能否同样处理 |
|---|---|---|
| `{C}_archive_pre` | `(CData.all (fun a => preIsoTestB a)) = true` | **能**，与 `goodList*` 完全同形（19,715 图）。只需把 `all_of_take_drop` 泛化到任意 `f : fgraph ℕ → Bool`（现在它写死了 `goodListB`），或按谓词复制一份。**成本未测**（`preIsoTestB` 单价可能高于 `goodListB`）。 |
| `{C}_top_no_finals` | `(CTop.all (fun g => !g.final)) = true` | **能**，同形；列表是 `CTop`（QuadTop ~290、PentTop ~760 图，比 archive 小两个量级）。 |
| `{C}_top_replay` | `(List.range CTop.length).all (fun i => decide (next_tame k CTop[i]! = …)) = true` | **能但不同形**：分片变量是 `List.range`，需要 `List.range` 的 `take/drop` 分解引理；图数同上。 |
| `{C}_top_bounds` | `(List.range CTopChildren.length).all (fun i => …) = true` | 同上。 |

结论：**16 条都在同一条技术路线上**，`archive_pre` 是最省的一条（同形、同数据、
只需泛化组合子）；`top_*` 需要 `List.range` 版组合子。**我一条都没动，也没测成本** ——
本车道工单是只看。

---

## 6. 外推：23 条的总核时

| 口径 | 数字 |
|---|---|
| 实测（3 条，14 片 + 组合） | **272.1 s ≈ 0.076 核时** |
| Quad 实测速率 | 0.2127 s/图（13 片 266.57 s / 1253 图） |
| 抽检速率 | Hex 0.1966 s/图、Pent 0.2104 s/图 |
| 余 20 条 = 18,453 图 = **185 片**（Pent 161 + Hex 24） | **3,954 s = 1.10 h**（按 0.2143）/ **4,451 s = 1.24 h**（按最慢片 0.2412） |
| **23 条合计** | **≈1.17–1.31 核时**（含 import 底噪与组合文件，取整 ≤1.5 h） |

- **并发建议 ≤2**（单片 7.7 GB；3 并发 23 GB，本机 36 GB 且另有车道）⇒ 墙钟 ≈35–70 min。
- 内存是**每片独立**的（进程退出即释放），所以总量不受 199 片影响。
- 判定：**FEASIBLE**（1.3 h vs 阈值 100 h）。这是 624 公理里唯一便宜的一簇，
  建议一次排完：把 `KERNEL_RESHARD` 改成四类全 100，`python3 lean/scripts/gen_goodlist_shards.py`
  直接产出 **199 片**（已在 `/tmp/glreshard/genroot3` 干跑验证：`shards=199`，
  末片分别是 `PentData.drop 16000`=80 图、`HexData.drop 2300`=73 图）。
  干跑用的脚本副本已放快照 `gen_goodlist_shards.all100.py`。
- **组合深度已单独验证**（`ProbeDeepChain`）：把 Pent 那种 **161 层** `all_of_take_drop`
  嵌套在 trivial 数据（161 × `[]`）上跑通，**3.24 s / 1.54 GB / `[propext, Quot.sound]`**
  ⇒ 199 片方案的最后一块结构风险（嵌套深度/elaboration）不存在；真实数据的
  defeq 与现有 17 层 `GoodListAll` 同族（每层只差一个 100 元 drop）。

---

## 7. 勘误 / 与工单的差异

1. **图数**：工单写"23 × 1000 = 23,000 图 ⇒ 230 片"。实际 23 条覆盖
   **19,715 图**（Tri 9 + Quad 1253 + Pent 16080 + Hex 2373）⇒ **199 片**，不是 230。
2. **上一轮的"100→1000 超线性"确认成立，但结论要改**：不是"goodList 不可内核化"，
   而是"1000 图/片**太粗**"。100 图/片完全线性（0.20–0.21 s/图，四类一致），
   所以 `kernel-decide-pilot` §4 里"230 片 × 25 s ≈ 1.6 核时（未实测）"这个边角
   **现在被实测证实，且更便宜**：199 片 × 20.5 s ≈ **1.13 核时**。
3. **`decide +kernel` 与 plain `decide`**：上一轮 plain 更贵（99–112 vs 42–61 ms/pop）。
   本车道只测 `+kernel`；plain 未测，不建议（没有理由更好）。
4. **单项 RSS 红线的真实贴合度**：100 图/片峰值 7.35–7.66 GB，**离 8 GB 红线 0.3 GB**。
   机器上同时有别的车道时，实测有过一次 `comp2` 触线（那是被否设计，见 §3），
   正常分片从不触线。**建议编排者把 100 图/片写成硬上限，并串行/2 并发。**
5. `native_decide` 的 native 侧总成本（23 条）≈ 20–25 s 编译，重切后是 1.3 h —— 用
   **~200× 一次性成本买掉 3 条（全做则 23 条）公理**，这是这条路线唯一的代价。

---

## 8. 复现清单

- `TIMING_raw.tsv` —— 全部 40 行原始采样（含 3 次被否/失败的探针，如实保留）。
- `logs/` —— 每条的 lean stdout/stderr、`gen_slice100.txt`（生成器）、
  `gen_patched.txt`、`comp2.err`（8 GB 触线证据）。
- `*.lean` —— `ProbeNative{Tri00,Quad00,Quad01}`（现状 native）、`ProbeK{Hex,Pent}100`
  （速率抽检）、`ProbeCompQuad00`（**被否**的公理级组合）、`ProbeAllQuad` /
  `ProbeAllQuad2`（类级组合，后者逐字取自重生成的 `GoodListAll`）、
  `GoodListShard{TriS00,QuadS00..S12}.lean`（= patch 的 14 个新文件）。
- `gen_goodlist_shards.patched.py` / `.all100.py` —— 见 §4.4 / §6。
- 看门狗脚本在 `/tmp/glreshard/scripts/run_one.sh`（临时工作区，未入快照；
  逻辑见 §0，10 行）。

## 9. 未做 / 明确不做

- **未碰 585 条 `Kepler.Graphs.*_shard_*`**（上一轮已判 INFEASIBLE，碰了就是浪费机时）。
- 未跑 Pent/Hex 全量 185 片（工单只要求一条 + 外推；干跑已验证可生成 199 片）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；未 commit；未应用 patch。
- 未测 `plain decide`、未测 `archive_pre`/`top_*` 的内核成本（§5 只给形状判断）。
- 未验证 e2e 根面 621（需要 Assembly 级构建，按 AGENTS §4 归编排者；预期值 624−3）。
