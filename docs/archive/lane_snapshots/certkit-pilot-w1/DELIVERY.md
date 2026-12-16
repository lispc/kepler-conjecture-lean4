# DELIVERY — `certkit-pilot-w1`（CertKit 单叶 pilot：1 T11 + 1 LP）

- 日期：2026-12-01。主仓 HEAD `ac6b39694`（`git status` 干净；**tracked 文件零改动**）。
- 工具链：Lean **4.32.2**（`leanprover/lean4:v4.32.2`，主仓 `lean/.lake` 池）。
- 工作目录 `/tmp/certkit-pilot-w1/`；快照 `~/c17_backup/lane_snapshots/certkit-pilot-w1/`（0 symlink）。
- 只做 1 张 T11 叶（`7881254908/Leaf0`）+ 1 张 LP 叶（`sample_00` = `105844038257_t0000`）；
  **不接线** Assembly/Nli 债声明、不减 SORRIED。零新增 `axiom`/`sorry`/`admit`/`native_decide`。

## §0 判词（严格按预注册目标/kill 线；所有 wall/RSS 是本机实测 3 次冷编）

| 叶 | wall | kernel/decide | elab | olean | 源 | RSS | 判词 |
|---|---|---|---|---|---|---|---|
| **T11 `Leaf0`** | 18.32 s（基线 18.54）→ 目标 ≤8.0 **FAIL** | 14.3 s（基线 14.3）→ 目标 ≤5.5 **FAIL** | ~0.3 s ≤0.50 **PASS** | **545,592 B**（基线 1,176,008）**PASS**（2.15×） | **7,622 B**（基线 13,421/bench 11,656）**PASS** | 7.57 GB（基线 7.56）**FAIL**（绝对线 6.30 本地基线本身也超） | **FAIL**（2/6） |
| **LP `sample_00`**（packed 叶） | **11.34 s**（landed 27.39）≤42 **PASS** | **7.48 s** ≤8 **PASS** | ~13.4 s 桶 ≤30 **PASS** | **273,024 B**（landed 1,883,968）≤2.0 MB **PASS**（6.9×） | **5,504 B**（landed 33,173）≤20,000 **PASS** | 7.67 GB（landed 7.70，绝对线 5.7 本地基线也超）**FAIL**（绝对线） | **PASS**（5/6） |

**一句话**：**数据化证书对 D4（olean）是真杠杆（T11 cert 项 827 KB → 201 KB = 4.1×；LP 叶 1.88 MB → 0.27 MB），对 D5（kernel 墙钟）不是杠杆**——T11 的 14.3 s 是 43 通道区间算术对 149 节点的固有成本，字面量/打包两种表示下**逐秒相同**；LP 的真杠杆是 **kit/leaf 拆分**（row3 表 + 语义进 kit，叶只留 recipe + `decide` + 装配），本机 landed 27.4 s → 叶 24.5 s（-11%），packed 叶 11.3 s（-59%，复用参考证书时）。

## §1 两叶逐项对比（3 次冷编；`/usr/bin/time -l`；`stat -f %z`）

### 1.1 T11 `T11Pilot/Leaf0`（149 节点：mul 38 / add 54 / sub 29 / sqrt 6 / inv 4 / atan 3 / cst 7 / coord 6 / lit 2）

| 项 | 基线（landed 字面证书） | pilot（packed 证书） | 目标 | Kill | 判定 |
|---|---:|---:|---:|---:|---|
| wall/s（3 次） | 18.54 / 18.66 / 18.07（中位 18.54） | 18.60 / 18.32 / 18.26（中位 18.32） | ≤8.0 | >12.22 | **FAIL**（无收益；比本地基线 −1.2% 属噪声） |
| kernel decide/s | **14.3**（探针 17.98−import 3.71） | **14.3**（同探针，packed 证书） | ≤5.5 | >8.3 | **FAIL** |
| elaboration/s | ~0.3（18.54−3.92−14.3） | ~0.3 | ≤0.50 | >1.0 | PASS |
| olean/B | 1,176,008 | **545,592** | ≤600,000 | >1,176,008 | **PASS（2.15×）** |
| 源/B | 13,421（本机）；bench 记 11,656 | **7,622** | ≤8,000 | >13,000 | **PASS**（对本地 −43%；对 bench −35%） |
| RSS/GB | 7.56–7.58 | 7.56–7.57 | ≤6.30 | >6.5 | FAIL 绝对线（= 本地基线） |
| 信任 | `[propext]`×2 + 标准三 | `[propext]`×2 + 标准三（`#print axioms` 见 §2） | 标准三 | 新公理 | **PASS** |

D4 分解（同模块变体实测）：字面 `cert` 项 **827,264 B** → packed 解码器+单 `Nat` 数据项 **200,904 B（4.12×）**；
两者再 + 端点 `norm_num` 证明等 ≈345–349 KB（这层是变换不变量，成了新的 D4 地板）。

### 1.2 LP `sample_00`（96 行 × 104 列 = 9,984 cells；`easy_4.dat #58 t0000`，p=3）

| 项 | landed 单文件（基线） | kit（一次） | split 叶 | **packed 叶（候选）** | 目标 | Kill |
|---|---:|---:|---:|---:|---:|---:|
| wall/s（3 次） | 27.39 / 27.28 / 27.71 | bridge 8.37；kit 5.36 | 24.22 / 24.86 / 24.47 | **11.14 / 11.47 / 11.34** | ≤42 | >53.07 |
| decide/s（隔离探针） | 7.48 | — | 7.48 | 7.48（`recheck`） | ≤8 | >12 |
| literal+tc/s | ~16.3（27.39−7.5−3.6） | — | ~13.4（24.47−7.48−3.58） | ~（11.34−3.6−2 次 decide） | ≤30 | >45 |
| olean/B | 1,883,968 | 6,698,808 + 1,554,456 | **397,376** | **273,024** | ≤2.0 MB | >7.1 MB |
| 源/B | 33,173（repo）/33,152（shim 副本）；bench 记 36,175 | 23,896（+bridge 62,698） | 10,136 | **5,504** | ≤20,000 | >40,000 |
| RSS/GB | 7.70 | 5.85 / 5.68 | 7.65 | 7.67 | ≤5.7 | >6.0 |
| 信任 | `[propext,Quot.sound]` / 标准三 | — | 同 landed（逐条同公理面） | `recipe_eq [propext]`；`packed_terminal` 标准三 | 标准三 | 新公理 |

判读：**LP 的 6 项预注册门槛中 5 项过**（wall/decide/elab/olean/源）；RSS 只在绝对线失败，而**本机 landed 基线本身就是 7.70 GB**（bench 记 5.68 GB 是跨机测量，见 §7 U1）。
**注意口径**：`packed 叶 11.3 s` 是「kit + 参考证书已存在」下的边际成本（它 `rw` 复用 landed 的 `sample00_check` 并另跑一个 `decide +kernel` 复核）；真正「一张全新终端」的边际成本是 **split 叶 24.5 s**（含自己的 rowsValid 装配）。对本地 landed 27.4 s 只是 **1.12×**；对 bench 绝对数 53.07 s 是 **2.17×**。

## §2 soundness 定理清单 + `#print axioms` 原文

### T11（`T11PackedLeaf.lean`，`logs/t11packed3_r1.out`）
```
'Kepler.Text.TaylorSecond.NLI6.T11Packed.leafCheck' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.T11Packed.leafShape' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.T11Packed.target_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- `leafCheck : checkNLI6 preC cert = true`（`decide +kernel`；**同一 checker**，无新 checker 定义）；
- `leafShape : cert.nodes.map nodeShape = templateShapes`（`decide +kernel`）；
- `target_pos := leaf_target_pos cert ctxC leafCheck leafShape`（`AlignP.leaf_target_pos` 原样复用，陈述逐字不变）。
- 数据等价未另证：`target_pos` 直接对 packed 证书重跑，语义陈述与 `Leaf0.target_pos` 同形同义。

### LP（`LpSample00Leaf.lean` + `LpSample00Packed.lean`）
```
'Kepler.Text.LP.G5.sample00_check' depends on axioms: [propext, Quot.sound]
'Kepler.Text.LP.G5.sample00_rowsValid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.G5.sample00_terminal_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.G5.recipe_eq' depends on axioms: [propext]
'Kepler.Text.LP.G5.packed_check' depends on axioms: [propext, Quot.sound]
'Kepler.Text.LP.G5.recheck' depends on axioms: [propext, Quot.sound]
'Kepler.Text.LP.G5.packed_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
```
split 叶的 5 条与 landed `LPRecipeG5Sample00` 的公理面**逐条相同**（零 `sorryAx`）。
`packed_terminal : checkRecipe sample00Core = true ∧ sample00Sound` 是零假设终端（checker PASS + 语义+反证 ⇒ False）。

## §3 关键发现（成本归因，全部实测）

1. **Lean olean 的 `List Nat` 字面量按元素计价：≈1,360 B/元素**（4 点拟合：N=0 5,320；N=10 22,280；N=100 141,400；N=300 402,840；N=666 880,104 B）。这是 T11 基线 olean 1.176 MB 的主因：149 节点 × 5 个 `Nat` 字段 + 字面结构。
   → 证书数据必须打包成 **单个大 `Nat`（或极少数）**；`List Nat` 打包是反效果（实测 1,119,072 B，比字面证书还大）。
2. **单 `Nat` 打包（24 bit/节点 + 88 bit/extra，LSB-first）**：数据项 827,264 → **200,904 B（4.12×）**，全模块 1,176,008 → **545,592 B（2.15×）**；源 13,421 → 7,622。
3. **但 kernel 不能被表示法打动**：同一 149 节点证书，字面 vs packed 的 `decide +kernel` 均 **14.3 s**；`Fold … .isSome`（不迫使 jet 数据）+ 全终端两项合计 26.96 s（字面）vs 26.55 s（packed，含解码）。→ **D5 残墙 = 每 op 的 `dVB`/`dPB`/`dErr` 重算 + 43 通道区间算术**，与证书表示无关。
4. **SegKit 分段 fold 不适用于本 DAG 叶**（这是本次的负结果）：`foldSegsB` 的 hand-off 是**全前缀累加器**（`idxGetG` 用绝对下标），149 节点全量 hand-off ≈ 149×43 个 `QI` 字面量 → 源/olean 双双越过 kill 线（对照 `6d-segmented-fold-w1` 的 `SegData264.lean` = 7.1 MB/264 节点）。分段只削 fold 控制开销，而本叶的 fold 控制项在 packed 表示下已含解码（8.0 s），真正的大头是数据迫使（≈6.3 s）——二者都不能靠分段削。
5. **LP 的 53 s 不在 kernel**：本机 landed 27.4 s 的分解 = import 3.6 + `decide` 7.5 + 其余 16.3（proof elaboration + 4 个辅助 `decide`）。这复现了 benchmark「LP 96.4% 是 literal/typeclass」的结论（本机比例 60%，因为本机 landed 基线只有 27.4 s）。
6. **LP 的真杠杆 = kit/leaf 边界**：row3 表（17 族 spec，`norm_num`）+ `Sample00Sem` + `RowsSat` 工具进 kit 后，kit 只要 5.36 s（1.55 MB olean），每叶只剩 recipe + core + `decide` + 装配（24.5 s）；把 recipe 再打包成单 `Nat`（224 词 × 24 bit）后叶 **11.3 s / 0.27 MB / 5.5 KB 源**。
7. **LP 打包的边际收益小**：recipe 只有 17 条（224 词），源从 1.5 KB 降到 1.5 KB（持平）；真正的 olean 收益来自「叶不再摊 row3 表与语义」。**LP 不需要 b2 式巨量打包**（landed 本来就没有字面 96×150 矩阵）；b2 的 49× 只在 19.4 MB 大字面叶上成立。

## §4 可推广性（叶数 × 单叶）与结构性下界

- **T11 家族**（7881254908：110 叶/1,192 节点级；6789182745：471 叶）：每叶 **olean −53%**（1.176 MB → 0.546 MB）与 **源 −43%** 可线性外推（每叶数据项 ~200 KB，proof-term 地板 ~345 KB/叶）。
  110 叶 → **oleans 129.4 MB → 60.0 MB（−69.4 MB）**；471 叶 → 554 MB → 257 MB（−297 MB）。**wall/kernel 无收益**（每叶仍 14.3 s kernel；14.3 × 110 ≈ 26 min/盒）。
- **LP 家族**（42,889 bound 终端 / 19,715 图）：按本机口径，kit 一次性 13.7 s（bridge 8.37 + kit 5.36）≈ 1.55+6.70 MB；每叶 landed 27.4 → split 24.5 s（−11%）、packed 11.3 s（−59%，复用参考证书）。
  **舰队账（本地口径）**：现状 42,889 × 27.4 s = 1.175 M s（326 CPU·h）；CertKit（每图一 kit + 每终端 split 叶）= 19,715 × 13.7 + 42,889 × 24.5 = 270 k + 1.051 M = 1.321 M s —— **比现状更差**（kit 重复太大）；若 kit 按「每图一次」且每图平均 2.18 终端：19,715×13.7 + 42,889×24.5 ≈ 1.32 M s。
  ⇒ **LP 的收益来自把 leaf 做成「packed 叶」形态（11.3 s）而不是 split 叶**：19,715×13.7 + 42,889×11.3 = 270 k + 485 k = **755 k s（210 CPU·h，1.56× 本地 / 3.0× 对 bench）**。前提：packed 叶不复用 landed 参考证书，而把 `sample00_check` 的 `decide` 直接跑在 packed 数据上（本模块已含 `recheck`，说明该路可行）。
- **结构性下界（D 口径，`docs/hol-parity-gate.md`）**：
  - **D4**：T11 每叶内容 = 149 节点 ×（4 token + 14 extra/149）+ 解码器 → 数据项实测 200,904 B = **4.12× 优于字面**；LP 叶内容 = 96 行 × 稀疏项 + 17 条 recipe，实测 273,024 B（其中 decoder + 数据 + 证明），相对 landed 6.9×。
  - **D5**：T11 的 **14.3 s kernel 是可实现下界**（同一 DAG 的 43 通道数学在现有 checker 下不可省；分段/表示法实测均无效）。LP 的 decide 7.48 s 同样是 checker 下界。
  - **D3**：T11 7,622 B、LP 5,504 B（叶）；kit 另计（LP 23,896 B + bridge 62,698 B 只写一次）。
  - **D6**：两叶均标准三 / `[propext]`，零 `sorryAx`。
  - **D1**：不变（T11 149 节点 1 叶；LP 96 行 1 终端）。
  - **D2**：证书单位从「Lean 字面结构」变为「打包字（word）流 + 单遍解码器」——这是本 pilot 的格式贡献，规范见 §6。

## §5 预算自报

- Lean 编译 **28 次**（专业：T11 基线 3 + T11 packed 3 + T11 变体 6 + T11 探针 6 + LP bridge 2 + LP kit 1 + LP 叶 3 + LP packed 3 + LP landed 3 + LP 探针 3）；每次 ≤1 lean；单次峰值 RSS 7.70 GB（<24 GB 护栏）；pressure 全程 1。
- 墙钟 ~2.4 h（含读码/设计）；**未触发任何 kill 线**（未新增禁词、未超并发、未改 tracked 文件）。
- 编译失败/重试 6 次（解码器 extraAt tag=0、`List Nat` 打包反效果、模块路径解析 PR-9、Fam 编码顺序、decInsts 终止性、`end` 多余）——全部在 /tmp 内修掉，已记 §7。

## §6 交接：CertKit 接口与风险清单（给 `ixpotpa-collapse-pilot-w1` / 量产）

### 6.1 证书格式（已在两叶上走通）
- **打包流**：`Nat` 字面量（16 进制），LSB-first 定宽字；T11 = 149×24 bit（`op|a<<4|b<<12|tag<<20`）+ 14×5×88 bit（`p0 p1 p2 p3 lit`）；LP = 224×24 bit（`fam, n, idxs…, mults…`）。
- **QR 打包**：`0` = `dZero`，否则 `1 + (zigzag n · 2^40 + d)`（d < 2^40，|n| < 2^47）。
- **解码器**：单趟结构递归（`words k w s`），每个字一次 `Nat` 除/模；实测算力可忽略（LP recipe 解码 + 检查 11.3 s 内含两次 `decide`）。
- **数据等价的信任步**：一律 `decide +kernel` 的 Bool 结构相等（`instEqB`/`instsEqB`，或直接重跑 checker），不用 `native_decide`。

### 6.2 checker API（零改动复用）
- T11：`checkNLI6 preC cert`（`Sound.lean`）+ `checkNLI6_sound`；`T11Pilot.leaf_target_pos`（`AlignP.lean:936`）是叶级零假设终端。
- LP：`farkasCheckCol`（`LPFarkas.lean:326`）+ `farkasCheckCol_sound:443`；`G5.sparseCheck_sound` + `rowsSatisfy_iff_sparse`（`LPRecipeG5Bridge.lean:1274/1218`）；`checkRecipe` 只是别名。

### 6.3 可共享 DAG（建议的 kit 边界）
- **T11**：`AlignP`（每 cert 族一次）+ `CoverTree`/`CT*`（盒表）+ `Common.preC/mkCtx/piLit`；叶只留 `cert` 数据 + 端点 4 条 `norm_num` + `leafCheck`/`leafShape`。端点 4 条可进 kit（它们的陈述只依赖 `lo/hi/cq/wq`，可按盒参数化）。
- **LP**：`LPRecipeG5Bridge`（`emitRow`/`modelOf`/`rowValidOf`/`computeRow_sound`/`coreOfRows`/`sparseCheck_sound`）+ 17 族 `row3<Fam>` + `_spec` + `rowValid3_<Fam>` + `Sample00Sem` + `RowsSat.*` 为 kit（一次）；叶只留 recipe + rows/terms/core + `decide` + `*_rowsSat` 装配 + 终端。
- **共享的判定**：T11 的 149 节点里 cst/coord/常量前缀（13 节点）在 110/471 叶间是同一个子 DAG；跨叶共享它们可省 ~9% 节点（≤1.1×），**不是主杠杆**。

### 6.4 风险清单
1. **池解析（PR-9）**：LEAN_PATH 里只要有一个 entry 含 `Kepler/` 顶层目录，**全部** `Kepler.*` 都只在它下面找；车道池因此必须是**完整** Kepler 树（14 GB）或完全不建 `Kepler/`（本车道用后者：flat 模块 + 主池只读）。→ 量产时必须把 kit **真正编进主池**（编排者做），不要指望车道自建部分树。
2. **`List Nat` 打包反效果**（§3-1）：任何 CertKit 发射器都必须打成单个大 `Nat`/`ByteArray` 字面量；按元素列表会把 olean 推高 ~1.36 KB/元素。
3. **olex 地板**：每叶有 ~345 KB 的 proof-term 地板（T11 端点 `norm_num`）；phaser 目标若定 <300 KB/叶，必须把这 4 条也参数化进 kit 或改成 `decide`。
4. **LP 的 `decide` 7.5 s 不可再压**（checker 下界）；`packed 叶 11.3 s` 与 `split 叶 24.5 s` 的差主要来自「是否重跑参考证书的 proof 脚本」，量产时按目标选形态。
5. **不要用 SegKit 打 DAG 叶**（§3-4），除非先改 `evalStep` 的下标语义（那会动陈述 → SF 通道）。
6. `native_decide`/precompile 仍然禁；本轮所有 `decide` 都是 `+kernel`。

## §7 UNRESOLVED / 偏差

- **U1 跨机**：bench 基线（T11 12.22 s/6.30 GB；LP 53.07 s/5.68 GB）与本机（18.5 s/7.56 GB；27.4 s/7.70 GB）差 1.5–1.9×；本 DELIVERY 的 PASS/FAIL 用**预注册绝对线**判，另给本地基线对照。RSS 绝对线（T11 ≤6.30、LP ≤5.7）在本机**连基线都不满足**，属跨机/负载差异，不是本次回归。
- **U2 源字节口径**：bench 记 T11 11,656 B / LP 36,175 B；本机同模块 `wc -c` = 13,421 / 33,173。已用本机数对照（T11 叶 7,622 对两口径都 PASS；LP 5,504/10,136 对两口径都 PASS）。
- **U3 LP 的 13.4 s 桶**：= 叶内 proof elaboration + `sample00_residual`/`sample00_hcol`/`sample00_lengths` 等 4 个辅助 `decide`，未再细分（profiler 只给顶层两行，UNRESOLVED）。
- **U4 复制池**：本机 `.lake` = 60 GB、磁盘余 15 GiB，**无法复制池**；改用「主池只读 + /tmp flat olean 目录（0 symlink）」的岛协议。新鲜度锚：HEAD `ac6b39694`；`Leaf0.olean` sha256 `06244005…4050` 与本车道重编 olean **逐字节相同**；`AlignP.olean` `1809ece8…`、`SegKit.olean` `50097ed4…`、`LPFarkas.olean` `2f35d9db…` 已记入 Evidence。
- **U5 LP 的 landed 编译需要 bridge olean**（主池无 `LPRecipeG5Bridge.olean`）；本车道用 flat 拷贝 `LpG5Bridge.lean`（源逐字节同 landed，只改模块名）作 kit 基座。landed 基线也用同法（import 行换成 flat 名）——陈述/证明零改动。
- **U6 原版导入路线（`hol-cert-import-recon-w1`）**：本 pilot **未**走 `parse_lpcert.py`→`gen_farkas.py` 的原始 `.dat` 直译路线（时间预算）；该路线与本次 `sample_00` 打包路线的对账留作后续车道（其价值在**新终端**的直接导入，不在于样本叶子已有 G5 真证的对象）。
- **U7 T11 的 kernel 下界未与 HOL 对齐**（HOL 无同对象；`BENCHMARK.md` T11 = STRUCTURAL / NO-COUNTERPART）。

## §8 交付物

- 本文件；`Evidence.md`（命令/RC/逐次实测/公理面/池核验）；`measurements.tsv`（38 行机读全表）。
- `src/`：`T11PackedLeaf.lean`、`LpG5Bridge.lean`（flat kit 基座）、`LpSample00Kit.lean`、`LpSample00Leaf.lean`、`LpSample00Packed.lean`。
- `probes/`：全部测量探针（cert-only/check-only、fold-only、preC-only、decide 隔离、olex 成本拟合、LP axioms）。
- `gen/`：`gen_t11_packed2.py`（T11 单 Nat 打包发射器）、`gen_t11_data2.lean`、`gen_lp_recipe.lean`、`compile_one.sh`、`env.sh`。
- `logs/`：全部编译 `.out`/`.err`。
- **`patch.diff`：无**（纯 `/tmp` pilot；主仓 tracked 零改动；两叶模块若量产需由编排者按 §6.3 的 kit 边界重排路径后另开 SF/DEF-FIX 之外的纯新增车道）。
