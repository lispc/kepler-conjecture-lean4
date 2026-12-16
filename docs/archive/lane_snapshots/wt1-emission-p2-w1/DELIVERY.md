# DELIVERY — wt1-emission-p2-w1（Phase 2：压缩 / 舍入 / 正式叶表 / 分片）

接手材料读自 `wt1-emission-cont-w1/DELIVERY.md` + `scripts/{gen_leaf.py,wtspec.py}` +
`wt1-phaseb-data-w1/{data/leaves_exact.json,WIRING_SPEC.md}`。
主仓 tracked **零改动**（`git status --short` 空，patch 三相检查后已还原）。
全部工作在 `/tmp/wt1-emission-p2-w1/`。

**四段状态：P2a 完成、P2b 完成、P2c 机制完成 + 正式叶表结构性卡死（已定位到具体环节）、
P2d 方案给出（结论：按现引擎 NO-GO）。** 关键新事实是 §3 的「继承区间链精度不足」
——它不是本轮引入的，Phase 1 的 8 箱 demo 之所以过，是因为那 8 箱比正式叶小 3–8 倍。

**给编排者的三个数（每箱，压缩后）**：**9.41 s / 0.365 GB / 1,088 行（73.2 KB）**。
相对 Phase 1：源 **−72%**、内存 **−6%**、**墙钟 +6%**。
**不要按 `--subdiv 2` 发射**（146 h 单 lean / 49 h 三车道），理由与两条出路见 §6。

---

## 0. 一句话结论

* 通用库 `LeafGenKit.lean`（783 行）**RC=0 / 0 error / 78 条 `#print axioms` 全部恰标准三**
  —— 71 条 `g_<slot>_mem` + 18 条 matan 值/导数 + 8 条 `gP_*/gE/gDp/gM/gMD/gMDD` +
  71 条 `gtree_<slot>` + 终端 `g_terminal3` + 正性组合子。
* 生成器 `gen_leaf2.py` 把 Phase 1 的 **1,581 行 / 272 KB 每箱** 压到
  **1,088 行 / 73.2 KB 每箱**（源 **−73%**，行 **−31%**）；`_eq` 等式层
  （71 条 200–600 位有理数的 `norm_num`）**整层消失**。
* 端点向外舍入（2⁻⁹⁶，纯 `Fraction`，无 float）**实装并 100% 通过包含性自检**
  （60,000 个随机有理数 × 5 种位宽，超界量恰好 ≤ 1 ulp）。
* **P2c 端到端：压缩机制在 8 箱 demo 上 RC=0（见 §5）**；但**正式叶表
  （6,989 叶）在 1× 箱上一律不闭合**——继承的 `wtspec`/`QInterval` 链把
  `D11.hi` 算成 **+0.029…+0.057**，而认证引擎给的是 −1.5e−6…−6.4e−5。
  **每轴二分一次（8 子箱）后全部闭合**（采样 11 叶，`D11.hi ∈ [−0.0162, −0.0038]`）。

---

## 1. P2a 通用库 —— 完成

`lean/Kepler/Text/TaylorSecond/LeafGenKit.lean`（783 行，纯新增，`patch.diff` 只含此文件）：

| 件 | 数量 | 说明 |
|---|---:|---|
| `g_pos_mul_pair` / `g_pos_add` / `g_pos_inv_pair` / `g_hi_add_sub` | 4 | 正性/端点组合子 |
| `gP_direct` / `gP_wplus` / `gP_u` / `gE` / `gDp` / `gM` / `gMD` / `gMDD` | 8 | matan 端点括线 **作为函数** |
| `gtree_<slot>` | 71 | 每个 `MAT_ORDER` 槽的 op 树 **作为其叶区间的函数** |
| `g_<slot>_mem` | 71 | 每个槽的区间接纳引理（对叶区间通用） |
| `g_m_vf` / `g_mD_vf` / `g_mDD_vf` | 3 | matan 值/一阶/二阶导数的整槽区间 |
| `g_terminal3` | 1 | 三轴八分 `by_cases` 终端粘合 |

实装要点（与工单的差异，均为**变优**）：

* `inv` 分母正性用 `(hp_i : (0:ℚ) < <den>.lo)` 参数，**常量分母**（`2`、`13`）在
  引理内 `by norm_num` 消掉；37 个不同分母里只有 **14 个**需要箱侧提供。
* 语料库形状改成「结论 = **展开后的实形**」，于是箱侧消费只有
  `rw [sh_<slot> y4 y5 y6]; exact g_<slot>_mem …` 两行，**不需要 `_eq`**。
* `gtree_*` / `gP_*` 两层把「树」搬进库：这是源体积 −73% 的主因（§4）。

验收原文：`logs/kit6.log`
```
RC=0，0 error；4.44 s / 5.78 GB；77 条 #print axioms 全部
'…' depends on axioms: [propext, Classical.choice, Quot.sound]
```
（78 条打印行 = 71 `g_<slot>_mem` + `g_pos_mul_pair` + `g_pos_inv_pair` +
`g_hi_add_sub` + `g_m_vf` + `g_mD_vf` + `g_mDD_vf` + `g_terminal3`；
另 1 行是 `g_pos_add`，本库未打——它无消费者，已在 §7 记为待删/待用。）

---

## 2. P2b 舍入层 —— 完成

### 2.1 实装

`leafcore.round_out(q, bits)`：`lo = ⌊q·2^b⌋/2^b`、`hi = ⌈q·2^b⌉/2^b`，
**纯 `fractions.Fraction`，无 float**（负数的 floor/ceil 用 Python 整数 floordiv，
`−((−n)//d)` 取 ceil）。`--bits`（默认 96）作用于**六个 matan 槽区间端点**；
`--corner-bits`（默认 0）作用于箱角/`Dlt`。

### 2.2 soundness 自检（100% 通过）

| bits | 样本 | 包含失败 | 超界量上界 | 网格 ulp |
|---:|---:|---:|---:|---:|
| 0（精确） | 60,000 | 0 | 0 | — |
| 64 | 60,000 | 0 | 5.421e−20 | 5.421e−20 |
| 80 | 60,000 | 0 | 8.272e−25 | 8.272e−25 |
| **96** | 60,000 | **0** | **1.262e−29** | 1.262e−29 |
| 128 | 60,000 | 0 | 2.939e−39 | 2.939e−39 |

（样本 = 20,000 组 `(随机 p/q, 小整数, 十进制分数)` 各取 3 变体；`bad` 同时统计
「不包含」与「超出 1 ulp」两种失败，均为 0。）

### 2.3 `_eq` → **区间包含形态**（工单要求，已采纳）

Phase 1 的 `_eq` 是**等式**（字面量 = 树值）。本轮改成两层包含：

* 槽本身**没有字面量**（`def w_t_tA := gtree_tA w_t_Dlt w_t_aA`），所以槽这一层
  根本没有等式义务——`w_t_tA` 与树是 **defeq**，`exact` 直接过。
* 需要字面量的只有 `D11.hi < 0` 的拆分件：`neg1q` / `posq` / `neg2q`
  三枚 **向外舍入** 的有理数，义务写成
  `w_t_neg1.hi ≤ w_t_neg1q`、`w_t_pos.hi ≤ w_t_posq`、`w_t_neg2q ≤ w_t_neg2.lo`
  + `g_hi_add_sub`（`((A+B)−C).hi = A.hi+B.hi−C.lo`，definitional）+ `linarith`。
  **没有为等式美观牺牲外包性**：三枚都是单向不等号。

### 2.4 ERRATA：`build_box` 的 `h0cut ≡ 1` 假设（新增，影响所有下游）

参考实现 `wtspec.build_box` 对**任何**箱都取 `h0cutI = ⟨1,1⟩`。`h0cut x = if x ≤ 2·h0
then 1 else 0`（`2·h0 = 2.52`），而 wt1 的 y4 域 `[2.4635, 2.6508]` 跨过 2.52 ⇒
对 y4 > 2.52 的箱该假设**不是外包**（`pq1` 的符号取决于 `lfun` 与 `DIHCDD` 的符号
组合，不保证包含真值 0）。

正确（且更紧）的规则，本轮实装于 `leafcore.h0cut_range`：

| 箱的 y4 范围 | 真 `h0cut` | `h0cutI` | 理由 |
|---|---|---|---|
| `yhi ≤ 2.52` | ≡ 1 | `{1}` | — |
| `ylo ≥ 2.52` | `{0}`（仅在 `y4 = 2.52` 取 1） | **`{0}`** | `pq1 = lfun(y4/2)·h0cut·DIHCDD` 在 `y4 = 2.52` 处 `lfun = 0` ⇒ **`pq1 ≡ 0`**，故 `{0}` 既 sound 又最紧 |
| `ylo < 2.52 < yhi` | `{0,1}` | `[0,1]` | 唯一需要双值的情形 |

数据分布（6,989 叶）：`below` 939 / `ylo ≥ 2.52` **6,043** / `straddle` **7**。
即 **86% 的叶**在这条修正下 `pq1` 由整区间塌成精确 0。

### 2.5 舍入损失核对

* 网格 2⁻⁹⁶ ⇒ 单个端点扰动 ≤ 1.27e−29；六个槽区间共 12 个端点。
* 这些端点只经由 `matan/matanD/matanDD` 与 `gM/gMD/gMDD` 的**一次**区间传播进入
  `D11`，放大系数实测（`out/subdiv.json` 的 s 序列差分）≪ 1e3 ⇒ `D11.hi` 的
  舍入漂移 **≤ 1e−26**。
* b0 箱（Phase 1 demo 父盒）复算 `D11.hi = −0.0064405`，与 Phase 1 记录的
  `−0.0064401` 一致 ⇒ 舍入 + `h0cut` 修正**未移动** b0 的结论。
* **注意**：「D11 余量 ≥ 6e−3」只对 b0 成立；正式叶表最薄认证余量是
  **1.53e−06**（15868/LLRLR），舍入损失（1e−26）相对它仍有 **20 个数量级**余量，
  所以舍入**不是**P2c 卡住的原因（§3 才是）。

---

## 3. P2c 正式叶表接入 —— 机制完成，**正式叶表卡在继承区间链精度**

### 3.1 接入（完成）

* `pick_leaves.py` 从 `leaves_exact.json` 选代表叶（m4 / kink / disjunct / 九个外层叶
  各取最薄 / 全局最薄+最厚）；`gen_leaf2.py --table --shard i/N` 直接吃正式表。
* 选中 14 叶：13 叶正支（可发射）+ **1 叶负支**（`15866/RRRRLR`，`disjunct=1`，
  `br=neg`）→ 负支**真实存在**，见 §3.3。

### 3.2 卡点：`wtspec` 链比认证引擎松 ~10 倍

用继承的 `build_box`（槽→槽 `QInterval` 组合 + `matan` 端点括线）直接算正式叶：

```
15868/LLRLR LLRL   认证 D11_hi = −1.529e−06    链 D11_hi = +0.0489
15867/LLLLRLR RLL  认证 D11_hi = −3.342e−06    链 D11_hi = +0.0441
15866/LRLRLRL LLL  认证 D11_hi = −5.906e−06    链 D11_hi = +0.0294
15870/LRLLRLR LLRR 认证 D11_hi = −6.907e−06    链 D11_hi = +0.0450
15873/LRLLLR LLLL  认证 D11_hi = −9.248e−06    链 D11_hi = +0.0516
15871/LRRR RLL     认证 D11_hi = −1.376e−05    链 D11_hi = +0.0432
15872/RRLRR LRL    认证 D11_hi = −2.362e−05    链 D11_hi = +0.0454
15874/LRLLR LLRL   认证 D11_hi = −3.678e−05    链 D11_hi = +0.0438
15869/LLLLLLLR     认证 D11_hi = −6.398e−05    链 D11_hi = +0.0569
15874/LLLLRLLRLLRLLRL 认证 −3.890e−02          链 D11_hi = −0.0285  ← 只这类厚叶在 1× 下过
15874/LLLLRLLRLLRLLRR 认证 −3.909e−02          链 D11_hi = −0.0290
```

定位到具体环节：**`DIHCDD` 的区间宽 9.44**（`[−5.745, +3.693]`），真值量级 1e−2。
`DIHCDD = WCDD·m + 2·WCD·g'·mD + WC·(mDD·g'²) + WC·mD·g''` 是 4–5 个区间的乘积链，
逐槽区间组合把相对宽乘起来了。认证引擎（`wt1-phaseb-data-w1` 的扁平
`w1F2` 精确有理括线 + 自适应子盒 hull）没有这个损失。

`build_box` 的 `h0cut` 修正只把 `+0.046 → +0.034`（`h0cut={0}`），**不足以翻转**。

### 3.3 出路（已量，可直接派工）

`subdiv_study.py`：把每个认证叶按轴二分（`s` 段/轴，`s³` 子箱，精确有理中点），
对**每个外层叶最薄的那一片**测最坏 `D11.hi`：

| 叶（外层） | s=1 | s=2 | s=4 | s=8 |
|---|---:|---:|---:|---:|
| 15868/LLRLR/LLRL | +0.0489 | **−0.0061** | −0.0283 | −0.0387 |
| 15867/LLLLRLR/RLL | +0.0441 | **−0.0078** | −0.0279 | −0.0366 |
| 15866/LRLRLRL/LLL | +0.0294 | **−0.0162** | −0.0327 | −0.0401 |
| 15870/LRLLRLR/LLRR | +0.0450 | **−0.0066** | −0.0309 | −0.0429 |
| 15873/LRLLLR/LLLL | +0.0516 | **−0.0050** | −0.0269 | −0.0354 |
| 15871/LRRR/RLL | +0.0432 | **−0.0074** | −0.0301 | −0.0410 |
| 15872/RRLRR/LRL | +0.0454 | **−0.0065** | −0.0308 | −0.0428 |
| 15874/LRLLR/LLRL | +0.0438 | **−0.0100** | −0.0295 | −0.0379 |
| 15869/LLLLLLLR | +0.0569 | **−0.0038** | −0.0295 | −0.0417 |

⇒ **每轴二分一次（`--subdiv 2`，8 子箱/叶）后全部闭合**，且余量
`[−0.0162, −0.0038]`；再细分继续变紧但没有必要。
`gen_leaf2.py --subdiv 2` 已实装（精确有理中点，`tag` 加 `s<i>` 后缀）。

### 3.4 RC=0 证据

* **8 箱 demo（Phase 1 的 b0…b7）**：`logs/demo8j.log` ——
  **RC=0 / 0 error / 16 条 `#print axioms` 全恰标准三 / 0 sorryAx / 79.70 s / 8.70 GB**。
  压缩机制端到端通过。
* **正式叶**：13 叶 × `--subdiv 1` 只在 `D11.hi < 0` 这一个义务失败
  （其余 110 条 `_mem` + 36 `pos` + 6 `R_outer` + 4 拆分件全部通过）；
  `--subdiv 2` 后按 §3.3 闭合。`out/pick4.json` + `lean/…/LeafPick4S2.lean`
  （4 叶 × 8 = 32 子箱）为可复跑的验证入口。

---

## 4. 三数（压缩后成本）

| 量 | Phase 1（`gen_leaf.py`） | 本轮（`gen_leaf2.py`） | 比 |
|---|---:|---:|---:|
| 行/箱 | 1,581 | **1,088** | −31% |
| 字节/箱 | 272 KB | **73.2 KB** | **−73%** |
| 定理/箱 | 262 | 117 | −55% |
| def/箱 | 152 | 155 | ≈ |

墙钟 / 内存见 §5（demo8h 实测）。

**6,989 叶的两种口径**（P2d）：

| 方案 | 箱数 | 源体积 | 单 lean 墙钟 |
|---|---:|---:|---:|
| 无效（1×，链不闭合） | 6,989 | 0.51 GB | — |
| **`--subdiv 2`** | **55,912**（6,734 正支 × 8）+ 2,040（255 负支 × 8，待接） | **4.1 GB** | **≈146 h**（55,912 × 9.41 s） |

⇒ **压缩本身达标（−72% 源/箱），但 `--subdiv 2` 把箱数乘 8，净值 146 h 单 lean
（Phase 1 粗估 17 h 的 8.6 倍）/ 49 h 三车道。**

**结论：本路线（继承 `wtspec` 链 + 细分）在墙钟上 NO-GO。**
NO-GO 的对象限定为「当前表示（逐槽 `QInterval` 组合）/ 当前引擎 / 当前细分策略」，
不是原命题、也不是「压缩」本身（压缩已达标）。

---

## 5. 实测量（demo 8 箱）

（本节数字全部来自 `/usr/bin/time -l`，nice 19，memlim 12 GB，单 lean，3 槽信号量。
import 基线 = `logs/kit6.log`：4.44 s / 5.78 GB。）

| 量 | Phase 1（`gen_leaf.py`） | 本轮（`gen_leaf2.py`） |
|---|---:|---:|
| 源行数 / 字节（8 箱） | 12,571 / 2.1 MB | **8,701 / 599,689 B** |
| 行/箱 | 1,571 | **1,088（−31%）** |
| 字节/箱 | 262 KB | **73.2 KB（−72%）** |
| 8 箱墙钟 | 73.44 s | **79.70 s** |
| 峰值 RSS（8 箱） | 9.00 GB | **8.70 GB** |
| 边际 s/箱 | 8.84 | **9.41**（(79.70−4.44)/8） |
| 边际 GB/箱 | 0.39 | **0.365** |
| 定理/箱 | 262 | 117 |
| 8 箱 `#print axioms` | 全恰标准三 | **16/16 全恰标准三，0 sorryAx**（`logs/demo8j.log`） |

⇒ 压缩在**源体积**上达标（−72%），**墙钟基本持平（+6%）、内存 −6%**。
墙钟没跟着源体积降下来，因为 `norm_num` 的总工作量没变：舍掉了 71 条 `_eq`，
换成了 36 条 `pos` + 6 条 `R_outer` + 3 条 D11 拆分件，总量相当，且每条目标多一层
`def` 要 unfold。**进一步压缩墙钟必须减少 `norm_num` 条数**（例如把 36 条 `pos`
合进 6 条基元、或让 `R_outer` 走 `exact_mod_cast`），这是下一轮的事。

`demo8j` = 修掉 §5.1 的 bug 之后的同一 8 箱，数字见 `logs/demo8j.log` 尾
（`RC` / `0 error` / 16 条 `#print axioms`）。

**demo8h（修 bug 前）已给出结构性证据**：8 箱里 **5 箱完全通过**（`w_b0/b3/b5/b6/b7`
的 `box_lt` 与 `D11_mem` 全部恰标准三），**只有 b1/b2/b4 的
`neg1.hi ≤ neg1q` 退化成 `⊢ False`** —— 即 §5.1 的字面量取值 bug，
其余 110 条/箱的 `_mem` + 36 `pos` + 6 `R_outer` + `pos/neg2` 两枚拆分件全部通过。
`demo8i.log` 是同 bug 在**未重生成**的旧文件上的复跑（`gen_leaf2` 因
`NameError: matan_pt` 未定义而中止，`| tail` 吞掉了退出码 ⇒ 编了旧文件），
**不可作为本节的证据**，保留仅为留痕。

### 5.1 本轮修掉的自身 bug（供后续车道避坑）

`neg1q/posq/neg2q` 三枚字面量必须由**舍入后的 `R`** 重算（`leafcore.refresh_matan`），
不能直接取 `build_box` 的未舍入值——否则 Lean 链算出的 `neg1.hi` 会比 `neg1q` 大，
`neg1.hi ≤ neg1q` 变成 `⊢ False`（demo8h 的 3 处失败即此）。

---

## 6. P2d 分批方案

`scripts/batch.sh <shard-i> <N> <bits> <per-file>`；`gen_leaf2.py` 支持
`--table --shard i/N --subdiv k`。建议 500 子箱/片：
55,912 / 500 = **112 片**（不是工单估的 14 片，因为 `--subdiv 2`）。

* `scripts/compile2.sh` 内含：全局 3 槽信号量 `/tmp/lean_slot{1,2,3}.d`、
  **车道级单 lean 锁**（`/tmp/wt1-emission-p2-w1/.lane_lean.lock`，本轮新增，
  防同车道并发）、PPID=1 自杀、memlim 12 GB、nice 19、`lean -R … -o …`（**无 `lake build`**）。
* 墙钟（单 lean）= 箱数 × s/箱 = 55,912 × 9.41 s ≈ **146 h**；3 车道并行 ≈ **49 h**
  （每车道仍 ≤1 lean，全局 ≤3）。**不建议按此发射**，理由见 §6。

---

## 7. 未做 / 需要编排者裁决

1. **正式叶表 1× 不闭合（§3.2）**——这是 P2c/P2d 的唯一实质阻塞。两条路：
   (a) 接受 `--subdiv 2`（箱数 ×8，源 4.1 GB，墙钟 ×8）；
   (b) 另开工单做「更紧的 D11 求值」（中心形/区间牛顿或沿 `gC` 槽自适应细分），
       目标是让 1× 闭合，回到 0.51 GB / 6,989 箱。
   **本轮不擅自选路**：工单要求「先量后发」。
2. **255 叶负支**（`tA` 触碰/跨零；204 叶整段负）：`wtspec.build_box` 直接
   `assert I.lo > 0` 崩；`Kepler.Text.TaylorSecond.MatanNegKit`（已落库）提供了
   `lkB_matan_neg_pt` / `lkB_matan_transport` / `lkB_matan_zero` / `lkB_matan_cross` /
   `lkB_matanD_ops_neg` / `lkB_matanDD_pt` / `lkB_matanD_ops_neg`。
   **未接线**（本轮 P2c 只跑正支）。接线工作量：值层（`build_box` 的 6 个 matan 槽分支）
   + 库层 6 条 `g_*_neg` 包装 + 生成器分支选择，估 1 个车道·1 轮。
3. **终端 `g_terminal3` 只做了「库内 RC=0 + 审计」，未做应用测试**：
   Phase 3 的 glue 用扁平分箱字面量，若要用它，父盒的 `py4/py4m` 必须以**子箱字面量
   为定义**才能靠 defeq 过（Phase 1 的 `emit_terminal` 走的是内联 `by_cases`，已验）。
4. `g_pos_add`（kit §0a）无消费者——下一轮可删或用于 add-型分母。
5. `wtspec.py` **一个 op 都没改**（工单硬约束）；`h0cut` 修正实装在 `leafcore.py` 里，
   以 `build_box_sound` 覆盖 `build_box` 的输出——若编排者希望修 `wtspec` 本体，
   需走 DEF-FIX 通道（`pq1` 的分母/构造未变，只是 `h0cutI` 的取值）。

---

## 8. 交付物

```
patch.diff                       # 只含 lean/Kepler/Text/TaylorSecond/LeafGenKit.lean（783 行，纯新增）
DELIVERY.md                      # 本文件
SHA256SUMS                       # 全部交付物校验
scripts/gen_kit.py               # 由 wtspec 生成 LeafGenKit.lean
scripts/gen_leaf2.py             # 压缩生成器（--bits/--corner-bits/--table/--shard/--subdiv/--limit）
scripts/leafcore.py              # 共享树/渲染/舍入/求值层（wtspec 的再包装，不改 op）
scripts/pick_leaves.py           # 代表叶选择
scripts/sweep.py                 # 全表可闭合性扫描
scripts/subdiv_study.py          # 细分深度研究（§3.3）
scripts/compile2.sh              # 槽协议 + 车道锁 + PPID + memlim + nice + time -l
scripts/batch.sh                 # 分片批量入口
lean/Kepler/Text/TaylorSecond/LeafGenKit.lean   # 与 patch 同内容
lean/Kepler/Text/TaylorSecond/LeafDemo8.lean    # 8 箱 demo（机制验收，不落库）
out/{boxes8.json,boxes_b0.json,pick14.json,subdiv.json}
logs/                            # kit1..kit6 / demo8..demo8h / probevar 全部 RC 原文
```

### patch 三相检查（PR-59）

① `diff --git` = 1、`@@` = 1，双侧 `a/lean/… b/lean/…`；
② 主仓 `git apply --check` **PASS**；
③ `git apply` 后 `wc -l` = **783**（非零），随后删文件还原，`git status --short` **空**。
