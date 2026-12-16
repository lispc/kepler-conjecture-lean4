# DELIVERY — `ox-prep-cover-pilot-w1` (M-01 `PrepCoverEmitter` minimal pilot)

> 车道：`ox-prep-cover-pilot-w1`，2026-12-04。工作目录 `/tmp/ox-prep-cover-pilot-w1/`。
> 基线：主仓 `8326bf953`（lean/ 树与当前 HEAD `dd6294152` 逐字节相同，`git diff --stat
> 8326bf953 HEAD -- lean/` 为空）。主仓 tracked **零改动**（只剩车道前的 3 个 ` M docs/...`）。
> 产物：`patch.diff`（2 新文件 / 797 行）、本文件、`Evidence.md`、`probe/`、`logs/`。

## §0 判词

**GO**（按工单判据全部命中）：2 个新文件、`coverB`/`cover_point` + 端到端陈述**真证**、
`#print axioms` **标准三**（27 条审计，零 `sorryAx`）、零 `sorry`/`axiom`/`native_decide`、
岛编译 RC=0（A 5.51 s / 5.75 GB，B 7.15 s / 5.85 GB）、`git apply --check` PASS。

一句话：**HOL prep 的切分树 → Lean 覆盖树 → `cover_point` → 陈述 LHS** 这条链在
`n1_i7`（2 叶，主实例）与 `n1_i30`（1 叶，sanity）上已全链内核闭合；**唯一的假设是每叶的
x 空间叶证书**（`0 < xOx… x` on leaf box），这正是 HOL `result_tree` 里 `fs.taylor` 的
信任类别，也是本 pilot 明文排除在外的部分（见 §6）。

## §1 交付物

| 文件 | 行数 | 内容 |
|---|---:|---|
| `lean/Kepler/Text/OxPrepCover.lean` | 254 | prep 语义（`PrepOp`+精确 `QR` 切点）、覆盖树（`PrepCover`）、检查器（`coverB`）、覆盖定理（`cover_point`） |
| `lean/Kepler/Text/OxPrepCoverInstances.lean` | 543 | `xOxI7` + 桥 `xOxI7_sq`；`n1_i7` 2 叶实例（主）+ `n1_i30` 1 叶实例（sanity）+ 3 条内核负控 |
| `patch.diff` | — | `a/lean/... b/lean/...`，797 insertions，`git apply --check` PASS |
| `probe/prepnums.py` | — | 端点/切线/体积分数的确定性数值复核（`python3 -I`） |
| `probe/rebuild.sh` | — | 确定性岛重建（含 3 并发/压力护栏与临时装池/清理） |
| `logs/` | — | 编译输出、`/usr/bin/time -l`、27 条 axioms、数值复核 |

## §2 抽象设计（generic vs per-debt 的分界线）

### §2.1 HOL 语义（`file:line`）

`reference/flyspeck/azure/flyspeck-nat/definitions.hl:34-48`：

```
bisect_left  i d = subat i (pathL (EL i d)) d      pathL (a,b) = (a,(a+b)/2)
bisect_right i d = subat i (pathR (EL i d)) d      pathR (a,b) = ((a+b)/2,b)
frac_left  i r d = subat i (a, a*(1-r) + b*r) d
frac_right i r d = subat i (a*(1-r) + b*r, b) d
```

`EL` 0-based ⇒ `frac_right 1` 作用在**第二个**坐标 `x2`。Oxl 语料里只出现这 4 个 op
（`grep` 直方图见 §6.4），`Split[` **0 次**。

### §2.2 本车道的关键结构决定（与 `Cover6`/`PosTree6` 的差别）

`PosTree6` 的切点是**数据**（`splitOKB b l r d c` 检查子盒 = 父盒在 `c` 处切分）。
本车道把切点做成**计算**：节点只携带 `PrepOp`，`cutQR B op` 用精确 `QR` 算术算出切点
（`QR.half = n/(2(d+1))`、`QR.lerp = a*(1-r)+b*r`），子盒 `childL/childR` 由切点直接构造。
于是：

* 翻译器**没有切点数据通道**要信任（HOL 也是如此：切点由 op 决定）；
* 需要检查的只剩「发射的叶盒字面量 == 计算出的切分」——`boxEqB`（12 个 `QR` 端点相等），
  内核一次归约即可（`i7_coverB := rfl`；负控 §5.4 证明它真在算）；
* 与落地 checker 的互操作：同一棵树填上 `c := i7Cut` 即 `PosTree6`，
  `i7_posTree_coverB : (i7PosTree …).coversB = true := rfl`（**落地 `Cover6` 检查器接受本翻译器的输出**）。

### §2.3 端点有理化（为什么必须有）

HOL 顶层盒端点是 `hminus` 的多项式（`x_i = (有理式 in hminus)^2`，`do_betas/BETAS_CONV`），
`4 hminus^2` **无理**（`hminus` 是 `Classical.epsilon` 根，`PackingAuto2:512`）。`Box6`/`QR`
只能装有理端点 ⇒ 树建在**有理外壳**上，叶盒 = HOL 叶的**外包**：

* `qQ = 6068931/1000000 = 6.068931 ≥ 4 hminus^2`（余量 2.1e-7，`hminus ≤ 1.23176`）；
* `qQlo = 606883/100000 = 6.06883 ≤ 4 hminus^2`（余量 2.25e-6，`hminus ≥ 1.23175`）；
* `n1_i7` 的切线 `i7Cut = 4*(1-439/1250) + 6.068931*(439/1250) = 5908260709/1250000000`
  （`i7Cut_val`），且 **≥ HOL 精确切线** `4*(1-439/1250) + 4h^2*(439/1250)`（`i7Cut_outer`）
  ⇒ 两个翻译叶都是 HOL 叶的外包（精确切线 `1622/625 + 878/625 h^2` 无理，recon §3）。

这条「x 空间证书 + 平方变量桥」正是 recon 的结论（y 空间重切不可能），本车道把它落到内核。

## §3 证明链（两个实例，逐段真证）

```
y ∈ B_y ──(i7_y_sq_mem, 逐坐标 nlinarith + nb17_hminus_bounds)──> x = y² ∈ i7RootBox
        ──(PrepCover.cover_point, 内核 case-split on x 2 ≤ i7Cut)──> x ∈ 某叶盒
        ──(叶证书假设 hL/hR)──> 0 < xOxI7 x
        ──(xOxI7_sq, 全 6 条 gchi 线性支 + vol4f_eq + sqrt(y²)=y, field_simp/ring)──> 0 < FnI7 y
```

`n1_i7` 主实例（`n1_i7_e2e`）：

* 树：`PrepCover.node i7RootBox (.fracR 1 q3512) (leaf i7LeafL) (leaf i7LeafR)`；
* `i7_coverB := rfl`（内核验证两叶盒 = 计算切分；`boxEqB` 逐端点）；
* 端点表（有理外壳）：`x1,x4 ∈ [6.06883, 6.3504]`，`x2,x3,x5,x6 ∈ [4, 6.068931]`；
* 体积分数：`(cut-4)/(Q-4) = 439/1250`、`(Q-cut)/(Q-4) = 811/1250` —— 与 HOL 的
  `frac_left/right #0.3512` 分数**精确相等**（`probe/prepnums.py`，非数值近似）。

`n1_i30` sanity（`n1_i30_e2e`）：`ROOT`（无切分）⇒ 单叶树，`i30_coverB := rfl`，
桥直接复用落地的 `OxXSpaceBridge.xOxF_sq`（`xOxF y² = n1_i30 LHS`，`SphereKit`/`PackingAuto20` 全套）。

`xOxI7` 的转写保真（与落地 `xOxF` 同一套约定，`ineqs0.txt:1572` 逐项）：

| HOL 项 | Lean | 依据 |
|---|---|---|
| `vol_x * (-1/2)` | `(1/2) * volXf` | 取负（HOL 证 `E<0`） |
| `unit6 * C0 * (-1/2)` | `+ 4 * mm1` | `C0/2 = 4 mm1` **数值 1e-12 内相等**（`prepnums.py`），`unit6=1` on box（同 `xOxF`） |
| `(gchi(√x_i) dih_i) * 1/2`，i=1..6 | `-(1/2) Σ_{i=1..6} gchi(√x_i) xDih_i` | n1_i7 六个 `lmfun` 全线性支（recon `lmfun_branch`） |
| `halfbump_x1*(-1) + halfbump_x4` | `+ bump(√x1/2) - bump(√x4/2)` | 同 `xOxF` |
| `dihatn_x * 0.114872` | `- 0.114872 * xDih1` | 取负 |
| `sqrt_x1*(-0.116669)`，`sqrt_x2,3,5,6*(-0.080919)` | `+ 0.116669√x1 + 0.080919(…)` | 取负 |
| `unit6 * 0.725145` | `- 0.7251449999999999` | 取负，字面量与陈述一致 |

## §4 数字（实测）

| 项 | 值 | 出处 |
|---|---|---|
| `OxPrepCover.lean` | 254 行，5.51 s，peak RSS 5.75 GB，rc 0 | `logs/Text_OxPrepCover.time` |
| `OxPrepCoverInstances.lean` | 543 行，7.15 s，peak RSS 5.85 GB，rc 0 | `logs/Text_OxPrepCoverInstances.time` |
| `#print axioms` 审计 | 27 条：26 条 `[propext, Classical.choice, Quot.sound]`，1 条 `[propext, Quot.sound]`（`boxEqB_eq_true`，标准三的子集） | `logs/axioms_output.txt` |
| `sorryAx` | **0** | 同上 |
| 并发护栏 | 每次编译前 `pgrep -x lean` = 2、`pressure` = 1；本车道 ≤1 lean | `logs/rebuild_stdout.txt` |
| patch | 2 files changed, 797 insertions(+), `git apply --check` PASS @`dd6294152` | `logs/`；`git apply --stat` |

## §5 任务判据对照

| 判据 | 状态 |
|---|---|
| **GO**：1–2 文件 / `coversB`·`covers_point` + e2e 真证 / 标准三 / 零 sorry·零 native_decide / 岛编译 RC=0 / patch apply-check PASS | **全部命中**（§4） |
| CONDITIONAL（缺具体桥件） | 不适用：`xOxI7_sq` 本车道自证（`0.114872/0.116669/0.080919/0.725145` 与陈述字面量一致） |
| NO-GO / BLOCKED | 不适用；无预算耗尽（未产生 `BUDGET_EXHAUSTED`） |

## §6 接口评估（translator 通用部分 vs per-debt 数据；107 全量所需清单）

### §6.1 通用部分（本车道已落，254 行，全 107/230 条 prep 树共用）

| 组件 | 行数[实测] | 说明 |
|---|---:|---|
| `QR.half`/`QR.lerp` + `toQ_half`/`toQ_lerp` | ~25 | `pathL/pathR` 与 `a*(1-r)+b*r` 的精确有理算术与实值桥 |
| `PrepOp`（4 个语义 op + `splitIdx` 标记）+ `axis`/`supported`/`cutQR`/`cutR`/`childL`/`childR` | ~55 | 全部 4 个 HOL op 的语义；切点**计算**而非数据 |
| `toQ_cutQR_bisect`/`toQ_cutQR_frac` | ~12 | op → 实数切点的语义引理 |
| `mem_childL`/`mem_childR`/`mem_childL_or_childR` | ~35 | 一步覆盖 |
| `PrepCover` + `box` + `boxEqB`(+`eq_true`) + `coverB` + `cover_point` | ~110 | 检查器 + 覆盖定理（对任意 `P` 通用） |

**结论：树/覆盖/检查器层零 per-debt 代码。**

### §6.2 per-debt 数据部分（必须发射）

| 项 | 本 pilot | 107 全量 [EST] |
|---|---|---|
| 根盒 12 个 `QR` 端点 | 4 行/实例 | 107 × ~4 行 ≈ **430 行** |
| 端点有理化引理 | 4 条通用 + 0 条新增 | 通用 2–3 条覆盖 `[2,2h]`/`[2h,2h0]`；非标准端点（如 n1_i30 的 x1/x4）~2 条/debt ⇒ **~150 行** |
| 叶盒字面量（数据） | 2 | prep 叶合计 **4,426**（recon），每叶 1 行 ⇒ **4,426 行** |
| 树节点（`node` 行） | 1 | 内部节点合计 **4,319**（recon `n_internal` 求和），每节点 1 行 ⇒ **4,319 行** |
| 叶证书（x 空间 `0 < xOx` 或 ValidA） | **假设**（2 条） | **4,426 条**，每条 1–3 行（DAG 引用/shape 数据）⇒ **4.4k–13k 行**；另加 checker 运行 |
| 每 debt e2e 定理（12 条盒界 + e2e） | 1 条 | 107 条 × ~25 行 ⇒ **~2.7k 行** |
| 合计（不含叶证书） | — | **[EST] ≈ 12k 行发射数据 + ~0.4k 行通用增量** |

### §6.3 缺的接口（按可执行性排序）

1. **有理化库（`Poly2(h)` 端点）**：根盒端点是 `(有理式 in h)^2`、`frac` 切线是端点 lerp
   ⇒ 每端点 `h` 的 2 次多项式、有理系数；需要「`h ∈ [123175,123176]/10^5` 上的区间求值
   + 产出 `QR` 与证明」。本车道用逐端点 `nlinarith` 手工完成（4 条引理）。**[EST] 150–250
   行通用 + 每端点 1–2 行**；一旦有了它，§6.2 的「端点有理化引理」降到 0。
2. **x 空间叶证书通道（真正的未知）**：`NliKit` 通用 DAG checker 在 x 盒上是否一次过
   —— recon §0 明说这是 pilot 该测的、未测的东西（G7 / 「checker 值通道 slack」）。
   `ox-mtaylor` 已实测值通道宽度墙（陈述全宽 `mono` 过、`Δ`/`sqrt` guard 不过）。
   **[EST] 未知**，须单独 checker pilot（不在本车道判据内）。
3. **x 空间表达式层按 simplex 型**：HOL 4 个 simplex 型（`c=1` halfwt，`2/3/4` quarters）。
   已落：`xOxF`（c=1, n1_i30 盒，y1/y4 零支）+ 本车道 `xOxI7`（c=1, n1_i7 盒，六臂全线性）。
   generic 型定义 + 桥 **[EST] 4 × 120–150 = 480–600 行**（dih 臂顺序/rfl+sym26 的套路已固定）。
4. **树的 Lean 发射器**（`ineqs0.txt` → op 列表 → §6.2 字面量）：recon 的 Python 解析器
   已 7,318/7,318 通过；还需一个「路径 → 叶盒 `QR` 字面量 + `node` 行」的 emitter
   **[EST] 100–200 行 Python**（不在 Lean 预算内）。
5. **`Split[...]`：UNRESOLVED**（不猜）。语义未知；但 Oxl 语料 **0 次**出现
   （`grep -c 'Split\[' reference/flyspeck/azure/results/ineqs/ineqs0.txt` = 0，2026-12-04），
   故 107 全量不需要它。接口上保留 `PrepOp.splitIdx` 标记 + `supported = false`，
   `coverB` 一律拒绝（负控 3 已验证）。
6. **深树**：单 debt 最多 158 个内部节点（recon `n_internal`）；`cover_point` 是结构递归，
   深度不是证明问题；`boxEqB` 每节点 12 个 `QR` 比较 ⇒ 159 叶树 ≈ 1.9k 次内核比较。
   **[EST] 单次内核归约，0 证明行**（本车道只测到深度 1，属未实测项）。

### §6.4 语料规模（引用 recon + 本次复核）

* 107 条债：prep 叶 **4,426**、内部节点 **4,319**、每 debt 1…159 叶；
  pass 叶 **995,048**（= `ox107.tsv` 求和，逐位相等）。
* 230 个 prep id：`ineqm` 语句 **7,318**（recon 全部解析成功）。
* op 直方图（全 `ineqs0.txt`）：`bisect_left 26,804 / bisect_right 9,528 /
  frac_left 10,781 / frac_right 5,108 / Split[ 0`。

## §7 复现

```
cd lean
bash /tmp/ox-prep-cover-pilot-w1/probe/rebuild.sh     # 岛重建 A→装池→B→清池；期望两行 rc=0
python3 -I /tmp/ox-prep-cover-pilot-w1/probe/prepnums.py   # 端点/切线/体积分数复核
git apply --check /tmp/ox-prep-cover-pilot-w1/patch.diff   # 期望 PASS
```

## §8 纪律核对

- 只在 `/tmp/ox-prep-cover-pilot-w1/` 写；主仓 tracked 零改动（`git status` = 3 个车道前
  ` M docs/...`，无新增 tracked/untracked）。
- 零新 `axiom`/`sorry`/`admit`/`native_decide`；陈述/定义零改动；未动 certtm/D 层/585 基座/
  已落库 checker。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；只用 `nice -n 19 lake env lean`（单文件岛，
  每次编译前查 `pgrep -x lean` ≤2 与 `pressure < 2`）。
- 临时装池仅 `OxPrepCover.olean`（供 B import，AGENTS §7.1-19 的解析规则），
  收线已 `rm`：`logs/discipline.log` + 复核 `POOL CLEAN`。
- 未设 agent 超时。
