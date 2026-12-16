# DELIVERY — `ztg-0000-compact-pilot-w1`

- 车道：`ztg-0000-compact-pilot-w1`（2026-12-01）。Lean 4.32.2；主仓 HEAD `ef18366b7`
  （开工时 `ff5de5459`，编排者在其后加了一笔 docs commit，`git diff ff5de5459..HEAD`
  = `docs/priority-queue.md` +5 行，源零变化）。主仓 tracked 零改动。
- 工作区 `/tmp/ztg-0000-compact-pilot-w1/`；快照 `~/c17_backup/lane_snapshots/ztg-0000-compact-pilot-w1/`。
- 无 `lake build`；无 `auto_gate.sh`；无地图仪器；无 `certtm`/`bb_arb`；未设任何超时/killer；
  编译全程 lane 内 ≤1 个 lean。
- 对象：`nliRestZTGIJCF4_0_0_0_0`，**slot 6**（`ztgDMainSecond_y6`），**y1-left 片**
  `{2hm ≤ y1 ≤ 2.52, 2 ≤ y2..y6 ≤ 2hm}`。

---

## 0. 判词（一句话）

**紧凑分子成立且已在 Lean 里逐槽证明**（6 个 `ztgDihY2_y*` 槽 + `g4dDDihY1`，14 条声明
全部 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`）；**但整张 f'' 的
HullTreeC 证书在本形状下不可行**：把 19 个 dih 项通分后多项式在 y 上的次数 ~30，
TM 需要**叶深 19–21**（实测，8 维盒）⇒ 叶数 ~2^19–2^21；**单叶实测 70.96 s / 10.13 GB**
（Lean 内核 `decide`，20,896 节点，2^-6 盒）⇒ 总 ~10^4 CPU·h。否决项是**叶数 × 单叶内存**
（10.13 GB/叶，3 并发护栏实际只能 2 叶/批），不是单叶时间（71 s < 100 s kill line）。
这是**工程/表示层否决**（当前多项式形状 + `checkPosTMHullC` + `TMParams.empty`），
不是数学否决（E7 校准还显示**形状杠杆很大**：同叶盒 in-tree 895 节点式过、本车道
1,698 节点重建式不过）。

**pilot 结论：`CONDITIONAL / OVER-BAND`。** 紧凑分子这一环（recon 的 (c)）已闭
（且已在 Lean 里标准三）；(a) 的数字证书这一环在当前形状下不可行（实测单叶 71 s / 10.1 GB、
叶深 19–21），展平形状虽然把体积片拉到 516 叶、但对 f'' 是 1.7 M 节点（尺寸不可行）。
体积片的**正面控制**（516 叶树 + 解析陈述）源已交、Python 侧 516/516 通过、闭包引理岛编通过，
整树 `coversB` 的 Lean 重放被机器 24 GB 护栏挡下（另有他车道在编），未进 patch。

---

## 1. 紧凑分子（可交付、已入 Lean）

### 1.1 归一形式

每个 `ztgDihY2_yk` 都是 `sqrt (deltaY)` 的奇次幂（w1 结构定理），乘 `sqrt Δ` 后无根式。
紧凑分子把它写成 **w1 legacy kit 的同一范式**（`ZTGJoint0000SignPilot:ztgSignN2`）：

```
ztgDihY2_yk a  =  2 a1 sqrt(Δ) · ztgCNk (a_i^2) / (Δ^2 · V^2)          (k = 1,2,3,5,6)
ztgDihY2_y4 a  =  2 a1 sqrt(Δ) · ztgCN4 (a_i^2) / Δ^2                  (k = 4, 无 ups)
```

`V` = 该槽的 `upsX` 因子（k=2,6：`upsX x1 x2 x6`；k=3,5：`upsX x1 x3 x5`；
k=1：`upsX x1 x2 x6 · upsX x1 x3 x5`），`ztgCNk` 是 `x_i = a_i^2` 的**多项式**
（无 `Real.sqrt`、无除法）：

| 槽 | `ztgCNk`（`D = deltaX`，`U = upsX` 如上，`S`/`T` 见下） |
|---|---|
| 2 | `U·(−D·dx3 − 2x2·D·S + x2·dx2·dx3) + 4x2·D·dx3·T`，`S = −x4+x5+x6`，`T = x1+x6−x2` |
| 3 | `U·(−D·dx2 − 2x3·D·S + x3·dx3·dx2) + 4x3·D·dx2·T`，`S = −x4+x5+x6`，`T = x1+x5−x3` |
| 5 | `U·(−D·dx6 − 2x5·D·S + x5·Δ5·dx6) + 4x5·D·dx6·T`，`S = x2+x3−x4`，`T = x1+x3−x5` |
| 6 | `U·(−D·Δ5 − 2x6·D·S + x6·dx6·Δ5) + 4x6·D·Δ5·T`，`S = x2+x3−x4`，`T = x1+x2−x6` |
| 4 | `D + x4·g4sP44` |
| 1 | legacy `ztgSignN1`（原样） |

（`dx_k = g4dDX_k`，`Δ5 = deltaX5`。槽 2/3/5/6 的通式是
`U·(−D·P − 2x_k·D·S + x_k·R·P) + 4x_k·D·P·T`，其中 `P = Q`，`R` 为该槽的第三原子。）

另有

```
g4dDDihY1 a  =  2 (Δ4·D + x1·Δ4·dx1 − 2x1·D·S) / (sqrt(Δ) · U126 · U135)
```

### 1.2 整张 f'' 的公分母与多项式（slot 6, L = −50/13）

```
G := Δ · y1^3 y2^3 y3^3 y4^3 y5^3 y6^3 · U126^2 · U145^2      # U126 = upsX(x1,x2,x6), U145 = upsX(x4,x5,x6)      (盒上 > 0)
f''(y) · sqrt(Δ) · G  =  F_V + cA · F_S + cB · F_T + cD · F_D
```

- `cA = 2mm1/π`、`cB = 8mm2/π`（超越；发射时作为**第 7/8 个自由度** `ca, cb` 进盒，
  区间取 `g4v_mm1_bounds`/`g4v_pi_bounds` 推出的有理外括，见 §4）；
  `cD = −bSpine5 = 445813/10^7`（**精确有理**）。
- `F_V` 体积 1 项、`F_S` = 4 个 `ztgDSolY2` 组共 12 项（符号 −1）、`F_T` = 6 个
  `lmfun·ztgDihY2` 项 + `L·g4dDDihY1`（符号 +1）、`F_D` = `ztgDihY2_y6`。
- `F` 全部系数为**整数**（全局乘子 `M = 624·10^7`，用于清掉 1/12、1/26、1/13、
  `bSpine5` 的非二进制分母），发射形式对 Δ 做 **Horner**（3 层），所以在 IExpr 里
  Δ 只出现 3 次。

### 1.3 验证（精确）

`gen/verify_all.py`（mpmath 60 dps，6 个点 × 4 组 = 24 个比值）：

```
max |ratio − expected| over 24 group evaluations: 1.94e-60
```

即 `F = M · f''·√Δ·G` 在 60 位有效数字上精确成立（比值恰为 `M` 或 `−M`）。
逐槽通式另在 `gen/cn_check.py` 对 3 个点与闭式比到 1e-15（槽 1/2/3/5/6）。

### 1.4 规模（本次实测，逐层）

| 形态 | IExpr 节点数 |
|---|---|
| recon 直接闭式树（含 sqrt/div 节点，不可发射） | 19,368 |
| treepoly 公分母分子（atom-kept） | 15,327 |
| 同上，atom 展开（y 空间） | 53,261 |
| **紧凑分子（atom-kept，Δ 分组）** | **5,110** |
| 紧凑分子 atom 展开（x 空间） | 13,188 |
| **紧凑分子 atom 展开（y 空间，8 变量 `y1..y6,ca,cb`）** | **20,896** |

**关键读法**：紧凑化把"可发射多项式"从 53,261 压到 20,896（2.5×），但**没能**压到
1e3 量级——因为 19 个 dih 项各自的分子在 y 空间本来就只有 ~100 节点，而**每个分子
乘以它自己的公分母补因子**（∏y³/U² 的一部分，~5-7 个原子 × ~100 节点）才是主项。
分母 y_a³ 是**边长的奇次幂**，在 x = y² 坐标里不是多项式，所以必须在 y 空间发射；
y 空间里 Δ 是 22 个 8 次单项式（571 节点），dx/Δ4/Δ5 各 ~99 节点。

---

## 2. 证书可行性（决定性实测，Python 位精确复刻）

`pipeline/interval/tmexact.py` 是 `checkPosTMHullC` 的**逐位复刻**（车道用
`gen/tm8.py` 把 8 变量多项式送进 `evalFill2D` + `loBound`）。

- 小盒探针：以 `(2.49,2.2,...,2.2)` 为中心、每维 2^-6 宽的盒 ⇒ `loBound > 0` **通过**
  （0.35 s）。⇒ 多项式在盒内**确实为正**、引擎可用（不是符号/建模错误）。
- 分裂次序对照：均衡序（`depth % 6`）叶深 **22–23**（更差）；贪心"宽度×量级"序叶深
  **19–21**（本车道采用）。体积片则相反（均衡序 516 叶 vs in-tree 序全 fail）——
  次序对叶数影响大，**每条新证书都要重试几次次序**。
- 自适应分裂（贪心：每步切"宽度×量级"最大的维；8 维盒；预算 120 次判定）：

```
leaf depth histogram: {19: 6, 20: 18, 21: 28}
budget exhausted: checks=120 leaves=52 fails=0 maxdepth=21  42.3s
```

**叶深 19–21**（52 个叶全部在 19 层以下没有通过）⇒ 叶数规模 ~2^19–2^21。
原因：通分后多项式在 y 上的**次数 ~30**（`∏y³·Δ·U²` ≈ y^18·y^8·y^4），一阶 TM 的
余项 ~ deg²·w²，需要 w ~ 2^-3.5/维。

**Lean 单叶实测（`src/Probe/LeafProbe8.lean`，已通过）**：20,896 节点多项式、2^-6 宽
小盒、`checkPosTMHullC … = true := by decide` ⇒ **RC=0，70.96 s wall / 68.52 s user /
10.13 GB peak RSS**。即 **单叶 71 s / 10.1 GB**（单叶时间仍在 100 s kill line 内，
但 10.1 GB/叶 让 3 并发护栏实际只能 2 叶/批）。

**因此**：
- 叶数 ~2^19–2^21（E2.2）⇒ 总内核成本 **~1·10^4 – 4·10^4 CPU·h**，相对 HOL 全债
  35.5 CPU·h = **~300–1100×**，墙钟年以上。
- 结论：当前形状下 **`coversB = true` 不可达**，pilot 按 kill line 停手
  （"2 天未得 coversB=true ⇒ 交精确缺口"）。**注意**：否决项是**叶数 × 单叶内存**，
  不是单叶时间（71 s < 100 s）——所以"kill line 单叶 >100 s"这一条本身没被触发，
  但成本外推已经远离任何可接受带。

**校准（已完成）**：in-tree `ZTGTrioSignsCert.volTree_6` 的 512 个叶盒抽 12 个，
本车道的复刻器 **12/12 = True**（与 in-tree `by decide` 一致）；in-tree 表达式在
in-tree 叶盒上两入口（`checkPosTMHullC` / `evalFill2D`）都判 True ⇒ 复刻器可信，
§2 的判定有效。

---

## 2bis. 单叶/规模实测汇总（一张表）

| 项 | 值 | 出处 |
|---|---|---|
| 紧凑分子 IExpr（8 变量，含 ca/cb） | 20,896 节点 / 源 **235,210 B**（LeInterval 探针 241,960 B） | `src/Probe/LeafProbe8.lean` |
| 单叶 kernel `checkPosTMHullC`（2^-6 宽 8 维盒） | **70.96 s wall / 68.52 s user / 10.13 GB RSS**，`RC=0` | `logs/leaf_probe8_timed.log` |
| 探针 olean | 1,197,536 B | `oleans/LeafProbe8.olean` |
| 相邻层多项式（atom-kept） | 5,110 节点 | `gen/build_poly.py` |
| 逐槽恒等式模块 | 23,728 B 源 / olean **2,739,200 B** / 编译 **9.95 s / 5.87 GB** | `oleans/ZTGJoint0000CompactPilot.olean` |
| 自适应规划（8 维盒，预算 120 判定） | 52 叶全在深度 19–21；0 fail；42.3 s（Python 复刻） | `logs/plan8b.log` |

## 2ter. 形状杠杆（本车道新增的决定性实测）

同一体积多项式 `-(24Δ + 5Num_6)`，两种发射形状，**同一个** `0_0_0_0` y1-left 盒、
同一个内核复刻器（`tmexact.checkPosTMHullC`，`TMParams.empty`）：

| 形状 | 节点数 | 结果 |
|---|---|---|
| **展平单项式**（in-tree `ZTGTrioSignsCert.volScaledExpr_6`，46 单项式） | 895 | **516 叶 / 0 fail**（平衡 12 层次序 `0,1,2,3,4,5 ×2`；Python 1,031 次判定 12 s） |
| 本车道重建（原子保留、嵌套乘积，1,698 节点） | 1,698 | **≥4,096 叶仍全 fail**（同一次序） |

⇒ **发射形状对叶数是 ≥8× 的杠杆**（与 FHB Gate-B 的 125× 同向）。校准：in-tree 证书的
12 个叶盒在本复刻器里 12/12 判 True ✓（复刻器可信）。

**但把这条杠杆用到整张 f'' 上不可行**：把 `F` 展平成单项式是
**17,119 个单项式、y-次数最高 44**（`gen` 里 sympy 展开实测）⇒ ~1.7M 节点
（≈ 20,896 的 80 倍）⇒ 单叶 ~1.6 h、峰值 RSS 超百 GB。**两种形状都不可行**：

| 形状 | 规模 | 叶数 | 估算总成本 |
|---|---|---|---|
| 嵌套（本车道发射） | 20,896 节点 | ~2^19–2^21 | ~1·10^4–4·10^4 CPU·h |
| 展平 | ~1.7M 节点 | ~500（按体积片外推） | ~1·10^3 CPU·h（但单叶 ~1.6 h / >100 GB → 机器不可行） |

## 2quater. 正面控制：体积片在 `0_0_0_0` 片上的证书（源已交，Lean 重放被机器内存挡下）

`src/Probe/VolCert0000.lean`（990,817 B）：in-tree 载体 + 本盒重规划的 **516 叶树** +
`coversB` + 解析陈述 `(ztgVolY2_y6/2)·√Δ ≤ −1/5`（`ztgBox 0 0 0 0` + `y1 ≤ 2.52`，
盒上界已按 `2·hminus = 2.463508844` 改成 **2.46352**）。

- **Python 复刻器：516/516 叶通过**（0 fail；内核复刻器 `checkPosTMHullC`，与 Lean 逐位一致，
  已用 in-tree 12/12 叶盒校准）。
- 闭包引理（`volFn0000_eq` / `volRoot0000_mem` / `ztg0000_left_rat_bounds`）**已单独岛编通过**
  （`logs/volclosure.log`，RC=0/0 error）。
- **整树 `coversB` 的 Lean 重放未完成**：单进程峰值到 **13.5 GB**（6 min 时），此时机器
  lean 总量 24.6 GB（另有两条他车道在编）越过 §4 护栏（≤24 GB），按纪律**手动终止**。
  ⇒ 该模块**未进 patch**（未过 Lean 闸，不应落库），只作快照资产；后续车道在机器空闲时
  直接编 `src/Probe/VolCert0000.lean` 即可（预计 8–14 GB / ~50 min）。
- 这也给出一个有用数：**516 叶 / 895 节点载体的整树内核重放峰值 ≥13.5 GB**（in-tree 先例
  记 8.34 GB；本车道的树更深一层）。

## 3. Lean 交付（本车道新模块）

`lean/Kepler/Text/ZTGJoint0000CompactPilot.lean`（**纯新增**，23,728 B）：

| 声明 | 内容 | axioms |
|---|---|---|
| `ztgCN2/3/4/5/6` | 五个紧凑分子（多项式） | 标准三 |
| `ztgDihY2_y2/y3/y4/y5/y6_compact` | 五个槽的逐点等式（§1.1） | 标准三 |
| `ztgSignN1` / `ztgDihY2_y1_compact` / `ztgDihY2_y1_nonpos_of_signN1` | w1 legacy 槽 1 kit 原样拷入 | 标准三 |
| `g4dDDihY1_compact` | dih 一阶导因子的去根式形式 | 标准三 |

- 岛编：`RC=0`、**0 error**、`#print axioms` 14/14 =
  `[propext, Classical.choice, Quot.sound]`、**零 `sorryAx`**。
- 编译：**9.95 s wall / 5.87 GB peak RSS**；olean **2,739,200 B**。
- 未改任何既有陈述/定义；`ztgSignN1` 段是 legacy 文件的原样拷贝（legacy 不在编译锥内）。

---

## 4. 系数外括（为未来证书准备的数字，未在 Lean 里消费）

`cA = 2mm1/π ∈ [0.64424, 0.64429]`、`cB = 8mm2/π ∈ [0.064714, 0.064716]`
（由 in-tree `g4v_mm1_bounds` `[1.0120808,1.0120809]`、`g4v_mm2_bounds`
`[0.02541450,0.02541451]`、`g4v_pi_bounds` `(3.141592,3.1416)` 推出；跨度 4e-5 / 1.4e-6）。
把 `ca, cb` 作为**自由变量进盒**（区间即上述外括）即可**无需** S/T 符号案分裂——
`F` 对 `ca, cb` 仿射，TM 在 1e-5 宽的两维上没有损失。这是本车道对 recon §3(a)"系数如何进证书"
的回答（原 recon 未覆盖这一点：`ztgDMainSecond_y6` 的 `2mm1/π`、`8mm2/π` 不是有理数，
纯多项式证书必须先解决它）。

---

## 5. 与 HOL 35.5 CPU·h 的对比

- HOL（`0_0_0_0` 全债，139 case）：**40,959 pass + 40,820 glue = 81,779 节点，127,854 s = 35.5 CPU·h**
  （in-repo 逐 case 加总，见 recon §5.1 的 ERRATA 口径）。
- 本次 pilot：**未产出证书**（§2），因此**没有可比的 D5 数字**。按实测单叶 70.96 s /
  10.13 GB 与叶数 ~2^19–2^21 外推，**单张** slot-6 y1-left 证书 ≈ **1·10^4–4·10^4 CPU·h**，
  即 **~300–1100× HOL 全债（35.5 h）** ⇒ **OVER-BAND（>3×）**，且超 100× 以上。
- 备注：OLEAN/信任类别维度不受影响（证书若产出仍是每叶 kernel `decide`）；超带宽完全来自 D5。
- 拓扑上仍有希望的方向见 §6。

---

## 5bis. 7–12 张外推计划（本车道实测的定价）

义务结构（`ZTGJoint0000Concave.lean` 的 7 条 `of_nonpos`）：y1-left / y1-right / y2 / y3 / y4 /
y5 / y6 = **7 张**（y1 两片，其余各一片，盒为 `Ioo 2 2hm` 或 `Ioo 2hm 2.52`——
比本车道的 y1-left 片更小）。用本车道实测的单叶/节点率定价：

| 形状 | 单叶 | 叶数/张 | 单张 | 7 张 | vs HOL 35.5 h |
|---|---|---|---|---|---|
| 嵌套（本车道发射，20,896 节点） | 71 s / 10.1 GB | ~2^19–2^21 | 1–4·10^4 CPU·h | 7–28·10^4 | 200–800× ⇒ **OVER-BAND** |
| 展平（若可行，~1.7M 节点） | ~1.6 h / >100 GB | ~500 | ~10^3 CPU·h | ~7·10^3 | ~200× 且**机器不可行** |

3× 带宽（106.5 CPU·h）给出的每张预算 ≈ **15 CPU·h**；当前两种形状都差 2–3 个数量级。
**结论**：要让 7 张进带内，必须换引擎而不是换形状：
(a) `TMParams` 的 `sqrtCerts`/`invCerts`（让 div/sqrt 的子表达式保持 TM，而不是退化成区间）；
(b) 一阶单调（`ztgDMainFirst`）替代二阶符号（多项式次数减半）；
(c) 二阶/affine TM（新 checker + 新章程，需用户批）。

## 6. 残件 / 建议（给编排者）

**UNRESOLVED（精确缺口）**

1. **校准已完成**：in-tree `volTree_6` 的 12 个叶盒 12/12 通过（E7）；in-tree 895 节点
   展平式在本盒 **516 叶全过**（E10.1）——复刻器与盒/参数约定全部对齐 Lean 内核实测。
2. **整张 f'' 的证书**：`coversB = true` 未得；缺口 = **叶深 19–21**（8 维盒）/ 多项式
   20,896 节点 / **单叶实测 70.96 s / 10.13 GB**。不是符号错误（小盒探针 Lean 通过），
   是**次数-条件数**问题（y-次数 ~30）。
3. **形状探索未做**（时间用尽；都是"当前形状不可行"之后的备选）：
   (a) 把 19 项按"y-a³ 分母"分组，每组上一个**各自的**证书 + 用已证的 S/T 界做线性组合
   ——需要 S、T 的符号界证书（本车道未做：S√Δ 在角点 **+0.296 > 0**，T√Δ ≤ 0 但在
   −2.1…−36 之间，用常数界损失太大）；
   (b) 用 `TMParams` 的 `sqrtCerts`/`invCerts` 把**有理形式**（带 div/sqrt 节点）直接
   送进 `checkPosTMHullC`，让 TM 在低次数子表达式上工作（本车道只测了 `TMParams.empty`）；
   (c) 换凹性 glue 的形状：用**一阶单调**义务（`0 ≤ ztgDMainFirst`）替代二阶符号，多项式
   次数减半（本车道未测，属新车道）。
4. **整张 f'' 的组装等式**（`f''·√Δ·G·M = ztgFFn`）：**未闭**。两条路线都试过：
   (a) 一次 `simp only [...]; field_simp; ring`（19 项一次清）→ `field_simp` 阶段
   RSS 涨到 ~14 GB、>5 min 不收敛，按止损手工终止；
   (b) 逐项 cleared facts + `linear_combination`（生成物 `src/Probe/Assembly2.lean`，
   89,479 B，21 条 term facts）——同批 >10 min 不返回，按止损终止（日志 `logs/assembly2.log`）。
   **精确缺口**：不是数学（Python 侧 1.9e-60 已闭），是 Lean 侧的 `field_simp`/`ring`
   在 ~15–50k 节点上的成本；下一步应先做**分组的 cleared 引理**（每 S/T/V 组一条），
   把单次 `field_simp` 的目标控制在 ~3 terms。
5. **其它 6 条义务**（slot 1–5 + y1-right 片）：本车道只做 slot 6；槽 1–5 的紧凑分子公式
   **Python 侧全部完成并验证**，Lean 侧已入 5 个槽 + legacy 槽 1 + dih1 因子。

- **`2·hminus = 2.463508844… > 2.4635`**：任何把 `2.4635` 当作 y2..y6 上界的盒
  **不覆盖** y1-left 片（差 8.4e-6）。正确上界是 `2.46352`（in-tree 惯例）。
  本车道早段的 f'' 规模测量用的是 `[2, 2.4635]`（略小 8.4e-6，对叶深/节点数无实质影响），
  但**任何证书的盒必须用 2.46352**；体积片证书已按 2.46352 重规划（516 叶不变）。

**雷区/勘误（PR-candidate，给后续车道）**

- `hulltree.check`（`evalFill2D`+`loBound`）与 `tmexact.checkPosTMHullC`
  （`params={"sqrt":[],"inv":0,"trans":0}`）**不是同一个入口**：粗盒（root 级）时
  `hulltree.check` 会给出退化的 TM 模型（value ~0、loBound ~-1e-12），必须用
  `checkPosTMHullC` 复核；两种入口在 in-tree 叶盒上都判 True ✓。
- `recon/node_probe.py`（z t g recon 快照）的 `dihY2(1, …)` 返回的是**legacy 紧凑式**
  （`√Δ·N1/(2a1Δ²U²V²)`），不是 `ztgDihY2_y1` 的闭式（`2g4dDihX1 + 4x1·ztgDihX2_x1`）；
  比对 slot 1 时必须自己补 `2g + 4x1·D2`，否则会得到 ~0.22 的假比值。
- in-tree `volScaledExpr_6` 的载体是 `5·(24v0Δ − Num)`（v0 = −1/5）；本车道把同样的
  多项式写成 `24·1·Δ + Num`（v0 = −1）时**符号必须整体取反**——第一版写反了，
  规划器"全 fail"，浪费了 ~30 min。
- 本次 pilot 的 516 叶体积证书与 in-tree 512 叶证书**载体相同、盒不同**：换盒必须重规划树
  （顺序也要重试：均衡序对体积片最好，贪心宽度序对 f'' 最好）。

**建议**

- **第一优先：发射形状优化（本车道新增证据）。** E7 的校准表明：同一叶盒，in-tree
  895 节点的 `volScaledExpr_6` 通过，而本车道重建的 1,698 节点同义式**不通过**——
  即**叶通过性对表达式的因式化形状极度敏感**（与 FHB Gate-B 的 125× 形态杠杆同向）。
  因此在判"ZTG 证书不可行"之前，必须先用**更紧凑的发射形状**重测 f''；
  本车道的 20,896 节点/叶深 19–21 是**该形状下**的数，不是"f'' 证书"的下界。
- 若继续 ZTG 二阶符号路线：**先做 §6.3(b)（带 TMParams 的有理形式）**，它是唯一不改
  数学形状就能把次数从 ~30 降到 ~8 的路子；其次做 §6.3(c)（一阶单调）。
- **不要把本车道当成"ZTG 数学 NO-GO"**：紧凑分子这一环是**净收益**（5,110 vs 15,327
  的 atom-kept 规模、且在 Lean 里标准三），任何未来的 ZTG 证书都会复用它。
- Parity 卡（recon `PARITY_CARD.md` Card A）的 D5 行应改为：**当前形状 OVER-BAND**，
  待 §6.3 的形状实验重估。

---

## 7. 复现

```bash
cd /tmp/ztg-0000-compact-pilot-w1
python3 gen/cn_check.py          # 逐槽通式 vs 闭式（mpmath）
python3 gen/verify_all.py        # 4 组 × 6 点，比值 1.0（1.9e-60）
python3 gen/tm8.py               # 8 变量 TM：小盒通过 / 根盒不过
python3 gen/plan8b.py            # 自适应分裂（预算 120 判定）→ 叶深 19–21
LEAN432=~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean
LEAN_PATH=/tmp/ztg-0000-compact-pilot-w1/pool:$(find \
  ~/repos/kepler-conjecture-lean4/lean/.lake-432/packages \
  -type d -path '*/.lake/build/lib/lean' | tr '\n' ':')$HOME/.elan/toolchains/leanprover--lean4---v4.32.2/lib/lean \
  nice -n 19 $LEAN432 -j 1 --threads=1 -R src -o /tmp/x.olean \
  src/Kepler/Text/ZTGJoint0000CompactPilot.lean      # 9.95 s / 5.87 GB
```

## 8. 纪律自检

- 主仓 `git status --porcelain` = 0 行（收线时复核）；patch 纯新增、双侧 `a/lean/... b/lean/...`。
- 快照 `find -type l` = 0；`SHA256SUMS` 全 OK。
- 生成源禁词（`sorry|admit|native_decide|^axiom`）= 0（新模块逐行核查）。
- 池：复制式（rsync -a）、**0 symlink**（删掉主池既有 4 条 `shadow/` 前即 0）、13,720 olean。
