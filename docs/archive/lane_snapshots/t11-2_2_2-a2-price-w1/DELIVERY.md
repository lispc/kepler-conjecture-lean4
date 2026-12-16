# DELIVERY — `t11-2_2_2-a2-price-w1`

**判词：`T11-222-PRICE-CONDITIONAL`（钉对象：`nliT11_7550003505_2_2_2` 的 755 DAG
在 `main` 分支叶上、当前 fleet 发射器 DAG、A2 一阶折叠路径的内核价）。**
每叶 = **2.87 s**（实测，407 节点）= **1.90×** 149 节点锚（同一 A2 replica 实测 1.51 s）；
按 2.31 s/叶协议锚折算 **4.39 s/叶 ≤ 5.775 s（2.5×）⇒ 叶级达标**。
3,580 叶合计 **2.786 h = 1.41× HOL 1.976 h**，比 `≤1.35×` 的 OK 线高 **4.4%**；
按纯折叠口径则 **1.821 h = 0.92×**。任何口径都远离 `≥3×` 的 NO-GO 线。
**判词的前提（必须一起读）**：这个价**只在 A2 通道落库后才成立**；若只用**当前已落库**的
精确全通道 checker（`checkNLI6`），同两叶实测 **24.1 s/叶 = 10.4× 锚**，那按同一判据就是
NO-GO。A2 通道（`IaKit/IaOp/IaOp2/IaStep/IaStep2`，~700 行，已在 `t11-deriv-cert-channel-w1`
快照里带 soundness 落过）当前**不在主仓**，见 §4-1/§4-2。
不是数学 NO-GO、不外推其它 755 条目（§7.2 适用范围：当前表示 / 当前 checker / 本机）。

- 车道：`t11-2_2_2-a2-price-w1`（2026-12-05，Lean 4.32.2，**单 lean 串行**，未设超时）。
- 工作目录 `/tmp/t11-2_2_2-a2-price-w1/`；快照
  `~/c17_backup/lane_snapshots/t11-2_2_2-a2-price-w1/`（**0 symlink**）。
- 主仓 tracked **零改动**（`git status --porcelain` 空；HEAD `9a41e36ce`）。
- 零 `sorry` / `axiom` / `admit` / `native_decide`；零 `lake build` / `auto_gate.sh` /
  地图仪器 / fleet / 发射器量产；`Nli.lean` 未动；陈述与定义未改。
- 池：`.lake/build/lib/lean` 的 **APFS 克隆**（`cp -Rc` → `/tmp/.../pool`，3 s，
  4 条 pre-existing symlink 原样带入，未新增）。

---

## §0 一句话

HOL 的 0.7423 s/叶 是 **9,583 叶**的价；我方 3,580 叶要按**分支混价**算，不是按一个
2.31 s 常数算：61% 的叶是 `main`（755 全 DAG，**2.87 s** A2 折叠 / 4.39 s 协议价），
27% 是 c 槽（55 节点，**0.27 s**），12% 是 s 槽（7 节点，**<0.1 s**）。
这一混价把基线 D5 的 1.162× 抬到 **1.41×**（协议口径）或压到 **0.92×**（折叠口径）。

---

## §1 两个真实叶（3,580 叶树里的原叶，未改盒）

数据源：`~/c17_backup/lane_snapshots/t11-2_2_2-hol-baseline-w1/out/a2_leaves_*.jsonl`
（基线车道逐叶记录）；A2 引擎 `repro/a2_cell.py`；盒为 x 空间（`x = y²`）。

| 叶 | cell | A2 深度 | 分支 | 盒 `lo` | 盒 `hi` | A2 `upper` |
|---|---|---|---|---|---|---|
| **L1** | 0 | 13 | `main` | `4, 14407/2500, 14407/2500, 975493/80000, 3651287/320000, 3651287/320000` | `11469/2500, 3969/625, 3969/625, 4152657/320000, 975493/80000, 975493/80000` | −1.1245 |
| **L2** | 3 | 6 | `c135.lt100` | `4, 6469/1250, 6469/1250, 90601/10000, 141690603/10000000, 975493/80000` | `6469/1250, 3969/625, 3969/625, 1700301/160000, 613089/40000, 2201671/160000` | −59.6225 |

DAG（由**已落库 fleet 发射器** `fleet6.build_dag` 生成，sqrt/inv/atan 括号都是发射器自己算的）：

| cert | 目标（与冻结陈述对齐） | 节点 | tag 直方图 `{op: n}` | 超越节点 |
|---|---|---|---|---|
| `certMain`（L1） | `-(0.712 − (taum + d234 + d126 + d135))` = `r755Body_t11 2 2 2` 主析取展平 | **407** | `{0:42, 1:27, 2:131, 3:77, 4:103, 5:6, 6:15, 7:3, 10:3}` | **24**（6 inv / 15 sqrt / 3 atan） |
| `certMainCse`（L1） | 同一函数，AST 结构 hash-cons | 273 | `{0:12, 1:6, 2:121, 3:46, 4:69, 5:4, 6:9, 7:3, 10:3}` | 16（4/9/3） |
| `certTaum`（L1 box） | `taum` 子 DAG（锚形状） | 188 | `{0:14, 1:12, 2:59, 3:34, 4:52, 5:6, 6:6, 7:2, 10:3}` | 15（6/6/3） |
| `certC135`（L2） | `delta135(4,4,4) − 100` = `r755C135_t11 2` | **55** | `{0:5, 1:3, 2:21, 3:12, 4:14}` | **0** |
| `certS45`（另一 s45 叶，cell 0 d=4） | `sqrt x6 − sqrt x4`（`y6 < y4`） | 7 | `{0:1, 1:2, 3:2, 6:2}` | 2 |

**tag 面结论**：`mud126/135` 与 atan/sqrt/inv **全部落在已落库词表内**（`MU_Y` + `SQRT_X` +
`DELTA_AT`，tag ≤ 6；atan 全为 tag 10 窄域）。**不需要 tag 11（wide-atan），也不需要
`mud126/135` 的 Lean AST 扩展**——`t11-755-decomp-audit-w1` 说的“需 mud126/135 AST 扩展”
指的是 Python 搜索引擎，不是 Lean DAG。（三个 mud 的 `mu`/`delta` 形状见
`LocalAuto1.lean:1159-1200` 与 `fleet6.py:MU_Y/MUD126/MUD135`，用 float 对表 0 差验证。）

---

## §2 实测（同机同轮，1 lean 串行，2026-12-05，kernel pressure=1）

### 2.1 已落库精确 checker `checkNLI6 T11Pilot.preC`（value+6∇+21 Hessian 全通道 + m_taylor 终端）

| 模块 | 对象 | 节点 | kernel type checking | wall | RSS |
|---|---|---:|---:|---:|---:|
| `Price222Anchor` | `T11Pilot.Leaf0.cert`（**落地 149 节点锚**） | 149 | **13.7 s** | 18.09 s | 7.52 GB |
| `Price222CheckMain` | `certMain`（755 main 分支） | 407 | **24.1 s** | 28.35 s | 8.90 GB |
| `Price222CheckC135` | `certC135` | 55 | **1.92 s** | 6.19 s | 6.19 GB |
| `Price222FoldMain` | `certMain`，仅 `Fold.isSome`（懒） | 407 | 13.4 s | 17.79 s | 7.92 GB |
| `Price222FoldMainCse` | `certMainCse`，仅 `Fold.isSome` | 273 | 13.6 s | 17.99 s | 7.93 GB |
| `Price222FoldTaum` | `certTaum`，仅 `Fold.isSome` | 188 | 8.28 s | 12.66 s | 7.03 GB |
| `Price222FoldC135` | `certC135`，仅 `Fold.isSome` | 55 | <0.1 s | 4.27 s | 5.72 GB |

⇒ 同机同 checker 的 **DAG 增长比 = 24.1 / 13.7 = 1.759×**。
（`Fold.isSome` 只抵到 Option 构造子，元素是 thunk 未强制 ⇒ 13.4 s 是**偏小**的，
不可当叶价；`checkNLI6` 的 `dSlackOk` 强制 root 的 28 通道从而整树求值。）

### 2.2 A2 一阶折叠（**未落库**通道的算术 replica，`iaForce`，见 §4 缺口）

| 模块 | 对象 | 节点 | kernel type checking |
|---|---|---:|---:|
| `A2ForceLeaf0` | `T11Pilot.Leaf0.cert`（149） | 149 | **1.51 s** |
| `A2ForceTaum` | `certTaum`（同 L1 盒） | 188 | 1.66 s |
| `A2ForceMain` | `certMain`（755 main） | 407 | **2.87 s** |
| `A2ForceMainCse` | `certMainCse`（CSE 后） | 273 | 2.90 s |
| `A2ForceC135` | `certC135` | 55 | **0.270 s** |
| `A2ForceS45` | `certS45` | 7 | <0.1 s（profile 阈值下） |

**标定**：`t11-deriv-cert-channel-w1` 实测 Leaf0 的 A2 **数据 fold = 1.5 s**
（`iaCountB_eq`，149/149）；本 replica 在同机给 **1.51 s** ⇒ 误差 1%，可作价格代理。

**结构发现**：CSE 把 main DAG 从 407 压到 273 节点（超越节点 24→16），
A2 折叠价**不变**（2.87 → 2.90 s）。⇒ A2 价不是节点数驱动的（407/149 = 2.73× 高估），
是**超越节点数 + `meanV`/`dRad` 每节点固定开销**驱动（24/15 = 1.60× 低估）。

---

## §3 投影与判词

**锚**：2.31 s/叶（工单钉死，`t11-hybrid-cert-w1` 的 `Leaf0A2v2` 全文件 type checking；
= A2 数据 fold 1.5 s + soundness 实例化 ~0.8 s）。

| 量 | 值 |
|---|---|
| 叶级比（A2 折叠，同 replica） | 2.87 / 1.51 = **1.901×** |
| main 叶协议价 | 2.31 × 1.901 = **4.39 s/叶** |
| c 槽叶（55 节点）协议价 | 2.31 × 0.270/1.51 = **0.41 s/叶** |
| s 槽叶（7 节点）协议价 | ≈ **0.05 s/叶** |
| 交叉校验 | 已落库 `checkNLI6` 比值 24.1/13.7 = **1.759×**（与 1.901 差 8%） |

分支混价（3,580 叶 = `main` 2,189 / c 槽 970 / s 槽 421）：

| 口径 | 合计 | 对 HOL 1.976 h | 每叶均值 |
|---|---:|---:|---:|
| **协议价**（折叠 × 1.53 的 soundness 分摊） | 10,031 s = **2.786 h** | **1.410×** | 2.80 s |
| **纯折叠价**（只算 A2 数据折叠） | 6,557 s = **1.821 h** | **0.922×** | 1.83 s |
| 基线原投影（一律 2.31 s） | 8,270 s = 2.297 h | 1.162× | 2.31 s |

**判词 `T11-222-PRICE-CONDITIONAL`**

- 叶级：`main` = **1.90× 锚**（4.39 s ≤ 5.775 s）**达标**；即使改用纯折叠价 1.24× 也达标。
  锚的 1.5×/2×/3× 三档假设（工单 §背景）实测落在 **1.5× 档与 2× 档之间**。
- 树级：**1.41× > 1.35×**（超 4.4%）⇒ OK 的第二个条件未过；距 `≥3×` 的 NO-GO 线很远。
- **钉对象**：只覆盖 `nliT11_7550003505_2_2_2` 的 755 DAG + 当前 fleet 发射器 DAG 形状 +
  当前 A2 表示（一阶、无 Hessian）。不外推其它 34 条 755 条目、不判数学真值。
- **两种 checker 口径（不可混用）**：
  | 口径 | main 叶 | 对 2.31 锚 | 3,580 叶合计 | 对 HOL | 判词 |
  |---|---:|---:|---:|---:|---|
  | A2 一阶（**需先落库**） | 2.87 s（协议价 4.39） | **1.90×** | 2.786 h | **1.41×** | `CONDITIONAL` |
  | 已落库 `checkNLI6` 全通道 | **24.1 s** | **10.43×** | 24.1×2,189 + 1.92×970 + ~0.1×421 = 54,659 s = 15.18 h | **7.68×** | `NO-GO`（价格侧） |
  即：**"A2 便宜"这件事本身就是这轮要确认的对象**，而它需要一次 A2 通道落库 + 一次
  A2 感知发射器（§4-2）才能真正兑现；这两件都不在已落库信任面内。
- **拉回 OK 的最小动作**（不是 NO-GO，只是成本）：
  ① 把 `main` 占比降下来（A2 搜索的 `s`/`c` 优先顺序已经这么做：2,189/3,580 是 main 的
  真实结果，不能再降）；② 让 soundness 实例化不按 DAG 长（1.53× 是比例分摊的上界，
  若实例化是常数 1.3 s，则 main = 4.17 s ⇒ 1.35×，正好压线）。这一条需要一次
  `t11-deriv-cert-channel-w1` 式的 407 节点 `iaCheck_sound` 实例化实测才能定死。

---

## §4 缺口（不阻塞判词，但必须记账）

1. **A2 通道未落库**：`iaStep` / `iaCheck` / `meanValueN_upper` 只在快照
   `t11-deriv-cert-channel-w1`（`IaKit/IaOp/IaOp2/IaStep/IaStep2`，~700 行），主仓无
   `T11DerivCert`。本车道的 `A2.lean` 只复制**数据半边**（156 行，无 soundness 声明）。
2. **括号不对口**：fleet 发射器的 `sqrt`/`inv` 括号按**全 jet**膨胀 `dVB = Σw|g| + err/2`
   生成，因此在 A2 语义下**过不了** `dSqrtOK A.cv V1` / `dInvOK A.V` 守卫：
   probe 实测第一处失败点 = `Leaf0` 节点 **72**、`certTaum` 节点 **83**、`certMain` 节点 **84**。
   ⇒ 价格用**守卫放宽**的 `iaStepRaw`（算术体完全一致，只去掉两个 Bool 守卫，每个 sqrt
   节点 4 个 QR 乘积 / 每节点 ~30 ops，合计 <3% 低估）。要落地 A2 必须配一个**A2 感知的
   发射器**（按 `meanV` 出 `p2/p3`），这是缺失件，不是数学问题。
3. **tag 11 落库路径**：`NliKit.nliRuleWith` / `S1Trace.s1TagOK` / `Packed.pCheckX` 都**不收**
   tag 11；只有 `T11Pilot.preC` + `checkNLI6` 经 `evalStep` 收。本对象没用 tag 11，
   但别处若 wide-atan 触发，只能走 `checkNLI6`。
4. **`certTaum` 的 `checkNLI6` 不可用**：`taum` 自身约 0.72，`dSlackOk`（`v − Σw|g| − err/2`）
   对 `-taum` 必然失败 ⇒ 锚 DAG 的精确价只能用 `foldMain`/`iaForce` 类无终端探针测。

---

## §5 交付物

| 文件 | 内容 |
|---|---|
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | file:line / 命令 / `#print axioms` 原文 / 逐模块日志索引 |
| `patch.diff` | **4 个新文件**，1,146 行，`git apply --check` PASS（对 `9a41e36ce`）：`Price222Data.lean`、`Price222CheckMain.lean`、`Price222CheckC135.lean`、`Price222Neg.lean`。**A2 replica 不在 patch 内**（无 soundness、守卫放宽，只作快照仪器） |
| `src/` | 全部 18 个模块源（1,721 行）（含 A2 replica 与 force 探针，快照存档，不入库） |
| `out/` | `daginfo.json`、`leafpick.json`、`main_cands.json`、`s45info.json`、`patch.diff` |
| `logs/` | 每个 lean 的 `--profile` 与 `/usr/bin/time -l` 原始输出 |
| `emit/` | 发射器副本（`fleet6.py` 改 REPO_EMIT 指向本地、`t755.py` 的 755 AST、`emit_all.py`、`scan*.py`、`pick*.py`、`parity.py`） |
| `SHA256SUMS` | 全部文件 |

**本轮已经在内核里闭过**（不只是价格探针）：
`mainCheck : checkNLI6 preC certMain = true`（407 节点，kernel 24.1 s，`[propext]`）与
`c135Check : checkNLI6 preC certC135 = true`（55 节点，1.92 s，`[propext]`）——
落库补丁即把这两条 755 叶的内核闭合与三条负控一起入库（叶级陈述桥
`T11Branch755.r755Body*` 已在主仓）。三条负控（根常数 0.712→2、sqrt 括号 p0→1、sol0 字面量→pi）均
`= false`、`[propext]`。
