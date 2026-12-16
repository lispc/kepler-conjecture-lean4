# DELIVERY — `t11-hybrid-cert-w1`（混合一阶/精确 Hessian 证书 · T11 `Leaf0` pilot）

> 车道：`t11-hybrid-cert-w1`（2026-12-02；Lean 4.32.2，单 lean，异步长任务）。
> 对象：`Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0`（7881254908，149 节点）。
> 工作目录 `/tmp/t11-hybrid-cert-w1/`；快照 `~/c17_backup/lane_snapshots/t11-hybrid-cert-w1/`。
> 主仓 tracked 零改动；零 `lake build`；零新增 `axiom/sorry/admit/native_decide`；
> 不改陈述/定义/FQN；池 = A2 车道 APFS 克隆（`cp -Rc`，0 symlink，锚 `AlignP.olean`
> sha256 `1809ece8e235440c…` 与主池一致）。

---

## §0 判词

**紧度/闭合侧：混合 checker 的数据级检查通过。** 按结构 E-cone 选出的
**97 个 H 节点 + 52 个仿射 F 节点**（一阶均值步）生成证书，checker 的全部
逐节点检查（Hessian 通道、V/P 盒、终端 `V.lo > 0`）返回 `true`
（root 值盒 `V.lo = +0.0389247321`；all-F = −0.3463954770，all-H = +0.0389247321）。

**成本侧：未达标（kernel ≤ 8 s 的目标未实现）。** 同轮交错实测（修正检查器后）：

- A2 一阶：kernel **2.31 s**，但 `iaCheck = false`（root `V.lo = −0.3464`）；
- landed 精确 Hessian：kernel **24.5 s**（本机本时段；A2 车道 2026-12-02 早先测 17.3 s）；
- 混合证书全检查：kernel **44.9 s**（对同轮 landed 0.55×，**更慢**）。

> 勘误：初版原型的 F/const/coord/lit 分支漏了 V/P 检查（只有 H 分支有），
> 读数 38.6 s；补齐所有分支后的 sound 版本为 **44.9 s**（负控也据此重跑）。
> 16.4 s 的 e-only 读数只覆盖 H 分支，是 e 校验成本的下界，不是 sound checker。

**根因（可复算）**：成本不在 box 重算，而在**Hessian 通道本身的求值/验证**。
把 V/P 盒变成证书字面量后，96/97 个 H 节点、每节点 21 个下三角 Hessian 通道的
“公式 vs 字面量”校验单独就要 **16.4 s**（packed e 字面量）/**17.9 s**（源级 e
字面量，O(1) 访问）——已与 landed 全 checker 同量级，且这还没有 V/P 检查
（V/P 检查再加 ~20 s）。该结果与 `proof-share-irreducible-pilot-w1` 的解剖
（99.5% kernel 在 42 个导数通道）一致：**一阶/二阶的切换不改变 Hessian DAG 的
求值成本**，证书字面量化只省掉了 box 的重复求值，而 box 重复求值并非本叶的
主墙。

> 按 AGENTS §7.2：这是「**当前证书语言 / 当前 checker 表示 / 本叶**」的边界，
> 不是数学 NO-GO，不判 T11 分量表、不判叶的数学真值（该叶已有 landed 真证）。

### §0.1 关键数字（同机同轮交错，`--profile` + `/usr/bin/time -l`）

| 指标 | A2 一阶（`Leaf0A2v2`） | landed 精确 Hessian | 混合（97 H / 52 F） |
|---|---:|---:|---:|
| kernel（type checking） | **2.31 s** | **24.5 s** | **44.9 s** |
| wall | 10.65 s | 31.17 s | 52.37 s |
| RSS | 6.11 GB | 7.64 GB | 7.98 GB |
| olean（叶） | 623,056 B | 545,592 B | 779,968 B（+43% vs landed） |
| 终端 | `iaCheck=false`（`V.lo=−0.3464`） | `leafCheck=true`（slash 0.0389） | checker=`true`（`V.lo=+0.0389247`） |
| 公理面 | `[propext]` | `[propext]` / 标准三 | `[propext]` |

混合证书数据（`HyData.lean`）：packed DAG 1.2 KB + `boxWords` 243,081 B +
`eWords` 210,017 B（+ 探测用 `eLitData` 529,723 B）≈ **453 KB**（不含源级 e 探针）
vs A2 packed 证书 **1,107 B**。

---

## §1 两条基线（同轮复现，`logs/ab_round.txt`）

```
A2      : type checking took 2.31s  wall 10.65s  RSS 6,111,772,672   olean 623,056
landed  : type checking took 24.5s  wall 31.17s  RSS 7,637,630,976   olean 545,592
hybrid  : type checking took 44.9s  wall 52.37s  RSS 7,978,860,544   olean 779,968
```

A2 的 `#print axioms`（原文）：
```
'…Leaf0A2v2.iaCountB_eq' depends on axioms: [propext]
'…Leaf0A2v2.iaCheckFalse' depends on axioms: [propext]
```
landed 的 `#print axioms`（原文）：
```
'…T11Packed.leafCheck' depends on axioms: [propext]
'…T11Packed.leafShape' depends on axioms: [propext]
'…T11Packed.target_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```
混合 checker 的 `#print axioms`（原文）：
```
'…T11Hybrid.hyPass2_eq' depends on axioms: [propext]
```

> 注：A2 车道 2026-12-02 早先测 landed kernel 17.3 s；本时段同机（可能有并发车道）
> 复测 25.3 s。所有倍数用**同轮**值；对 17.3 s 的最有利换算也在 §3 给出。

---

## §2 混合设计（证书 + checker）

- **语义层**：逐节点选择
  - `H`（精确 Hessian）：v/g/e 与 landed `evalStep` 的 d* 公式同构；e 用子节点的
    **证书字面量 V/P** 计算（不再在 36 个入口里重复 `dVB/dPB`）；节点自身的 V/P
    由证书携带，checker 用 `dVB/dPB(v,g,e)` 做**双向包含**检查（即相等）。
  - `F`（一阶均值）：仅用于**结构仿射**节点（常梯度、零 Hessian）：`V = v ± Σw|g|`，
    `P = g`，`e = 0`（证书字面量必须为零）。
- **数据流**：DAG（24-bit words + 88-bit extras，A2 打包法）+
  `boxWords`（每节点 14 个 610-bit QR 字段：V.lo,V.hi,P0..P5）+
  `eWords`（每节点 42 个 270-bit 下三角 e 分子）+ `modesMask`。
- **终端**：root 字面量 `V.lo > 0`。
- **模式选择（emitter，确定性）**：结构 E-cone =
  从 root 的 Hessian 依赖向上回溯，沿 add/sub/mul 的非仿射子、inv/sqrt/atan 的
  非仿射子传播；其余节点为仿射 F。本叶 = **97 H / 52 F**。
- **最小集证据**（`logs/analysis_hy.txt`、`logs/removal_search.txt`）：
  - 全 149 节点的“朴素闭包”不是因为都需要精确 Hessian，而是仿射节点可安全走 F；
  - 97 点 E-cone 的**单点删除搜索**（删 i 及其 E-依赖向上闭包）找不到任何保持
    `V.lo > 0` 的删除；
  - 从 all-F 的贪心（按“每新增 H 节点的 root 增益”）：先加 {69,95,118,71} 闭包
    （62 节点，root `V.lo=−0.0901`），此后**只有**加入 root 的 E-闭包（→97/149）
    才能闭合；其它单点新增最好 −0.0870；
  - 非单调性实测：all-except-root（148 H）root `V.lo=−0.1606`，比 62 点集更差
    —— H 的 dVB 在部分仿射/线性节点上比一阶 mean-value 更宽，故不能用单调性
    做“更大集合必更好”的推断。
- **证书自洽性**：H 节点的 e 由子节点字面量 V/P/e 按 landed d* 公式重算，并与
  证书 e 字面量逐下三角项比较；F 节点的 e 字面量必须为零。V/P 与 `dVB/dPB`
  双向包含（等于）。因此证书数据在**数值上逐节点等于 landed evalStep 的 jet**；
  但见 §7（soundness 传输未完成）。

---

## §3 成本分解（实测，全部 `--profile type checking`）

| 探针 | 做法 | kernel | 说明 |
|---|---|---:|---|
| 混合全检查（全部分支） | e + V/P + 终端 | **44.9 s** | 同轮 |
| 初版原型（F/const/coord/lit 漏检） | 只有 H 分支检查（**不 sound**） | 38.6 s | 勘误 |
| 混合，只 H 分支 e 校验 | 只校验 e 字面量（**不 sound**） | **16.4 s** | packed e，下界 |
| 同上，但 e 用源级 `List QR`（O(1) 访问） | 只校验 e | **17.9 s** | eLitData；证明“访问方式”不是墙 |
| 去掉全部校验 | 只 fold + 终端 | **0.38 s** | **惰性**：e 通道未被 force，不是有效成本 |
| landed 全 checker | `checkNLI6 preC cert` | **24.5 s** | 同轮 |
| A2 一阶 fold | `iaCheck`（失败） | **2.31 s** | 同轮 |

⇒ 8 s 目标（≥2× vs 17.3 s）**未达到**：即使只算 e 校验（16.4–17.9 s）也已超过 8 s，
且该探针不 sound；加回 V/P 校验到 38.6 s。对最有利的 17.3 s 分母，e-only 也只有
~1.05×，混合全检查 0.45×。

---

## §4 为什么 box 记忆化没有赢

- landed 的 17–25 s 中，box（`dVB/dPB`）与 Hessian 通道的重复求值混在一起；
  A1 的 Q1 探针（box 全常量）曾给出 4.78 s 的“上界”，但 Q1 的终端不依赖 e 通道，
  其 `decide` 在惰性求值下并未 force 全部 Hessian 通道；本车道把 e 通道**逐项
  与字面量比较**后测得 16.4 s，说明 Q1 不是有效的上界。
- 把 V/P/e 全部变成证书字面量后，瓶颈变成 **97×21 个 Hessian 通道的公式求值 +
  逐项比较**（每项含 QI 乘/加与 250-bit 有理数运算），与 landed 的 42 导数通道
  同源。证书字面量化只消除了 box 的**重复**求值，不改变 Hessian DAG 的**一次**
  求值成本；而在“逐项校验”下这个一次成本就是墙。
- 源级 e 字面量（O(1) 访问）与 packed e（shift 解码）的 e-only 时间几乎相同
  （16.4 vs 17.9 s），进一步证明访问/解码不是主因。

---

## §5 soundness 状态（UNRESOLVED）

`hyPass2_eq` 只证明**混合 checker 对给定证书返回 true**（[propext]），
**不**证明叶命题。到 `checkNLI6` / `target_pos` 的传输**未完成**：

1. 需要 `HEq (X : HJ) (J : Jet 6)`：v/g 通道有理相等、eL 相等、`X.V = dVB w J`、
   `X.P = dPB w J`；
2. 每个 op 的 H/F 两分支同余：H 用 landed `d*`（子节点字面量满足 HEq + e 字面量
   校验）⇒ 结果与 `evalStep` 的 jet 满足 HEq；F 用仿射不变量（landed e = 0、
   `dVB = v ± Σw|g|`）；
3. fold 归纳：`hyFold` 成功 ⇒ `Fold (evalStep cert)` 成功且逐项 HEq；
4. 终端：root `X.V.lo > 0` 且 `X.V = dVB(root jet)` ⇒ `dSlackOk` ⇒ `checkNLI6`；
5. 再走 `checkNLI6_sound` / `leaf_target_pos`。

该证明约 500–800 行，且因 §0 成本失败（38.6 s ≫ 8 s）没有回报；按 §7 止损，
列为 UNRESOLVED（不是数学 NO-GO）。

---

## §6 负控

- `NegCtl.lean`：把 `boxWords` 第 2 个字（非常数零节点）加 1（扰动 V.lo 的
  分母字段），`theorem hyCheck_bad : hyCheck certNodes badBoxes eWords = false := by
  decide +kernel` —— **RC=0，[propext]，wall 5.73 s**（修正检查器后；
  初版漏检时该负控不通过，见 §3 勘误）。
- 数据级正控：`hyPass2_eq`（97/52 混合证书）+ Python 独立镜像 root `V.lo=+0.0389247321`。
- A2 负控：`iaCheckFalse`（A2 证书在本叶为 false，与 Python −0.3464 一致）。

---

## §7 D1–D6 / 边界

- **D1**（义务数）：同叶 149 节点，1 个证书单位；不变。
- **D2**（证书字节）：packed DAG 1.2 KB + V/P/e 字面量 ~453 KB（不含探测用
  eLitData）vs A2 packed 1,107 B —— **大幅变差**；这是“把 box/e 变成数据”的
  直接代价。源级 eLitData 再加 530 KB（只为探测 O(1) 访问）。
- **D3**（源）：`HyData.lean` ~1.0 MB（含探针）；checker `HyProto2.lean` ~10 KB。
- **D4**（olean）：叶 779,968 B vs landed 545,592 B（**+43%**）；数据模块
  `HyData.olean` 8,597,672 B（含 eLitData；若只留 packed eWords 约 0.9 MB，未重测）。
- **D5**（成本）：**未兑现**——混合全检查 0.55× landed（更慢）；e-only 探针
  对最好分母 17.3 s 也只有 1.05× 且不 sound。
- **D6**（信任类别）：checker 无误；`hyPass2_eq` [propext]。零 `sorryAx`。
- **STRUCTURAL-DIFF**：HOL 无同对象（T11 = STRUCTURAL/NO-COUNTERPART），
  kernel 倍数只对本仓基线成立。

---

## §8 UNRESOLVED

- **U1（soundness 传输）**：见 §5；未完成，故本车道**没有**新的叶闭合证明。
- **U2（≤8 s）**：未达到；边界 = 本叶 Hessian 通道求值成本（e-only 16.4–17.9 s），
  限本叶/当前 checker 表示/当前证书语言。
- **U3（Q1 上界失效）**：A1 的 4.78 s 是惰性求值下的“未 force e”读数；本车道的
  e-only 16.4 s 是 force 全部 e 通道的读数，二者不可比。
- **U4（证书体积）**：V/P/e 字面量化使证书从 1.1 KB 涨到 ~453 KB；若后续要
  压体积，需要 coarsen（外扩到 2^-k 网格）并补 widening 传输，未做。
- **U5（非单调性）**：H 集合的 root 值对集合不单调（all-except-root 比 62 点集更差）；
  “最小集”结论只覆盖结构 E-cone + 单点删除/贪心新增搜索，不是全 2^149 穷举。

---

## §9 交付物

- `lean/Kepler/Text/TaylorSecond/NLI6/T11Hybrid/`：
  - `HyData.lean`（生成：packed DAG、boxWords、eWords、eLitData、modesMask）
  - `HyProto2.lean`（混合 checker + `hyPass2_eq`）
  - `NegCtl.lean`（负控）
  - `HyDbg2..8.lean`（诊断，保留作证据）
  - `ListTest.lean` / `ShiftBench.lean`（字面量/移位微基准）
- `gen/`：`hy_exact.py`（landed/A2 精确镜像）、`hy_num.py`（模式相关镜像）、
  `analyze_hy.py`（最小集分析）、`emit_hy2.py`（证书生成器）、
  `emit_hy.py` / `pack_a2.py` / `ia_exact.py` 等（A2 输入复用）。
- `logs/`：`ab_round.txt`、`analysis_hy.txt`、`removal_search.txt`、各编译
  `.out/.time`（含 `--profile`）。
- `patch.diff`：**新增文件**（不应用；主仓 tracked 零改动）。
- `SHA256SUMS`：全部文件逐字节；快照 0 symlink。
