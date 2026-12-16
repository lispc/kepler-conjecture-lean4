# DELIVERY — lp-dual-representation-audit-w1（零 Lean 表示审计）

- 日期：2026-11-18；基线 HEAD `4f9e12cd`（工作树有他人未提交 docs 改动，本车道零接触）
- 性质：纸面/只读审计。**未跑任何 Lean/lake/replay**；主仓 tracked 零改动；未改 LP/D 证书层；未派下级 agent
- 交付物：`DELIVERY.md`（本文件）/ `Evidence.md` / `data-tables.md` / `analyze_leaf_sizes.py` / `account_leaf_source.py` / `b/START.md`

## 0. 一句话结论

「约 137 KB 源码 → 约 19 MB olean」的真身是 lp-pilot-w1 CALIB 的试点叶
`T114084514923t0000`（Bench 合并形 137,780 B → 19,380,352 B，141×）。
**olean 字节的 ≥99.6% 是数据字面量（cs/certY/b）的序列化，证明项+装配 ≤0.4%；
kernel `decide` 归约成本是 CPU（elaboration 期）不进 olean 字节**。
两者都有 lp-pilot-w1 的实测直接证据（Data 19.33 MB vs Assembly 0.07 MB）。
「当前 Text bound 叶」（骨架）则是 72 KB 源 → 3.93 MB olean 的 250-sorry 模块，
与 19 MB 是两种对象，账本数字须区分（见 §2）。

## 1. 尺寸先核（必做 1）——工单数字的出处与现状

| 口径 | 实测 | 状态 |
|---|---|---|
| 工单「约 137 KB 源码 → 约 19 MB olean」 | lp-pilot-w1 Bench（T114084514923t0000，664v×2767r×3202nnz）137,780 B → 19,380,352 B | **出处确认**（lp-pilot-w1 CALIB/Evidence:40）；这是**试点闭合形**，不是 Text 骨架 |
| Text/LP 骨架叶（当前账面 42,889 sorry） | 174 文件：源中位 71.9 KB；olean 一律 ~3.93 MB（3.58–3.93） | 与工单数字不同对象；olean 由 250 条 sorry 摊出（回归 ~19 KB/定理） |
| 在库样板 PilotCM204880136538（915v） | Data 293 KB + Assembly 2.7 KB；池内无 olean（未编过）；lpaudit 同类实测 20–22 MB/记录 | 估计量级同 19 MB |
| infeasible T* 189 模块 | 源 36–237 KB → olean 19.4–55.3 MB；合计 4.52 GB（池内实测） | 稠密阵，850 B/条目常数极稳 |

旧数「137 KB/19 MB」**不算 stale**（它就是试点叶实测），但它描述的是
「单叶闭合产物」而非「Text 骨架叶」。两口径都已在 Evidence/data-tables 钉死。

## 2. 归因（必做 2）——成本来源逐类 + 证据分级

### A. 已证事实（源码/日志/尺寸直接可证）

1. **olean 字节 ≥99.6% 是数据模块**。同记录 Data.lean olean 19.33 MB vs
   Assembly.lean olean 0.07 MB（lp-pilot-w1 CALIB Phase 2 实测）。Assembly 含
   3 个 `by decide` + split term + sound 引用 + bound/bound_lt/gamma_lt。
2. **`by decide` 的证明项是小项**（`of_decide_eq_true` 形），CPU 归约发生在
   elaboration 期 kernel whnf，不进 olean 字节。⇒ 「olean 大」≠「内核 decide 大」；
   decide 的成本是 wall/RSS（M3 实测 ~31 s/叶、RSS 7.3–9.8 GB）。
3. **ITree 重复嫌疑排除**：`ITree.ofList certY d` 按头注「built transiently
   inside the decide」在 decide 内瞬态构造，不进 olean；olean 里只有定理类型中
   的 `ITree.ofList certY d` 小项。
4. **源内占比**：137 KB 叶 = cs 70.8% / certY 14.2% / b 13.2% / scalar 0.4%；
   915-var 叶 = cs 48.3% / certY 42.2% / b 8.9%（certY 随 D 位宽膨胀：该叶
   certD ≈ 700 位、Y 均 29.5 位；137 KB 叶 D 仅 233 bit、Y 均 4.8 位）。
   ⇒ **certY 是不可忽略的第二成本轴，且其占比叶间方差大**。
5. **生成方式**：`socert.py --col-major` 发射；CS_CHUNK=100 / VEC_CHUNK=250
   分块 + 每列 `([...] : ColI)` 标注（源码注明：防嵌套字面量 pending-MVar 超线性）。
   `gen_lp_skeleton.py --emit-closure` 把骨架 sorry 行原地换单行转发（叶名不变，
   LPAll 零改动）；闭合先例 = LPLeafInfeas00（190 转发，2.22 MB/模块 ≈ 11.7 KB/定理）。
6. **import/序列化影响（磁盘墙机制）**：lake 需一次性保留全部产物 olean 才能
   构建 LPAll（lpaudit IMPORT_PLAN）；42,889 × ~19.4 MB ≈ 0.83 TB（CALIB 中心值）。
   每个产物模块还带 `.olean.hash`（16 B）sidecar，量小。
7. **infeasible 稠密表示对比**：T* 用 `List (List Int)` 稠密（零也全存），
   4 个样本实测 818–862 B/条目，跨维度极稳；bound 稀疏 (idx,coef) 对 137 KB 叶
   折算 ~4,800 B/nnz（按源占比折算，见 B2）。

### B. 合理推断（机制可溯源 toolchain 源码，未在本仓做分解实验）

1. **膨胀主机制**：Lean 4.32 olean = `ModuleData` 紧凑对象图落盘
   （`Lean/Environment.lean:109 structure ModuleData`，`compact.cpp`）。
   每个 Expr 节点是 ~24–32 B 堆对象；一个字面量列表元素摊 ~10–30 个对象
   （app spine 显式 + `List.cons`/`Prod.mk`/`OfNat`/`Neg.neg` 包装 + 字面量
   payload）。源码 1 个 `(148, 100000000000000)` 元组 → olean ~300+ B。
   这解释了 100–140× 膨胀的主部。证据：toolchain 源码（只读引用）+ §A1/A7 实测常数。
2. **双份存储**：term（Expr 值）与 VM 求值对象/字节码分别占空间
   （`writeModule` 写 exported/server/private 三段 + `.ir` 边车；本池只保留
   exported `.olean`）。term:value 各占多少未分解。
3. **骨架叶 ~19 KB/sorry、~11.7 KB/转发** 的每声明开销显著高于常态小定理模块
   （本池 Reduction5/LPFarkas 虽含真实证明项不宜直接比；正常 Lean 每声明经验
   值 ~0.5–2 KB）。构成未 isolate——疑似每模块环境扩展条目 × 大闭包，列为假设 C4。

### C. 未验证假设（必须以后 Lean 实验区分）

1. olean 内部三分解（term Expr 值 / VM 字面量表 / 扩展条目）——本单禁令下
   不做反编译，无法继续；A/B phase 0 用变体模块差量法可测。
2. 按源占比把 19.38 MB 分摊到 cs/certY/b（≈13.7 / 2.75 / 2.56 MB）——假设
   各类 B/源字节恒定，未实测（entry 嵌套深度不同，偏差可达数倍）。
3. packed 表示（ByteArray 容器 / 单 Nat 混合进制容器）的实际 olean 与
   kernel 解码成本：`ByteArray.get` 的内核 whnf 支持度未证实；单 Nat
   mod/div 解码的内核耗时未实测。
4. 每 sorry ~19 KB 的精确构成（对闭合后账本影响小：闭合叶是转发形 11.7 KB，
   且 250 叶摊 2.2 MB 仅占总账 ~0.5%，非杠杆）。

### D. 明确不是成本来源的项（排除清单）

- 内核 `decide` 归约本身（CPU，不占 olean 字节）；
- ITree 实体化（瞬态，不进 olean）；
- checkDualCMTF_split/sound 装配（Assembly 全模块 0.07 MB）；
- import 闭包字节（olean 只按引用计 import，不复制被 import 模块内容）。

## 3. 对照（必做 3）——bound vs infeasible vs Pilot/Bench

| 维 | bound 叶（T1140…/PilotCM 形） | infeasible 已闭叶（T*） | LPPilot/Bench |
|---|---|---|---|
| 源码形 | Data（cs 稀疏/certY/b 分块）+ Assembly 分开；Bench=合并自包含 | 单文件：稠密 `⟨vars, [[...]]⟩` core + rowCoreOf 桥 | LPPilot=试点 A+B+C 三合一（182.6 KB）；Bench=137.8 KB 单文件 |
| 对偶数据 | certY ~2.8–3.9k 项、D 233–2300 bit、Y 均 4.8–29.5 位 | Farkas 乘子（稠密于行） | 同 bound（试点 A = 同记录） |
| 证明形 | base/cols/gamma 3×`by decide` + `checkDualCMTF_split` term + sound 引理 | core_shape/core_farkasCheck 2×`by decide` + 纯 List 归纳桥 | 同 bound |
| olean | 19.38 MB（664v 实测）；915v 级 20–22 MB（lpaudit） | 19.4–55.3 MB（850 B/稠密条目） | Bench 19.38 MB；LPPilot 23.9 MB |
| 编译账 | M3：~31 s/叶 wall，RSS 中位 8.67 GB（旧定标 8.67/9.83） | 同左量级 | 旧 128 核机：端到端 650 s（915v） |
| 已有关键实测 | Data:Assembly = 99.6:0.4 | 稠密零全存是 2.7× 于稀疏同 nnz 的浪费源 | 字面量阐明 423 s（915v，旧机） |

要点：bound 与 infeasible 的 olean 成本**同构**（都是数据字面量序列化）；
infeasible 更差是**表示选择**（稠密），不是本质。生成器已有
`emit_farkas --col-major` 列主序 infeasible 通道（T 文件头注），但落库的 189
个仍是稠密形——这是家族级改进位，不在本单 A/B 范围。

## 4. A/B 实验设计（必做 4，仅设计不实施）

### 4.0 代表叶选择

`T114084514923t0000`（工单 137 KB 数字的原身；最小 root：664v×2767r×3202nnz；
重放链 `gen_data → glpsol → flatten → SoPlex exact → socert.py --col-major`
已两次验证可复现；工件仍在 `/tmp/lp-pilot-w1/lean/Kepler/LP/T114084514923t0000/`）。
理由：编译最快（~31 s/迭代）、数字可直挂工单口径、产物模块零 import 依赖。

### 4.1 Phase 0 探针（先 30–45 min，三道，全部 /tmp、岛协议单文件编译）

- P1 每声明地板：250×`theorem tN : True := sorry` 单文件 → 测每 sorry olean
  开销（验证/否定 C4，骨架叶 3.93 MB 是否可压缩）。
- P2 `ByteArray.get` 内核 whnf 探针：`example (a : ByteArray) : a.get ⟨0, by decide⟩ = … := by decide`（小例）→ 若 kernel 不支持则 Arm A1 直接出局。
- P3 单 Nat 解码探针：~10,000 bit Nat 的 `%`/`/` 常量解码链 kernel 耗时 → 定 A2 解码成本数量级。

### 4.2 实验臂（1 个控制 + 2 个主臂 + 1 个可选臂）

- **A0 控制**：Data+Assembly 现状（直接复用 /tmp/lp-pilot-w1 工件或 socert 重放）。
- **A1 ByteArray packed**：cs/b/certY 换成 3 个 `ByteArray` 字面量（定长记录
  打包：varint 索引 + 变长大数），产物模块内自带纯解码器 `unpack : ByteArray →
  List (Int × ColI)` 等。**不动 `Kepler.LP.ColMajor`/`LPCert`**（解码器属实验
  私有；若车队化再议归属）。定理陈述一字不改，`bound`/`dual_check` 名字/类型
  不变。改动文件：仅 `Data.lean` + 新增解码 def（产物模块内）。
- **A2 单 Nat 容器**：全部证书数据编码为一个 `Nat` 字面量（混合进制：
  头段存长度表，体段变长整数），解码用 `%`/`/` 链。改动文件同 A1。
  内核兼容性风险最低（bignum mod/div 是内核常规归约）。
- **A3（可选）分片 decide**：cols_check 拆成 ~7 片（每 100 列）×`by decide`
  + term 链 `Bool.and_eq_true_iff.mpr`（生成器历史上有同款 row-major 分片
  先例，socert.py:439）。Data 不变；只测 wall/RSS 曲线与心跳鲁棒性，olean 预期
  不变。用于回答「split 显式证明 vs decide」而不再是 olean。

### 4.3 测量指标（每臂同机、全局 lean 锁、`nice -n 19`、单文件岛协议）

1. elab wall：`/usr/bin/time -p` 分别编 Data 与 Assembly（分开测，归因数据 vs 证明）；
2. 峰值 RSS：`/usr/bin/time -l` maxrss；
3. olean 字节（Data.olean / Assembly.olean 分开 stat）；
4. `#print axioms`：`bound` 必须恰 `[propext, Classical.choice, Quot.sound]`、
   `dual_check` 恰 `[propext]`（lp-pilot-w1 先例值）；任何漂移即弃臂；
5. 陈述不变性：`bound` 定理类型与 A0 逐字节比对（diff 类型行）；
6. import 闭包不变（`import` 行只允许新增实验私有解码 import）。

### 4.4 预注册判定与回退

- **判定**（车队级意义的门槛，先于实验写死）：
  olean(A1 或 A2) ≤ 50% × A0 **且** wall ≤ 1.3 × A0 **且** axioms 全等 ⇒
  值得上报用户批「生成器表示改造」车道（车队预期按同比例外推，但注明
  nnz/D 分布差异）；
  降 20–50% ⇒ 灰区，连同 CPU 代价报用户裁决；<20% ⇒ NO-GO，账本关闭该路线。
- **回退条件**：任一臂 RC≠0、axioms 漂移、wall >2× A0 无相应 olean 收益、
  或 P2/P3 探针失败 ⇒ 弃该臂，A0 与主仓零影响（全部工件在 /tmp）。
- **不新增依赖**：只用 core Lean（含 Init 的 ByteArray/Nat），不引 Mathlib 新件。

## 5. 已证事实 / 合理推断 / 未验证假设（必做 5）

| # | 命题 | 分级 |
|---|---|---|
| F1 | 137 KB→19 MB = T114084514923t0000 Bench 实测（141×） | 已证 |
| F2 | 同叶 Data:Assembly olean = 19.33:0.07 MB（99.6%:0.4%） | 已证 |
| F3 | `by decide` 证明项小、CPU 成本在 elaboration 期 | 已证（term 形 + 账分流） |
| F4 | ITree 瞬态不进 olean | 已证（头注 + 定理类型只含小项） |
| F5 | 源内占比 cs/certY/b = 70.8/14.2/13.2（137 KB 叶）、48.3/42.2/8.9（915v 叶） | 已证 |
| F6 | 骨架叶 olean ~19 KB/sorry、Infeas 转发 ~11.7 KB/定理 | 已证（回归 n=174） |
| F7 | T* 稠密条目 818–862 B/条目（4 样本） | 已证 |
| F8 | 磁盘墙机制 = 42,889 产物 olean 需同时驻留 ≈ 0.83 TB | 已证（CALIB+IMPORT_PLAN） |
| I1 | 膨胀主机制 = Expr 对象图 ~24–32 B/节点 × 每字面量 ~10–30 节点 | 合理推断（toolchain 源码溯源） |
| I2 | term 与 VM 字面量表双份存储 | 合理推断 |
| I3 | olean 按源占比分摊 cs ≈13.7/certY ≈2.75/b ≈2.56 MB（137 KB 叶） | 推断（各类嵌套深度不同，偏差可达数倍） |
| I4 | packed 表示现实目标 ~2–5 MB/叶（≈4–10×） | 推断：下限论据=裸信息 ~40–60 KB/叶（2,872 nnz×~10 B+Y/b），上限受内核解码表示约束；**非承诺** |
| U1 | olean 内部 term/VM/扩展三分解 | 未验证（A/B phase 0） |
| U2 | ByteArray.get 内核 whnf 支持度 | 未验证（P2 探针） |
| U3 | 单 Nat mod/div 解码内核成本 | 未验证（P3 探针） |
| U4 | 每 sorry 19 KB 精确构成 | 未验证（对总账影响 ~0.5%，低优先） |

## 6. GO / NO-GO 建议

- **对「单叶 A/B 实验」本身：GO**。依据：成本 3–6 车道时全在 /tmp、零仓库风险、
  复用 lp-pilot-w1 工件与锁纪律；决策价值高——磁盘 0.83 TB 是 42,889 闭合的
  唯一硬墙（nli-campaign §6：CPU 795 h 可行、存储不可行），而 F2 已证墙的内容
  ≥99.6% 是可表示层（数据字面量），不是语义层。
- **对「车队级表示重构」：不预支结论，条件待命**。只有 A1/A2 达到 §4.4 门槛
  才上报；若仅 A3 有收益（CPU 侧），则对磁盘墙无意义，如实报 NO-GO。
- **缩小幅度依据**（回应「不得报无来源倍数」）：信息论下限 ~40–60 KB/叶
  （实测 digit 量折算）；机制上限受「内核可解码表示」约束，I4 的 4–10× 是
  推断区间不是预测；若 A/B 实测落在 <20%，按预注册判 NO-GO。

## 7. 边界与状态

- 零 Lean：未跑 `lake env lean`/build/gate/replay；统计用 stat/wc/rg/自写
  两个只读 Python 脚本（已进快照）。
- 主仓 tracked 零改动；pq 未动（pq §8「LP dual 表示审计在排队」相对 §1 在飞
  为滞后条目，由编排者按 §6 文档纪律处理，本车道无权改）。
- UNRESOLVED 项全部在 §5 表 U1–U4，无编造归因。
- 状态：在飞事项全部完成，本车道**阶段完成**，无暂缓项。
