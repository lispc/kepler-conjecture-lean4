# HOL 浮点区间 vs 我方精确有理 — 为什么他们能用浮点、sound 吗、我们贵在哪

> **LIVE**（2026-12-07 创建；**2026-12-07 按 GitHub issue #4 修订**——四点偏差全部采纳，修订处标
> `[rev 2026-12-07 per issue#4]`，文末 ERRATA 列被修正的旧表述）：技术说明，回答「HOL 每叶价比
> 我们便宜几十倍且用浮点，为什么它是 sound 的、我们能不能照做」。**实时数字以
> [`priority-queue.md`](priority-queue.md) 与各快照 `REPORT` 为准**；本文只钉机制与判词，数字带
> 快照/日期引用。证据出处集中在 §1.3 与 §2；三核查项（base/min_exp、`arith_cache` 机制、
> `informal_float.hl` 表示）已由 `hol-float-docfix-w1` 落地（快照 `CHECKS.tsv`）。
> 相关：[`hol-parity-gate.md`](hol-parity-gate.md)（§7.3 带宽章程）、
> [`nli-hol-upgrade.md`](nli-hol-upgrade.md)（HOL NLI 整体复核）、[`architecture.md`](architecture.md)（信任模型）。

## 1. 结论（先给答案）

1. **HOL 的浮点不是"近似"，是"算得快的严格区间端点"。** Flyspeck 形式侧的每个数都落在 `:real` 上，
   浮点被定义成 **base-200 截断浮点数**（`float_num s n e = ±n·200^(e−min_exp)`，`min_exp=50`；
   `[rev 2026-12-07 per issue#4]` 旧文误写「精确二进有理数 dyadic / 2^e」——基数是
   `Arith_options.base = 200` 不是 2，且可表示集分母含 5 的因子、**并非 dyadic**）。
   区间运算是**定向舍入的严格 enclosure**。「浮点不精确」在这里不构成信任漏洞——不精确的是十进制抄写，
   不是命题。
2. **Sound 的信任结构是两级**：非正式侧（OCaml `informal/` 的 **Big_int/Num 软件浮点** +
   `informal_code/` C++ 的 **IEEE double**）做**搜索与证书构造**（快）；正式侧 HOL Light 里，
   每个区间/浮点运算有**已证定理**背书（`float_theory.hl` 的 `float_num`/`FLOAT_*` 引理族 +
   `interval_arith.hl` 的 `APPROX_INTERVAL` 等）。最终定理信任 = 标准 HOL 逻辑 + 已证定理，
   **零条浮点信任公理**。`[rev 2026-12-07 per issue#4]` 旧文把 OCaml `informal/` 侧归入
   「硬件浮点」——实测是 Big_int 软件模拟（`informal_nat.hl:53-55`、`informal_float.hl:65,68`），
   硬件 IEEE double 只在 `informal_code/` C++（`interval.cc:40,52,88-90,206`）。
3. **我们贵几十倍不是因为"我们傻"**：我们的 verify 侧在 Lean kernel 里用精确有理（bignum）
   **把整棵 jet DAG 重算一遍**，每步 O(bits) 且分子沿 DAG 膨胀；HOL 正式侧**不是**「每步一次硬件指令」
   `[rev 2026-12-07 per issue#4]`——它是 **LCF 内核里逐步推导的软件截断浮点**：每步 = OCaml 原生控制流里
   应用原始推理规则（`INST`/`TRANS`/`MK_COMB`/`MY_PROVE_HYP`…）+ 查**预证 base×base 算术定理表**
   （`arith_num.hl:961,1126,1201-1208`）+ 命中 **`arith_cache` 跨步定理缓存**（`arith_cache.hl`）。
   实测锚：HOL `2_2_2` batch3 **0.7423 s/叶**、`n1_i30` **3.782 s/叶**（`ox-shared-terminal-parity-w1`；
   见 pq 与快照）；我方精确有理分类锚 **9.55–12.4 s/叶**、packed K 主叶 ~3.8 s→3.3 s
   （`t11-222-perfopt2-w1`，2026-12-07）——**算术类差是带宽的主因，叶数差是次因**（QITNPEA1
   PARITY CARD 同结论：叶数比 1.18–1.23×，每叶价差 4–9×）。0.74–3.78 s/叶这个量级本身就是
   「非硬件浮点」的自洽证据（informal C++ 快 ~3,000×、CoqInterval 纯内核软浮点反快 8–74×，
   [`nli-hol-upgrade.md`](nli-hol-upgrade.md)`§3:87`）。
4. **我们其实已经是同构结构**（离线搜索 + kernel 精确重查），贵在 verify 侧。
   追平浮点优势的路线：**(a1) 复刻 Harrison "已证 IEEE 浮点层"**（`Float` 走 libc FFI = 新信任类别、
   大工程 ⇒ NO-GO，维持）；**(a2) 纯软件小字宽截断浮点/单字定点阶梯**——`Dyadic(m,e)`（m<2^64 或
   m<2^32）+ `Nat.shiftRight` 定向舍入、零 FFI、纯标准三、数百行 soundness——这才是 **Solovyev
   `float_num` 在 Lean 4 的真正对应物**，独立可评估，勿与 (a1) 混绑误杀
   `[rev 2026-12-07 per issue#4]`；
   **(b) 继续压薄 kernel 要重查的证书**（RT/CT、K 模块、guards、srccompact——已从 4.36× 到
   3.45–3.50×，收益递减）；**(c) 外部算 + 地面事实准入**（585 `native_decide` 基座同思想，
   禁令不再添加）。
5. **对 §7.3 的直接含义**：GLF **R-a（TM 全重放 = 抄 HOL 的算法）判死**是因为我方 TM 检查的
   每叶算术价贵几十倍，不是算法抄错了；R-b（我方 packed plain 路线）反而是**不抄 HOL** 的
   WITHIN 路线。结构性差异应记 `STRUCTURAL-DIFF`，根因锚在**执行模型**：HOL = OCaml 原生控制流 +
   LCF 规则 + `arith_cache` 跨步定理缓存；Lean = 无 kernel 字节码 VM（lean4 issue #5806），
   `decide +kernel` 在 `Kernel.whnf` 做 AST/DAG 解释归约且无跨步缓存——可复算下界 =
   每叶 op 数 × 每 op 价差，而不是把它当工程债 `[rev 2026-12-07 per issue#4]`。

## 2. HOL 侧机制（文件级证据）

### 2.1 形式侧：一切命题在 `:real` 上；浮点 = base-200 截断浮点

- `reference/flyspeck/formal_ineqs/arith/interval_arith.hl:15`：
  ```text
  interval_arith (x:real) (lo, hi) <=> lo <= x /\ x <= hi
  ```
  区间是 `(lo, hi)` 一对实数；**所有引理的陈述都是实分析命题**（`:37` `APPROX_INTERVAL`：
  `(a <= lo /\ hi <= b) /\ interval_arith x (lo,hi) ==> interval_arith x (a,b)`；
  `:41` `INTERVAL_NEG` 等）。
- **基数**：`formal_ineqs/arith_options.hl:11` `let base = ref 200`（注释：even base 使 inv(2)
  可精确表示）；`arith_num.hl:73` `arith_base = !Arith_options.base`；azure 产线镜像同值
  （`azure/formal_ineqs-nat/arith_options.hl:11`）。`docs/FormalVerifier.tex:207` 明说：HOL Light
  默认自然数是二进（base=2），本工具默认 100、Flyspeck 用 200——**基数是自由参数，选 200 是为了
  位数更少、步数更少**。
- **`num_exp` 定义**（`formal_ineqs/arith/num_exp_theory.hl:16-19`）：
  `num_exp n e = n * arith_base EXP e`，即 **n·200^e**（`:18` 保留着被注释掉的旧 base-2 定义
  `num_exp n e = n * 2 EXP e`——历史演变证据）。`min_exp = 50`（`arith_options.hl:21`）。
- **浮点定义**（`formal_ineqs/arith/float_theory.hl:28-29`）：
  ```text
  float_num s n e = (if s then (-- &1) else &1) * &(num_exp n e) / &(num_exp 1 min_exp)
  ```
  即 **±n·200^(e−50)**；`:38-44` `float_alt` 给出显式 200 幂形式（e<min_exp 时为 ±n/200^(50−e)）。
  `[rev 2026-12-07 per issue#4]` 可表示值集 = {±n·200^k}（k≥0）∪ 下溢侧 ±n/200^k——分母含
  5^2k 因子，**不是 dyadic 有理数集**；「dyadic」一词只适用于我方 (a2) 的 base-2
  `Dyadic(m,e)`。`FLOAT_NEG/FLOAT_ABS/FLOAT_EQ_0/FLOAT_INTERVAL_FT_IMP_0` 等是**关于实数的
  定理**，不是浮点公理。
- `reference/flyspeck/formal_ineqs/arith/eval_interval.hl:1-16`：形式化区间求值模块，
  连 exp/log/atn/asn/cos/sin/matan 的区间求值都有专门模块（`trig/*_eval.hl`）。
- `reference/flyspeck/formal_ineqs/verifier/m_verifier_main.hl:1-15,524-592`：正式验证主函数；
  `verify_ineq0` 是**两阶段**——先 `Informal_search.construct_certificate`（informal 侧构造证书），
  再 `m_p_verify_list`/`m_verify_list`（正式侧逐叶重证）。

### 2.2 正式侧的每步成本 = LCF 规则 + 预证定理表 + 跨步缓存（非硬件指令）

`[rev 2026-12-07 per issue#4]`（新节）

- **内核**：HOL Light LCF 内核 10 条原始推理规则（`azure/hol-light-nat/fusion.ml:499,502,512,522,
  532,542,546,552,560,564` = REFL/TRANS/MK_COMB/ABS/BETA/ASSUME/EQ_MP/DEDUCT_ANTISYM_RULE/
  INST_TYPE/INST；`:496` 注释「TRANS is derivable but included for efficiency」）。定理是
  `thm` 抽象类型的内存值，**不落 proof object**——与 [`nli-hol-upgrade.md`](nli-hol-upgrade.md) §1
  LCF vs DTT 表逐格一致。
- **预证定理表（装载时prove、运行时查表）**：数字定义成 200 个数字符 `D_0..D_199`
  （`arith_num.hl:86,106`）；**加法表** `th_add_table = Hashtbl.create (maximum*maximum)`
  （`arith_num.hl:961`，即 base×base=40,000 项、每项是带进位标志的已证定理）；**乘法表**
  `mul_array = Array.make (maximum*maximum)`（`:1126`）+ `gen_mul_table`（`:1201-1208`）。
  运行时加法 = 逐位 `INST` 实例化表内定理 + `TRANS`/`AP_TERM` 链接
  （`:984-1010` `raw_add_conv_hash`）——纯推理规则，无一步原生算术指令直接进证明。
- **定向舍入**：`lo_num_conv`/`hi_num_conv p`（`arith_float.hl:308-365`）产出
  `|- n <= m`，m 保留 ≤p 个非零数字（`:332` 注释原文），定理依据是每数字预证单调性表
  `lo_thm_table`/`lo_thm2_table`/`hi_thm_table`（`:254-301`）。
- **浮点运算推导**：`float_mul_lo pp f1 f2`（`arith_float.hl:1232-1274`）= 查表舍入尾数 +
  `INST` 实例化预证引理（`FLOAT_MUL_FF_lo` 等，`:1123-1127`：`num_exp n e <= num_exp n1 e1 *
  num_exp n2 e2 ==> float_num F n r <= float_num F n1 e1 * float_num F n2 e2`）+
  `MY_PROVE_HYP` 闭假设。注意 `float_mul_lo` 是 **OCaml 函数（返回 `thm`）**，不是形式化常量；
  产出定理形如 `float_num F n1 e1 * float_num F n2 e2 (<=|=) float_num F n r`。
- **`arith_cache` 跨步定理缓存**（三核查项②，`arith_cache.hl`）：缓存对象是**已证定理**——
  key = 两操作数数字符常量名串接串（`num_tm_hash`/`op_tm_hash`，`:93-104`）；缓存
  le/add/sub/sub_le/mul/div 六张表（`:25-30`，各上限 `max_cache_size = 20000`，
  `arith_options.hl:17`）；miss 时经 `Arith_num` 算出定理后回填（`:139-201`），**命中直接返回
  定理值 O(1)**；失效 = 达上限**整表清空**（`my_add`，`:17-23`）或手动 `reset_cache()`（`:49-56`）。
  float 层同构：mul/div/add/sub/sqrt/le/max 七表，key = 方向("lo"/"hi") + 精度 pp + 两 float
  项哈希（`arith_float.hl:2445-2470,2575-2583,2620-2659`；`float_log` 可开操作日志，
  `arith_options.hl:26`）。**规模证据**：base=200「requires more memory to remember additional
  theorems」（`docs/FormalVerifier.tex:207`）；「each cached operation has its own cache」上限
  20000（`FormalVerifier.tex:227`）；产线实测 23,237 条 OXLZLEZ（`azure/ineqs.txt` wc -l=23237）
  以 pp=6、eps=1e-10 验证并留定理摘要（`azure/main_verifier.hl:16,21,32-37`；
  `azure/results/hashes.txt`）。
  > **UNRESOLVED（唯一残项）**：Flyspeck 验证时的**命中率数字**（如 `print_stat` 输出：
  > `arith_cache.hl:32-45,76-89` 就是计数器机制）不在 `reference/` 仓内——缺 Solovyev 论文统计表
  > 或 azure run log 才能定；机制、key、失效与规模证据如上已钉。

### 2.3 非形式侧与运行时

- `reference/flyspeck/formal_ineqs/informal/`（`informal_float.hl`、`informal_interval.hl`、
  `informal_eval_interval.hl`、`informal_search.hl`）：OCaml **Big_int/Num 软件浮点**区间引擎，
  负责搜索/剪枝/证书构造。表示 = `type ifloat = bool * nat * int`，`type nat = big_int`
  （`informal_nat.hl:53-55`、`informal_float.hl:65,68,103`）——**不是硬件 IEEE 754**
  `[rev 2026-12-07 per issue#4]`。原生 `float` 只出现在两处 I/O 边界：`float_of_ifloat`
  （打印用 `approx_num_exp 30` 近似，`:113-116`）与 `ifloat_of_float`（十进制输入截断成
  Big_int 尾数，`:118-154`）；另有控制参数用 float（`informal_search.hl` 的
  `max_width : float`、eps）——它们是**控制流阈值，不进证书数值**。
- `reference/flyspeck/informal_code/interval_code/`（C++ `lineInterval_inline.h` 等）：
  **硬件 IEEE double** 的更快区间实现（`interval.cc:40,52,88-90,206`），供量产使用。
  定向舍入接口两侧一致：`lo_float/hi_float pp`（`informal_float.hl:160-168`）↔
  `float_mul_lo/hi pp`（`arith_float.hl:1232+`）——同一签名、同一 pp 精度语义、不同实现。

### 2.4 桥（soundness 的来源）

**每个运行时区间运算的结果都被一条已证引理覆盖**：形式侧证明的骨架是
「`x ∈ [lo,hi]`（`interval_arith`）∧ `[lo,hi] ⊆ [a,b]`（已证单调/稠密引理）
⇒ `x ∈ [a,b]`」的链式实例化；运行时只负责把 `lo,hi` 这对**base-200 浮点端点**算出来
（informal 侧用 Big_int 软件算术、正式侧用查表+LCF 规则把同一算术重演成定理）。
定向舍入保证 `[lo,hi]` 真包含精确值——端点向两侧各让一步，让出去的量本身就是有理数。
因此：**假声明会在内核里 FAIL，浮点只影响"算得快不快"，不影响"对不对"**。

> `[rev 2026-12-07 per issue#4]`（旧 UNRESOLVED 已按 S1 核查落定）：
> informal 与 formal 的桥不是逐行文本对应，而是**同签名平行实现 + 两阶段重证**：
> ① `Informal_float` 与 `Float_ops` 提供同签名运算族（`mul_float_lo pp` ↔ `float_mul_lo pp`）；
> ② `verify_ineq0`（`m_verifier_main.hl:524-592`）先 informal 构造证书
> （`Informal_search.construct_certificate`），再正式侧 `m_p_verify_list`/`m_verify_list`
> 从头重演——证书数值错误会在正式侧 failwith（如 `float_mul_lo: underflow`）或产出矛盾；
> ③ 舍入模式控制 = pp 精度参数 + lo/hi 方向选择，两侧一致（`arith_float.hl:332` 注释原文；
> `informal_float.hl:160-168`）。残留 UNRESOLVED 仅剩 §2.2 的缓存命中率数字。

## 3. 我方为什么贵几十倍（机制对比）

| 维度 | HOL Flyspeck | 我方（Lean） |
|---|---|---|
| 数表示（HOL 正式侧） | `:real` 命题 + base-200 截断浮点 endpoint（±n·200^(e−50)） | 精确有理（`Nat`/bignum 比值），全程无舍入 |
| 每步成本 | OCaml 原生控制流：LCF 规则应用 + 查预证 base×base 定理表 + `arith_cache` 命中回填；软件算术，**无硬件浮点指令** | O(bits)，分子沿 DAG 膨胀，kernel 对象 churn |
| 跨步复用 | `arith_cache`/float 缓存把重复子计算变成 O(1) 定理查表 | 无跨步缓存：`Kernel.whnf` 对每次 `decide` 从头解释归约 |
| 每叶工作 | 证书压缩后的端点计算（区间实例化，informal 构造 + 正式重演） | 整棵 jet DAG 精确重算（`checkNLI6`/packed K 路径） |
| 运行时环境 | OCaml 原生代码（LCF 内核内计算，不落 proof object） | Lean kernel 内解释执行 `Decidable`/`decide`（无 VM，lean4 #5806） |
| 搜索/证书构造 | 与验证同系统（同进程 OCaml，`m_verifier_main.hl:524-592` 两阶段） | 离线（Python/精确区间）产出，kernel 只重查 |

**我方现役通道的数表示**（`[rev 2026-12-07 per issue#4]` 新表；口径与
[`nli-hol-upgrade.md`](nli-hol-upgrade.md) 逐条对齐）：

| 通道 | 数表示 | 舍入 | 出处 |
|---|---|---|---|
| `checkNLI6`/`checkNLI6M`（通用 checker） | 精确有理膨胀（Rat/bignum） | 无 | [`nli-campaign.md`](nli-campaign.md)`（machine-closed 节）` |
| packed K / T11 词表 | bignum 整数词表（逐字面量） | 无 | pq `t11-222-perfopt2-w1` 行（引用不抄数） |
| LP 通道 | `Int`/2^256 定点 | 无舍入 | [`nli-hol-upgrade.md`](nli-hol-upgrade.md)`§2:65` |
| 829 Hessian | 精确 dyadic 链（Dyadic 生尾数后端） | 无（精确 dyadic） | [`nli-829-hessian.md`](nli-829-hessian.md)`:20,338,397` |
| （候选 a2）`Dyadic(m,e)`，m<2^64/2^32 | 单字截断浮点 | `Nat.shiftRight` 定向 | 本文 §4(a2) + pq `dyadic-trunc-probe-w1` 行 |

⇒ 我方**不能笼统写「精确有理比值」**：不同通道表示不同，(a2) 讨论的是把 verify 侧端点
从 bignum 精确有理换成**单字截断浮点 + 定向舍入**这一具体替换。

代价拆解（`t11-222-perfopt2-w1`，2026-12-07，数字见 pq）：主叶 kernel 3.8 s 级里
乘积/膨胀/tag 分派各占可观份额；`dMul`-常量退化真证后主叶 −10.5%、c135 −25.4%；
剩余大头是**精确算术本身**——这不是"再优化一轮 checker"能消掉的量级，而是表示差 +
执行模型差（我方互证：Phase-1 探针 def-chain 指数展开、list-walk 解释器 ≥70× 慢于
packed 单元）`[rev 2026-12-07 per issue#4]`。

## 4. 追平路线（与各自的前提）

### (a1) 复刻 Harrison "已证 IEEE 浮点层" —— NO-GO（维持）
- 内容：在 Lean/Mathlib 里形式化 IEEE 754 浮点语义 + 定向舍入，证明区间运算 sound
  （Harrison 在 HOL Light 的路线的 Lean 版），然后 verify 侧改用浮点区间端点。
- 前提/现状：**Mathlib 目前没有可用的"已证 IEEE 舍入"区间库**；Lean core `Float`
  是 libc FFI——直接拿它当 kernel 判据 = **信任搬运**，属新信任类别，按 AGENTS §2 禁令
  须用户明批，且不建议（等于把 Harrison 的大工程重做一遍再赌实现）。
- 判词：**大工程，非当前收益点**；若立项需 §7.3 级卡片 + 明确它替代哪一段 verify 成本。
- `[rev 2026-12-07 per issue#4]`：本路线**只覆盖 (a1)**；旧文把 (a2) 与它混绑，属误杀。

### (a2) 纯软件小字宽截断浮点 / 单字定点阶梯 —— 独立候选（勿再误杀）
`[rev 2026-12-07 per issue#4]`（新拆分）
- 内容：`Dyadic(m,e)`（m<2^64 或 m<2^32）+ `Nat.shiftRight` 定向舍入；零 FFI、
  纯标准三信任、数百行 soundness 包装定理（如 `mulLo ≤ x*y ≤ mulHi`）。
- **为什么是 Solovyev `float_num` 的对应物**：HOL 正式侧的浮点层恰恰是
  「纯软件截断浮点 + 定向舍入 + 预证 soundness 定理 + 跨步定理缓存」（§2.2），
  零硬件依赖、零新公理；基数是自由参数（HOL 选 200，`FormalVerifier.tex:206-208`），
  我方自然选 base 2（dyadic，舍入 = `shiftRight` 一步）。对应物判断与
  [`nli-hol-upgrade.md`](nli-hol-upgrade.md) §0「把计算留在内核、把证明项做小」一致。
- **与 A1 负结果的区分**：A1 是在 **256-bit bignum** 上多一次中间舍入的变体
  （`nli-campaign.md` machine-closed 节「A1 round 中间量无效；混合证书比两端都慢」），
  对象是 bignum 加舍入；(a2) 是**真正降到 <2^64 单字**以消除 GMP 多 limb/堆分配/gcd
  ——不同对象，A1 负结果不覆盖 (a2)。
- **前置实测门**：E1 微探针 `dyadic-trunc-probe-w1`（pq 在飞行道）：三臂
  B=`TruncDyadic`（m<2^64+shiftRight）/ C=`Fixed256`（Int/2^256 精确）/ D=可选
  `ExactDyadic`；判据 **B ≤ 0.33×C ⇒ GO（建产线 kit）/ 0.33–0.7 ⇒ PARTIAL /
  >0.7 ⇒ NO-GO（(a2) 关闭）**；判词 `DYADIC-TRUNC-GO/PARTIAL/NO-GO`。
  **本路线在探针出数前不立项、不派 Lean 量产车道。**
- 判词：~~UNRESOLVED（等探针）~~ **`NO-GO`（2026-12-07 探针实测，ERRATA 更新）**：
  `dyadic-trunc-probe-w1` 三臂实测——**精确 256-bit 定点（C）比 64-bit 截断二进浮点（B）
  便宜 2.2–3.4×**（B/C = 2.24/2.36/3.41 @30k/100k/300k 步，全超 0.7 阈值；每步价
  B 1.59–2.80 ms vs C 0.69–0.82 ms）。机理：**Lean kernel 每步成本由归约机制
  （whnf 步数/分支/Int 结构体/toNat）主导，字宽不是变量**——精确不截断的 D 臂
  mantissa 涨到 6.5M bit 仍与 B 同价（1.59 vs 1.63 ms/步）。⇒ 「缩小字宽」路线关闭；
  未来浮点/算术优化应指向「减少每步归约步数」。证据：快照
  `~/c17_backup/lane_snapshots/dyadic-trunc-probe-w1/`（BENCH 25 行、ANALYSIS、
  20 定理零 sorryAx、三方数值一致）。process 坑见雷区册 PR-83/84。

### (b) 压薄 kernel 重查的证书（现役）
- 内容：不改数表示，改"kernel 必须重查什么"——RT/CT 共享终端、K 模块常量分派、
  guards、srccompact 行数压缩。
- 实测：W3 端到端 4.36× → perfopt 4.13× → perfopt2 全栈投影 **3.45–3.50×**
  （`t11-222-perfopt2-w1`，2026-12-07）；≤3× 未达且当前方法下无已知 sound 杠杆
  （`dxp` S2 NO-GO：其成本是 kernel 对 `taylorLB`/证书算术的归约，不是 elaboration）。
- 判词：**收益递减但诚实**——剩下的每 0.1× 都要实测证明，不能再凭空估。

### (c) 外部算 + 地面事实准入
- 585 条 `native_decide` 基座即是此思想的历史形态（外部算好、地面事实进 manifest）。
- 按 AGENTS §1/§2：**是信任基座不是违例，但也不许再添**。不作为新路线。

## 5. 与带宽章程（§7.3）的接口

- **结构性差异应记 `STRUCTURAL-DIFF`**，且根因锚定在**执行模型**而不是「浮点 vs 精确」一句话：
  HOL = **OCaml 原生控制流 + LCF 10 规则 + `arith_cache` 跨步定理缓存**（重复子计算 O(1) 命中）；
  Lean = **无 kernel 字节码 VM（lean4 issue #5806）**，`decide +kernel` 在 `Kernel.whnf` 做
  AST/DAG 解释归约、**无跨步缓存**（[`nli-hol-upgrade.md`](nli-hol-upgrade.md) §1.1）。
  我方实测互证：Phase-1 探针 def-chain 指数展开、list-walk 解释器 ≥70× 慢于 packed 单元
  `[rev 2026-12-07 per issue#4]`。可复算下界 = 每叶 op 数 × 每 op 价差；
  **它只豁免自己那一维（D5 计算成本），不豁免叶数/源码/产物**。
- **对照实例**：QITNPEA1 卡（`t11-qitnpea1-covergap-w1`，2026-12-07）——叶数比 1.18–1.23×
  仅次因，D5 OVER-BAND 主因即每叶算术类差（HOL 浮点 ≈1.4–3.1 s vs 我方精确有理最优 9.55–12.4 s）；
  GLF R-a 判死同理（`t11-glfvcvk4-scout-w1`：TM 全重放 28–38×）。
- **推论**：凡"抄 HOL 算法 = 复刻其浮点运算结构"的路线（GLF R-a 类），在我方精确表示下
  天然 OVER-BAND；此时正确动作是**换证书结构（R-b/R-c）或评估 (a2) 表示替换**而不是换数学
  `[rev 2026-12-07 per issue#4]`。

## 6. 证据索引

- 形式侧机制：`reference/flyspeck/formal_ineqs/arith_options.hl:11,13-26`；
  `arith/num_exp_theory.hl:13,16-19`；`arith/float_theory.hl:20,26-29,38-44`；
  `arith/arith_num.hl:73,86,961,984-1010,1126,1201-1208`；`arith/arith_float.hl:254-301,308-365,
  1123-1127,1232-1274,2445-2470,2575-2583,2620-2659`；`arith/arith_cache.hl:14-30,49-56,93-108,
  139-201`；`arith/interval_arith.hl:15,37,41`；`arith/eval_interval.hl:1-16`；
  `verifier/m_verifier_main.hl:1-15,524-592`。
- LCF 内核：`reference/flyspeck/azure/hol-light-nat/fusion.ml:496-598`（10 规则 + 定义机制）。
- 非形式侧：`reference/flyspeck/formal_ineqs/informal/informal_nat.hl:53-55`、
  `informal/informal_float.hl:65,68,103,113-116,118-154,160-168`、`informal/informal_search.hl`
  （控制参数）；`reference/flyspeck/informal_code/interval_code/interval.cc:40,52,88-90,206`。
- 产线规模：`reference/flyspeck/azure/ineqs.txt`（23,237 条）；`azure/main_verifier.hl:16,21`；
  `azure/results/hashes.txt`；`formal_ineqs/docs/FormalVerifier.tex:205-246`（选项文档）。
- 核查记录：快照 `~/c17_backup/lane_snapshots/hol-float-docfix-w1/CHECKS.tsv`（claim/file:line/
  摘句/判定 逐条）、`logs/s1-evidence-*.txt`（原文摘录）。
- 实测锚：[`priority-queue.md`](priority-queue.md) GLF 行（R-a 28–38× / R-b 1.2–1.7×）、
  QITNPEA1 收线行（D5 主因）、`t11-222-perfopt2-w1` 行（3.45–3.50×）、
  `dyadic-trunc-probe-w1` 行（(a2) 实测门）；快照 `ox-shared-terminal-parity-w1`
  （HOL 506 pass+505 glue、3.782 s/叶、pp=6）、`t11-755-shared-scout-w1`、
  `t11-qitnpea1-covergap-w1`、`t11-glfvcvk4-scout-w1`、`t11-222-perfopt2-w1`。
- 相关文档：[`hol-parity-gate.md`](hol-parity-gate.md)、[`nli-hol-upgrade.md`](nli-hol-upgrade.md)、
  [`nli-campaign.md`](nli-campaign.md)、[`nli-829-hessian.md`](nli-829-hessian.md)、
  [`architecture.md`](architecture.md)（信任模型）、[`handoff-2026-12-07.md`](handoff-2026-12-07.md)。

## 7. ERRATA（2026-12-07 per issue #4；被修正的旧表述）

| # | 旧表述（2026-12-07 初版） | 修正 | 依据 |
|---|---|---|---|
| E1 | §1.3「HOL 的运行时浮点每步一次硬件指令」 | 删除。正式侧每步 = LCF 推理规则 + 查预证 base×base 定理表 + `arith_cache` 命中/回填，全程 OCaml 软件算术；0.74–3.78 s/叶量级与 informal C++ ~3,000×、CoqInterval 反快 8–74× 三锚自洽 | `fusion.ml:496-598`、`arith_num.hl:961,1126,1201-1208`、`arith_cache.hl`；`nli-hol-upgrade.md:87` |
| E2 | §1.1/§2.1「浮点被定义成精确的二进有理数（dyadic）（符号×n×2^e/2^min_exp）」 | base-200 截断浮点：±n·200^(e−50)，min_exp=50；可表示集非 dyadic（分母含 5 因子）；「dyadic」只适用我方 base-2 `Dyadic(m,e)` | `arith_options.hl:11,21`、`num_exp_theory.hl:16-19`、`float_theory.hl:28-44`、`FormalVerifier.tex:206-208` |
| E3 | §2.2 把 OCaml `informal/` 侧归入「OCaml/C++ 浮点」（暗示硬件浮点） | `informal/` 是 Big_int/Num 软件浮点；硬件 IEEE double 只在 `informal_code/` C++；原生 float 仅 I/O 边界与控制参数 | `informal_nat.hl:53-55`、`informal_float.hl:65,68,103,113-154`、`interval.cc:40,52,88-90,206` |
| E4 | §2.3 UNRESOLVED「`informal_float.ml` ↔ `FLOAT_*` 逐行桥接未核实」 | 已落定：同签名平行实现 + 两阶段重证 + pp/lo-hi 舍入控制；唯一残项 = `arith_cache` 命中率数字（仓内无 run log/论文统计表） | `m_verifier_main.hl:524-592`、`arith_float.hl:332,1232+`、`informal_float.hl:160-168` |
| E5 | §4(a) 把「Solovyev 式纯软件小字宽截断浮点」与「Harrison IEEE/FFI」绑为同一路线 | 拆 (a1)/(a2)：(a1) NO-GO 维持；(a2) 独立候选，实测门 = `dyadic-trunc-probe-w1`（B≤0.33×C ⇒ GO） | 本文 §4(a1)/(a2)；pq `dyadic-trunc-probe-w1` 行 |
| E6 | 术语：实现文件写作 `float.hl`；定理写作 `\|- float_mul_lo pp x y = z` | 实现文件 = `arith/arith_float.hl`（`float.hl` 不存在于 formal_ineqs）；`float_mul_lo` 是 OCaml 函数（返回 `thm`），产出定理形如 `float_num F n1 e1 * float_num F n2 e2 (<=\|=) float_num F n r` | find 证据；`arith_float.hl:46,1232`、`:1123-1127` |
| E7 | §3 我方数表示笼统写「精确有理（Nat/bignum 比值）」 | 增 per-channel 表示表（checkNLI6 精确有理膨胀 / packed K 词表 / LP `Int`/2^256 定点 / 829 精确 dyadic 链 / (a2) 候选单字截断） | `nli-campaign.md`、`nli-hol-upgrade.md:65`、`nli-829-hessian.md:20,338,397` |
| E8 | §5 STRUCTURAL-DIFF 根因写「浮点 endpoint vs 精确有理」单句 | 根因锚定执行模型：OCaml 原生控制流 + LCF 规则 + `arith_cache` 跨步缓存 vs Lean 无 kernel VM、`Kernel.whnf` 解释归约无跨步缓存（lean4 #5806）；我方 Phase-1 探针互证 | 本文 §5；`nli-hol-upgrade.md:48-58` |
