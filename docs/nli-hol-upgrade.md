# HOL NLI 整体复核与提升（活文档）

> **LIVE** — HOL NLI 复核与提升路线/决策日志；实时数字以 `priority-queue.md` 为准。
>
> **状态**：活文档，2026-11-29 起。**用途**：把“HOL NLI 整体复核 + Lean 复刻/提升”的
> 路线、判词、阶段与决策集中在一处。**实时数字仍以
> [`priority-queue.md`](priority-queue.md) 为唯一出处**；本文件只引用、不另抄一份。
> 与 `priority-queue.md` 冲突时，数字以 pq 为准；路线以本文件为准。
>
> **相关文件**：债表与分诊 [`nli-campaign.md`](nli-campaign.md)；六维带宽与卡片规则
> [`hol-parity-gate.md`](hol-parity-gate.md)；信任基座 [`trust-base.md`](trust-base.md)；
> 入口层 [`README.md`](README.md)。

---

## 0. 一句话结论

**要在 Lean 里复刻 HOL NLI 的数学、算法和覆盖，但不要复刻 HOL 的证明物化方式。**

- HOL `formal_ineqs` 是 LCF：区间算术在 OCaml 内核里算，定理是内存值，**不落 proof object**。
- Lean 是 DTT：每条声明都要物化 proof term、被内核重放、写进 olean。
- wt0 单叶 134.34 s vs HOL 1.84 s/pass = **72.9×**；QITNPEA 312 叶 × 444.11 s ≈ 38.5 h
  vs HOL 1,003.3 s = **138×**（墙钟）。但算术只占 **0.001%**（22,152 次 big-int 乘
  + 7,224 端点加 + 10,560 舍入 ≈ 0.44–1.77 ms）。慢的是 7,782 / 30,171 条逐字面量声明。
- 正确目标：**一个 verified `NLICert` checker + 外部不可信搜索 + 每叶/每 cell 一次
  `decide +kernel`**。这就是 CoqInterval / LeanCert / `bv_decide` 的“小 checker + 大证书”
  架构，也是 LCF“内核计算”在 DTT 里的对应物。

---

## 1. LCF vs DTT：差在“证明是否物化”，不是“算术快慢”

| | LCF（HOL Light） | DTT（Lean 4） |
|---|---|---|
| 定理是什么 | `thm` 抽象类型的**值** | `Prop` 的一个 **proof term** |
| 谁能造 | 10 条原始推理规则 | kernel typecheck 通过的 term |
| 证明脚本 | OCaml 程序，**不落盘** | 每个 `theorem` 是环境里的声明，olean 存 term |
| 证明对象 | **0 B** | 有，可导出/重放 |
| TCB | 10 规则 + 3 公理 + OCaml 运行时 | Lean kernel + 标准三 (+ native 公理) |
| 计算发生在哪 | OCaml 里算，算完返回 `thm` | kernel reduction (`decide`) 或编译执行 (`native_decide`) |
| 第三方检查 | 重跑 OCaml / 信任运行 | kernel 重放 proof term / `#print axioms` |
| 成本瓶颈 | 计算本身 | **proof term 物化 + elaboration + kernel reduction** |

**结论**：73×/137× 不是 DTT 的定律，是“每条算术一条定理”的写法带来的。CoqInterval 的
反射证明项只有两步；`bv_decide` 是 verified LRAT + 一次 native 检查；我们的 checker 是
`decide +kernel` on a Bool。三者都是“把计算留在内核、把证明项做小”。

### 1.1 Lean 没有 Coq 的 kernel VM（issue #5806）

- Coq 的 `vm_compute` 是 kernel 内的字节码 VM：把 term 编译成 bytecode 求值，证明项极小；
  它不是形式化验证过的，但在 Coq 的 TCB 里。
- Lean 只有 `Kernel.whnf`：纯函数式、结构化、按需展开；没有 VM。`native_decide` 编译成 C
  跑，快 ~300×，但每条计算加一条公理；`bv_decide` 是 verified LRAT + native 检查（1 公理）。
- issue #5806 的权衡：更快的 `Kernel.whnf` 可能只有 2–3×；certified compilation to a VM 是
  “too large tasks to tackle right away”。这不是数学差距，是工程差距。
- 对我们的直接后果：`Rat.add/mul/sub/inv` 是 `@[irreducible]` ⇒ ℚ 上 `decide` stuck；
  `Nat.sqrt` 是 WF 递归 ⇒ 内核不展开；`decide`（elaborator）在 DAG 深度 ≳9 撞
  `maxRecDepth`，`decide +kernel` 能过但大项 reduction 吃内存。

---

## 2. 目标架构（四层）

1. **`NLICert` 证书语言**：box（6 个端点）+ 常量（`cQ`/`wQ`）+ DAG（`cst`/`coord`/`add`/
   `sub`/`mul`/`inv`/`sqrt`/`atan`）+ 各通道区间/舍入 + slack。端点用 `Int`/2^256 定点，
   禁 `Rat`/`Dyadic`/`IExpr`/`2^n`/gcd。
2. **`checkNLI : NLICert → Bool` + `checkNLI_sound` 一次证**（标准三）：全计划的核心资产。
   2026-11-29 的 `NLI2.checkNLI2_sound` 已首次闭合（425 行，tags 0–6，wt0 实例）。
3. **外部不可信搜索**：移植 HOL `formal_ineqs`/`bb_arb` 的搜索与 Taylor 系数生成，只产出
   证书；搜索本身不进 Lean。
4. **每债/每 cell 一个证书 + 一次 `decide +kernel`**；cell 级打包（一个模块装 80 pass，
   共享 import 地板）；语义桥复用既有 `Wt0HOL2Kit`/`QitnpeaKit6`/`Wt0RoundKit`。

**LCF 对照**：HOL 的“内核里算” ↔ 我们的“`decide +kernel` 算 checker”；HOL 的“不落 proof
object” ↔ 我们的“每 cell 一个小 proof term”。不是逐行翻译。

---

## 3. 实测基座（2026-11-29）

| 对象 | HOL 原值 | 我方实测/估计 | 结论 |
|---|---|---|---|
| **wt0**（case 13067） | 147.508340 s 整 cell（80 pass/79 glue）⇒ 1.84385 s/pass | 单叶 134.34 s = **72.9×**；oracle 形态 **5.07×**；dMatan P9 **13.5×**；**cheap P3 全叶 10.74×**；**cell0（80/80 pass + 79 glue）D5 9.60×**；`sRoot_f263` PASS；fused **NO-GO** | 单叶已闭；**cell0 1/8 盒**；**pass 79 已无条件**（负支 DEF-FIX）；**R1 已闭**（`wt0_pc3_eq_f263` 全域）；7-cell cover + **w-form t>1** 后 **bank `nliCell3QZECFICwt0_uncond` 无假设、标准三**；**D1 613/520=1.179× PARITY**；**D5 11,341 s vs HOL 1,959.22 s = 5.79×**；主仓 **已落库 `dfa7d044`**（`nliCell3QZECFICwt0` 真证；SORRIED **46**）；4.36 传输失败 |
| **wt1**（已闭 `4bcbd7ad`） | 2,135.001 s（1,543.027 + 591.974） | 落库 L1 **13,445.6 s = 6.30×**；cell checker 侦查 D5 2.29×；**1 箱 4.36 pilot NO-GO：33.3 s vs 28.98 闸（比值 0.694 vs 0.476），且必需 `maxRecDepth 2e6`/`maxHeartbeats 32e6`** | 已闭；cell 形态在默认深度下不可收；4.36 迁移 46/46 GO |
| **QITNPEA**（case 13031） | 1,003.303690 s（309 pass/308 glue） | 312 叶 × 444.11 s = 38.5 h = **138× 墙 / 1,031× CPU**；order-2 SAFE-CSE 312/309 = **1.01× 叶数** | 叶数不是问题，per-leaf 是；centered 1 叶 **NO-GO**（root R3 仍 72.7，>预算 2,156×）；**73 叶候选，内容 0.877×**；card v2 D5 **33.5–121.2× HOL** ⇒ **OVER-BAND，已暂停** |
| **WKGUESB** | 234 叶 = 256.8 CPU·h | ~100,000 叶 = **427×**；总 4.07×；单叶便宜 ~100–130× | 叶数是病；3–6 阶 **NO-GO**（k≈0.45，guard/divisor 几何） |
| **跨 prover** | HOL NLI 自报 ~3,000× informal C++ | CoqInterval 比 HOL `verify_ineq` 快 **8–74×**，证明项 2 步 | 架构（反射 + VM）决定成本，不是 prover 家族 |
| **成本模型** | — | **1.14 M instr/源字节 ±10%**；import 地板 **3.40–3.62 s/模块**；3 模块/叶“清零也过不了 3.7 s” | 逐字面量路线无救；cell 级 + checker 是唯一路 |

> 数字出处：pq §8 2026-11-29 各条；快照 `wt0-emitter-v2-w1`、`wt0-cost-recon-w1`、
> `nli-numeric-landscape-w1`、`wt0-jet-checker-w1`、`wt0-jet-box-w1`、
> `wt0-generic-sound-w1`、`wt0-generic-literal-w1`、`qitnpea-centered-card-w1`、
> `qitnpea-r3cert-probe`、`qitnpea-delta-bernstein-w1`、`nli-hotaylor-recon-w1`。

---

## 4. 阶段计划

| 阶段 | 内容 | Gate | 状态（2026-11-29） |
|---|---|---|---|
| **P0** | wt0 单叶：strict HOL 二阶 + SAFE-CSE；QITNPEA centered 卡 + R3 探针；D5 cell 口径 | wt0 单叶 PASS 标准三；QITNPEA 1 叶是否可认证 | wt0 单叶 PASS；QITNPEA 1 叶 **NO-GO**（root R3 72.7），**73 叶 / 0.877×** 候选；D5 cell 待批 |
| **P1** | 通用 `NLICert` + `checkNLI_sound`；wt0 实例；literal-cert + `f263` 对齐 | 通用 soundness ≤450 行/3 轮；实例 ≤3× HOL（2026-11-29 新带；wt0 5× 已明批，**仅 oracle 形态**） | `checkNLI2_sound` **闭合 425 行标准三**；oracle 形态 net 9.35 s = **5.07×**（不能关债）；**dMatan 无条件形态 13.5×（OVER-BAND）**；literal/fused **NO-GO**；**`sRoot_f263` PASS**；**cell pilot 4.30×（oracle 形态，3/80）**；**通用 `CellSound.checkCell_sound` 4.36 标准三（快照）**；4.36 wt0 leaf wrapper **UNRESOLVED** |
| **P2** | cell 级打包 + 证书生成：wt0 80-pass cell；QITNPEA 73 叶（30 需 affine）；cell D5 | cell D5 ≤2×；证书内容 ≤1.0× 基线 | 未开始；依赖 P1 与 D5 cell 批准 |
| **P3** | 47 债分族，逐 cell 复用 checker；每 cell 一张 PARITY CARD | 每族先 1 cell pilot | 未开始；**census 2026-11-29：42/47 是 6D ⇒ 6D jet lift 是结构性先决**；WKGUESB 最后（guard/divisor） |
| **P4** | 逐条替换 `sorry`；bank/Assembly 接线 | SORRIED 47→0；根面仍 589；零新 native | 未开始 |

**P1 的两条 vertical slice**：
- **wt0**：归纳不变量替代 264 个 `JetEq` 已做到（net 9.35 s = 5.07× HOL）。**3× 新带
  （5.53 s）首次高于结构地板 5.1 s**，但当前仍 1.69× over；fused 估计 ~7 s 不够，
  需更强单读或换表示；待用户批。
- **QITNPEA**：证明 centered 模型的**可认证** R3 是否守住 5.60× 预算；当前 1 叶死
  （root R3 72.7 = 预算 2,156×），**73 叶 / 0.877×** 候选；≤30 叶需 affine/centred
  跨 summand 表示（通道需再紧 3.6×）。

---

## 5. Low-hanging improvements（按实测杠杆排序）

1. **Centered order-2 + order-3 R3**（QITNPEA）：当前 bound 的 Hessian 通道比真 Hessian 宽 107–192×，
   6,552/6,552 区间跨零；根盒 order 2 过，312→1（模型层）。DAG-certifiable R3 根盒从
   **+∞ 修到 72.7**（natural operation ranges + exact poly nodes），实测 **73 叶 /
   内容 0.877×**；1 叶仍死（R3 是预算的 2,156×）；≤30 叶需 affine/centred 跨 summand
   表示（3.6× 收紧，point-value floor 可到 4 叶）。
2. **Int 定点 checker**：10 节点净 0.04–0.07 s；264 节点数据路径 0.4 s；把 `Rat`/`Dyadic`/
   `IExpr` 全部踢出内核路径。
3. **Cell 级打包**：import 地板 3.40–3.62 s/模块；3 模块/叶死了，cell 只付一次。
4. **证书压缩**：5–10 KB/叶（264 节点），而不是 3.58 MB/叶。
5. **一个 checker 覆盖所有债**：边际成本从“几千 CPU·h/债”变成“证书 + 一次 `decide`”。
6. **复用既有 kit**：`Wt0RoundKit`、`Wt0HOL2Kit`、`QitnpeaKit6`、`NLICert`。
7. **命名 side facts**：wt0 sqrt 节点 15.3 G → 2.86 G（inline `(by decide)` 重复 5× 是根因）。
8. **`decide +kernel` 而非 plain `decide`**：≥43 节点 plain `decide` 撞 elaborator 深度。
9. **`dMatan`**：**已做**（tag 8，6 节点无条件，约 500 行）；代价 **2.2 s/node**
   ⇒ 单叶 13.5×。剩余杠杆 = 降阶+余项 / endpoint-monotone hull（待探针）。
10. **`f263` nf-alignment**：通用论证的是 `(sRoot …).f`，与 `f263` 同函数但非 `rfl`；
    2026-11-29 定位到 `idxGetG` 的 `prev.length - 1 - i`（`Nat.sub` 非尾，
    128 元累加器撞默认 `maxRecDepth`），修法 = `idxAt` + 字面位置 + fold invariant
    （不动陈述/不提限，待批 lane）。

---

## 6. 明确不做

- 逐 pass 字面量证明（wt0/QITNPEA 已证明 73×/137×）；
- Taylor 3–6 阶（两对象 0× 叶数、3–33× 成本）；
- `native_decide`/新公理；
- 用提高阶数追 WKGUESB 的 74×（那是 guard/divisor 几何）；
- 没有通用 `checkNLI_sound` 就承诺 47 债全量；
- 没有 D5 cell 口径批准就发 80-pass 量产地车道；
- 把“1 张整盒证书”写成“1/309 = 309× 收益”（D1 单位不可比）。

---

## 7. 风险与未决

| # | 风险 | 状态 |
|---|---|---|
| R1 | 通用 `checkNLI_sound` 是否可维护/扩展（目前 425 行，tags 0–6；atan/matan 未覆盖） | 已闭合 wt0 op 集；扩展是下一阶段 |
| R2 | wt0 oracle 5.07×（已批但**不能关债**）；dMatan P9 13.5×；cheap P3 全叶 **10.74×**；cell0 9.60×（80/80）；pass 79 无条件；R1 全域标准三；7-cell cover + w-form t>1 ⇒ **bank 无假设、标准三**；AuditW **1,247 行、0 sorryAx**；**D1 613/520=1.179× PARITY**；**D5 5.79×**（优于已批 11.8×） | **已落库 `dfa7d044`**（`nliCell3QZECFICwt0` 真证；SORRIED 46）；w-minus 0<t≤1 可到 523/520（后续） |
| R3 | `f263` 对齐 **PASS**（`sRoot_f263`/`wt0_leaf_f263` 标准三）；ERRATA：根因是 `List.length`，不是 `Nat.sub`；`idxAt` 修复 | 已闭；cell 级复用待 pilot |
| R4 | QITNPEA 1 叶 NO-GO（root R3 72.7 = 预算 2,156×）；DELTA 轮把 106 叶/1.27× 修到 **73 叶/0.877×**；≤30 叶需 affine（3.6×），未测 | **用户 2026-11-29 裁决：记录并暂停**；card v2 零 Lean 仅记录，不投量产 |
| R5 | D5 cell 级口径未获用户批准；80-pass 车道不能发 | 待决 |
| R6 | R1 checker 不含 79 glue（wt0 cell 的另一半） | 未立卡 |
| R7 | 6 个 matan 节点**已全部无条件**（tag 8 `dMatan`，`MatanOracle` 删除；标准三）；P9 **2.13 s/node**，cheap P3 **1.59 s/node**（−25%）；残余是 `hComp matan` Hessian 形状（PBq 520-bit、10 roundQI/node）的实测下界 | 已闭；bracket 路线到顶，再降需换表示 |
| R8 | WKGUESB ≥4× 且非阶数可达；guard/divisor 几何是另一个研究题 | 暂停 |
| R9 | **checker 只有 3D**（`Fin 3`，10 通道），而 47 债里 **42 条是 6D**（RQWUDDU 落库后 46 债 / 41 条 6D）；零新 tag 可做的下一批 = 空（除 wt0）。6D jet lift（28 通道）是结构性先决；tag 并集仅 0–8 + `matan_arm` 字段 + `dih`/变换 + 1 `ite` | **Steps 1–3 完成 2026-11-29：`NLI6.checkNLI6_sound` 标准三；small 6D decide 默认限额；3D olean byte-identical。Step 4（2026-11-29）PASS：`matanSJetN`/`checkCell6_sound` 标准三；6D 首叶 15.81 s/134 G；73 s [EST] 不成立（合成类）；264 一次性 decide 撞默认 `maxRecDepth` ⇒ Step 5 分段 fold。**Step 5（2026-11-30 `6d-segmented-fold-w1`）PARTIAL + 表征修正：fold 默认限额全 decide（`p7_fold_take` take 240，编排者 13.35 s）；真墙 = jet 数据 force（预算 ≈60 mul 链积 / ≈11 sum 加法）；`SegKit`/`SegChain` soundness 标准三；95-mul 链 + 3 link 过（`ChainCheck264` 40.07 s/9.41 GB，六链 `[propext]`）；open = `qi_inv`/`dVB` 逐 op，需表示层 DEF-FIX（tag-7 literal / 无除法 / balanced terminal）；依赖未落库 Step-4 集，现状不可落库**。RQWUDDU（2026-11-29 `6d-rqwuddu-w1`）NO-GO：dih 半边 900–1200 行；eta 半件标准三；bank 真/无需 SF。**T2 `nli-dih-t2-w1`（2026-11-29）：`rqwudduClosed : bank_RQWUDDU` 标准三、零 sorryAx；kit ≈1,519 行。4.32 port 落库 2026-11-30 `d579b5ea`：delta 1 import；`nliRestRQWUDDU`/`rqwudduClosed` 标准三；根面 589；SORRIED 48→47**；TXQTPVC：`txqtpvc-6d-w1` mirror kit 638 行 + `gamma23-solidangle-w1` kit 816 行均标准三；**ERRATA** `txqtpvcPocket` 无条件 Prop 为假（修正叶带 `1.946≤dih≤2.089`）；HOL 无 T5/G1-G2 terminal，独立逐 dih 包络 NO-GO，剩余路线 = 一元四次极值 |
| R10 | **4.36 上 wt0 leaf wrapper 已解决**：proof-only 4 hunks（`dsimp only [ctx0]` ×2 + `@checkNLI2_sound …`）；4.36 全文件 22.94 s / 274.3 G / 标准三。**消费方注意**：常量在默认深度下不可直接当项用，需 `@…` 重推或用 `hcheck0`/`hstep0` | 已闭；无需回退 4.32 |
| R11 | **wt1 cell 1 箱 pilot NO-GO**：33.3 s vs 28.98（比值 0.694 vs 0.476）。**提限不是 Dlt 驱动**：真数据 `chk` 需 5000、全文件 8000；2e6 是 ~250× 余量；Dlt 数据化不会去掉提限（只可能省成本） | 暂不续投；重启需先解决真实数据+DC 的深度/成本 |

---

## 8. 决策与状态日志（新 → 旧；只追加，不改写）

- **2026-11-30**：`gamma23-solidangle-w1` 收线 **kit GO + ERRATA + 方法级
  NO-GO**。交付 816 行/34 声明（`Atn2Kit` 315 / `Cell3` 283 / `Pocket` 218），
  标准三、零 sorryAx；编排者独立复编 3/3。**ERRATA**：`txqtpvc-6d-w1` 的
  `txqtpvcPocket`（无条件 γ23>0.0171）**为假**——有理反例
  `y=(2.60,2.40,2.38,2.79,2.40,2.39)` 给 γ23=0.012284 <0.0171（dih 出窗；
  bank 由 disj4/5/6 成立）；修正叶 `pocketG23` 带 `1.946≤dih≤2.089`（真但薄，
  min 0.0306、margin 0.0135，采样未证）。HOL 考古：`reference/flyspeck/` 无
  T5/G1-G2 solid-angle terminal，TXQTPVC 是 Merge_ineq bank 条目；独立逐 dih
  包络 NO-GO（整盒 −4.18 vs +0.0171；512 cell −0.895）；剩余路线 = 每槽
  `R=−Δ4/√(4x1D6)` 的 2/3 变量单调性 ⇒ 一元四次极值。`nliRestTXQTPVC`
  仍 sorry，SORRIED 46。

- **2026-11-30**：`wt0-land-432-w1` 收线 **GO 并落库 `dfa7d044`**——wt0 bank
  4.32 关债。57 模块 → `Kepler/Text/TaylorSecond/Wt0W/`（除 import 外逐字节
  等于源；namespace/FQN 不变）；`Nli.lean:140` `nliCell3QZECFICwt0 :=
  Wt0Sib7.nliCell3QZECFICwt0_uncond`（陈述逐字不变）。编排者 gate（olecan
  复用 + 独立重编 `BankWt0W`/`Nli`/`Assembly`/`Final`）：落地声明与
  `nliRestRQWUDDU` 均标准三；36/36 audit 标准三、0 sorryAx；根面与基线
  **sha256 逐字节相同**（589 = 585 + 标准三 + sorryAx）；`:= sorry` 53→52
  （`theorem` 51→50）。**SORRIED 47→46（45 nli* + hLP）**；`nliCell3*` 全闭。
  olean 回灌 `.lake-432`（0 symlink）。未 push。

- **2026-11-30**：`txqtpvc-6d-w1` 收线 **BLOCKED**（债务未闭；Phase-1 mirror kit
  GO）。bank 数值真（20k random + 65,536 grid + 64 corners，0 全六假），但存在
  **pocket**（`y1∈[2.477,2.544]`、`y4∈[2.80,2.828]`、`y2..y6∈[2,≈2.33]`）：
  disjuncts 2–6 全假，仅 `gamma23Full8X (h0cut y1) > 0.0171` 真（γ23≈0.059，
  margin +0.042）⇒ 任何证明必须证 γ23 下界 = **T5/G1-G2 级 solid-angle
  terminal**（不存在，估 800–1200 行）；dih 失败区是弯曲 5-D 带，非 y4 slab。
  交付 4 模块 638 行（`Mirror`/`Eta134`/`Demo`/`Gate`），编排者独立复编 4/4
  rc=0、0 error、0 sorryAx、标准三；`txqtpvcPocket` 作为显式 Prop 留下。
  `nliRestTXQTPVC` 仍 sorry，SORRIED 47 不变。

- **2026-11-30**：`rqwuddu-432-port-w1` 收线 **GO 并落库 `d579b5ea`**——RQWUDDU
  4.32 关债。4 模块 1,519 行（`DihT2.Kit`/`RqwudduVerts`/`Rqwuddu/EtaBranch`/
  `Rqwuddu/Close`）从 4.36 快照 port；**delta = 1 行 import**
  （`PackingAuto21.Part01`→4.32 monolith），余 byte-identical。`Nli.lean:1581`
  `nliRestRQWUDDU := rqwudduClosed`（陈述不变），`:= sorry` 54→53。
  编排者独立落库闸（4.32.2 islands）：5 编译全 rc=0/0 error/0 sorryAx；
  `nliRestRQWUDDU` 与 `rqwudduClosed` 均 `[propext, Classical.choice, Quot.sound]`；
  `Assembly`/`Final` 岛 rc=0；根面 **589 = 585 native + 标准三 + sorryAx**。
  **SORRIED 48→47（46 nli* + hLP）**。闸脚本缺 `mkdir -p` 两个新模块目录，
  首跑写 olean 失败（非证明问题）；补建后 `LAND_GATE=PASS`。未 push。

- **2026-11-30**：`wt0-wform-w1` 收线 **DONE**——wt0 bank **无假设**。
  tag-8 值通道 w-form `t>1`（`atan(q)=π/4+atan((q−1)/(q+1))`，sqrt 数据走
  **payload `p1=ql,p2=qh`**）；cell2/4/5/6/7 重发射 60/64/84/40/160 pass；
  `nliCell3QZECFICwt0_uncond : bank_QZECFICwt0` 标准三、零 sorryAx；
  AuditW **1,247 行/0 sorryAx**；cell0/1/3 源 byte-identical 并全量重建。
  **D1 613/520 = 1.179× ⇒ PARITY**（ERRATA：章程 526 漏算修复叶；
  w-minus 0<t≤1 可到 523/520=1.006×）；**D5 11,341 s vs HOL 1,959.22 s =
  5.79×**（OVER-BAND vs 3×，优于 wt0 已批 11.8×）。主仓仍 sorry，SORRIED 48；
  待 4.32 landing（wt0 资产 → `NliBanks18`/`Nli.lean`）。

- **2026-11-30**：`nli-cone-436-migrate-w1` 收线 **PARTIAL**——**声明级 GO，
  文件级 NO-GO（scoped）**。`Kepler.Assembly.nliRestRQWUDDU` 在 4.36 打印
  **标准三、0 sorryAx**（gate 3.72 s/5.85 GB；78 模块最小闭包 2,505 s 从源重建）；
  真实 `Nli.lean` 只差 **4 个 direct imports**（Graphs 96 / TaylorSecond 233 /
  TskXLLIPLS 5,934 / CQITNPEA 1）⇒ 6,265 模块 / 1.36M 行 / ≈55–60 CPU·h；
  `MIGRATION_MAP.md` 9,163 行。**Gamma4VolY 4.36 proof-only 修**（6 处
  `le_div_iff₀`，19 行；六条 `g4dDVolY*_ge` 标准三，编排者 probe 独立验证）。
  4.32 根面 `nliRestRQWUDDU` 仍 `sorry`，SORRIED 48 不变。

- **2026-11-29**：`wt0-cells7-r1-w1` 收线 **PARTIAL**。**R1 已闭**：
  `wt0_pc3_eq_f263` 全域 `y4,y5,y6>0` 标准三；7-cell `cover8`/`hrest_cells7`/
  `nliCell3QZECFICwt0_cells7` 标准三，bank 只余 **5 个 cell root**
  （cell2/4/5/6/7），`hrest`/`hbridge` 已消；cell1（66/65）、cell3（59/58）
  kernel 真件；`AuditCells7` **258/258 标准三、0 sorryAx**。cell2/4/5/6/7 在
  shipped tag-8 `dMatan` 下不可认证（DP matan 实参 **2.0–2.7**，`dP3` 点态误差
  **0.1–1.5**；三轴各分裂一次仍 −1.59e−2 ⇒ 细分无解）⇒ 需 **w-form t>1
  DEF-FIX**（`atan(q)=π/4+atan((q−1)/(q+1))` + 有理 sqrt 数据）；零 Lean 模型
  失败叶 3/2/1/1/24、cell7 77→160、全 cover **526/520 = 1.012×**。待批；主仓零改动。

- **2026-11-29**：`nli-dih-t2-w1` 收线 **GO**——`rqwudduClosed : bank_RQWUDDU`
  标准三、零 sorryAx。T2 kit `Kit`/`RqwudduVerts`/`Close`/`EtaBranch` ≈1,519 行；
  `Δ4` 截 0 + `T0 ≥ tan c` 参数化，角盒降为 **1 cell/32 顶点**；6d cover 的
  `(2.725,2.726)` 缺口已补（角盒 2.726，`EtaBranch` 零修改复用）。6 条 dih-only
  里只有 RQWUDDU 由裸 dih 支闭；PEMKWU/TEWNSCJ/v2400 需 gamma23/rad2X；TXQTPVC
  下一（c>π/2 mirror）。patch `git apply --check` PASS 但**未落库**：`Nli.lean`
  4.36 Assembly 门未过（`Gamma4Feed` 等缺），主仓仍 `sorry`，SORRIED 48 不变。

- **2026-11-29**：`wt0-matan-neg-w1` 收线 **DONE**——pass 79 无条件，cell0 **80/80**。
  定义级 DEF-FIX：tag-8 `dMatan` 三支（正支 byte-identical；负/跨零支 order-9 artanh
  `[1+s/3+…+s⁴/9, …+s⁵/(1−s)]`，**无 sqrt、无新 tag/字段**）；`dMatanOK` 改
  `-1<lo` 两端。`Wt0MatanNegSound` 390 行 9 定理全标准三；`C16check_true` 15.46 s
  `[propext, Quot.sound]`、`P79ncheck_true` 15.36 s（shipped cert 文本未改）。
  `Cell0Passes4` 的 P79 变 `P79hcheck := by decide +kernel`；`cell0_root`/`cell0_hcell0`
  无条件；bank 去 `h79`（R1/R2 保留）；Audit80 **163 声明标准三、0 sorryAx**。
  源码 diff：passes 0–78 **229,864 字符** + P79 cert **11,089 字符** byte-identical；
  pass 模块 **1,333.98 s**（+1.5%）、D5 **9.60×**。`maxHeartbeats 4e6` 已披露。
  剩余：7 sibling cells（440 pass + 433 glue）+ R1；wt0 债未闭。

- **2026-11-29**：`6d-rqwuddu-w1` 收线 **NO-GO**（450 行止损内无法关债）。
  Phase 0：`dihY` 只在终端 `> 0.76`；`dihYAt` value-only 可用，但 `deltaI` 在必需格
  `[-1530.6, 3194.2]` 丢 Δ 符号（宽 0.05 起 guard=false，~3.8 万格）；两个 η 支纯有理，
  已落 `etaY_sq_gt_two_of_cell`（标准三）；5 格 cover（3 格 A-box 有 2 顶点 A<0）；
  **bank 真、无需 SF**（真域 `2·hminus=2.463508844`，minimax **+1.965703e−3** 与
  campaign §9.4④ 逐位同）。卡点：dih 半边需 `c²=tan²(0.76)` 多项式栈 **900–1200 行**
  （2–3× 止损）+ `Interval.Sqrt`/NliBanks6/8/Qitnpea 车道池重建；`nliRestRQWUDDU`
  仍 `sorry`。建议 park 或专项 `rqwuddu-P-w1`；**不要**再派区间引擎车道。

- **2026-11-29**：`nli-6d-step4-w1` 收线 **PASS**。`matanSJetN`/`checkCell6_sound`
  等全标准三、零 sorryAx；6D 首叶（229 节点/6 matan）**15.81 s / 134.0 G / 8.27 GB**
  （编排者复编 15.79 s / 133.6 G），decide 95.9 G / 12.6 s；matan 4.4–4.8 G、
  terminal 0.08 G。**264 外推 141 G ≈19 s decide / ≈22 s wall**（lane 12.5/16 s、
  0.11 s/mul 与日志不自洽，ERRATA）⇒ **73 s [EST] 不成立（合成类）**；
  真实 wt0-class 叶仍 open。**264 一次性 decide 撞默认 `maxRecDepth`**（229 过、
  249/264 挂，7–8 s abort）⇒ Step 5 = 分段 fold + 真实债 RQWUDDU（104/1）。

- **2026-11-29**：`wt0-pass79-fix-w1` 收线 **BLOCKED**——所要求的细分不存在。
  顶角 `x=(hi,hi,hi)` 处 matan child 真值为负（node 67 `−8.191444713e−4`、
  node 205 `−4.539610125e−2`，精确分数）；`dMatanOK` 要求 `0<A.v.lo` 且
  `0<(dVB A).lo`，`dVB` 是子盒可靠包络 ⇒ 任何含角点的闭子盒必 `dVB.lo<0`，
  与切分无关。k≤10 收缩六节点全拒、root slack 恒正；kernel 三探针
  `C16check_false`/`L16check_true`/`P79orig_check_false` 均标准三；模型逐字
  复现 pass-0 slack `3.815766639793401367e−3`。0 子盒、`h79` 全部保留、D5 增量 0。
  **下一步**：负支 matan DEF-FIX（4.36 Text `W1DC_15867_LRRRR_zero_0.lean:29-43`
  先例），待用户裁决；不得再发细分 P79 车道。

- **2026-11-29**：`wt0-cell-80-w1` 收线：**79/80 pass + 79/79 glue**，cell0
  **D5 9.62×**（1,419.44 s / 147.508）；163 声明全标准三、零 sorryAx。
  **pass 79（RRRR 深角盒）kernel 拒绝**：`dMatanOK` 6 节点全拒（加宽值盒负端点），
  盒比深层叶宽 4–16×；python 模型 80/80 过 ⇒ 证书表示极限，非数学假命题；
  以显式 `hcheck` 假设交付。**bank** `nliCell3QZECFICwt0_of_cell0` 标准三，但绑
  3 个假设：R1 `pc3 = f263![y²]`、R2 cell0 外 7/8 盒、R3 更紧 `2hminus` 界。
  **4.36 传输结构性失败**：`sRoot_f263` 6 种消费形式全撞 maxRecDepth ⇒ cell
  生产回退 4.32。D3 3.62×、D4 30.2 MB。

- **2026-11-29**：`nli-6d-lift-w1` 收线：**Steps 1–3 PASS**。
  `Kepler.Text.TaylorSecond.NLI6.checkNLI6_sound` = 标准三、零 sorryAx；A′ 的
  full-matrix `e`/`eL`/`List.finRange` fold 只在 n=6 实例化；`Steps` 448 行、
  **零 `fin_cases`**（3D 27 处）；`TaylorN` 用默认 heartbeats（3D 的 4e6 不需要）。
  小型 6D decide 在默认限额下通过（正/负控），Δ 0.08–0.20 s / 1.14 G instr /
  +41 MB（≈0.19 G instr per 28-channel node）；Probe 3.85 s / 44.08 G / 5.93 GB。
  3D 路径不变：池 olean `GenericSound`/`Wt0InstanceND`/`Wt0Check` 逐字节同基线。
  **Step 4（2026-11-29）PASS**：`matanSJetN`/`checkCell6_sound` 标准三；6D 首叶
  229 节点 **15.81 s / 134 G / 8.27 GB**；matan 4.4–4.8 G、terminal 0.08 G；
  264 外推 **≈19 s decide / ≈22 s wall** ⇒ **73 s [EST] 不成立（合成类；真实债叶 open）**；
  264 一次性 decide 撞默认 `maxRecDepth`（229 过）⇒ Step 5 = 分段 fold + RQWUDDU。

- **2026-11-29**：`nli-436-depth-fix-w1` 收线：**4.36 maxRecDepth 已解决，无需回退**。
  最小复现需要深度 1140–1145（默认 1000）；proof-only 4 hunks：`hstep0` 两处
  `simp only [sStep0]` 后加 `dsimp only [ctx0]`，最终定理改
  `@checkNLI2_sound pre0 wt0Cert ctx0 sStep0 hstep0 hcheck0`。4.36 全文件 22.94 s /
  274.3 G / 标准三（编排者独立复编）。消费方：常量不可默认深度直接当项用，用
  `@…` 重推或 `hcheck0`/`hstep0`。**wt1 pilot 提限不是 Dlt 驱动**：真数据 `chk`
  需 5000、全文件 8000；2e6 是 ~250× 余量，Dlt 数据化不会去掉提限。
  `DCMatan:714–718` 的 `try push_cast`/`try ring` 必要且充分，patch 可 apply。

- **2026-11-29**：`wt0-cheap-432-w1` 收线：**PASS**。4.32 无条件全叶
  `wt0_leaf_e2e` 标准三、零 sorryAx；**D5 均值 10.74×**（10.10–11.57×；编排者独立
  22.34 s → 10.17×），优于接受的 11.8×；instr 279.2 G（−12.9%）。`Wt0Instance`
  853 行在 4.32 原样编译——**4.36 maxRecDepth 阻塞在 4.32 不存在**。slack
  3.8158e−3 复现；`hcheck0` 通过。唯一 4.32 差异 = `dB1_le_hi` 用已落库
  `nb11_arctan_le_self`（标准三）。未做 80 pass/glue/bank。

- **2026-11-29**：`nli-6d-step0-w1` 收线：**A′ = GO**。P4 原失败是探针 RHS 算错
  （`roundQI` 存 `2*2^256`），修正后 full-matrix `e : Fin n → Fin n → QI` 在 n=6
  下 4 例默认限额闭合（3.24 s / 38.1 G）；P1/P2/P3/P5 PASS；`∑` on `QR` 不可陈述
  （缺 `AddCommMonoid`）⇒ 用 `List.finRange` fold。**6D 数据节点 1.6/2.5 ms**
  （3D 对照 1.2/3.7，测量精度内不可分）⇒ 预研的 **73 s/叶 [EST] NOT CONFIRMED**
  （算术项高估 70–115×）；叶级成本由 matan+terminal 主导，Step 4 必须实测。
  Clone B 也过但不必退。下一步 Steps 1–3 待批。

- **2026-11-29 用户裁决**：**接受 wt0 全叶 ≈11.8×**（cheap P3；OVER-BAND 例外，仅
  wt0，3× 带不变）。发 `wt0-cheap-432-w1`（4.32 回退授权）：P3 移植、全叶无假设、
  对齐、标准三、实测 D5；本轮只做单叶，80 pass + glue 另批。

- **2026-11-29**：`wt0-matan-cheap-w1` 收线：Phase 0 GO（可宽 ≥27% 值尺度；slack 线性；
  ideal floor 6.714e−3 ⇒ 2.2 s/node 不是精度买的）；Phase 1 **P3 hull（order-3/5）+
  first/second 常数**，root slack **3.8158e−3（81.1%）**、`hcheck0=true`、标准三；
  全常数 value 变体 **−1.559e−2 FAIL**（value 必须 P3 hull）。成本 12.77→**9.53 s**
  （2.13→**1.59 s/node**），`Wt0Check` 23.32→20.08 s。**闸 FAIL**；残余是 Hessian
  形状的实测下界（PBq 520-bit、10 roundQI/node）。**ERRATA**：8.96× 是 decide 模块
  口径；全叶投影 **≈11.8×**（旧 13.5×，−13%）。再降需 scalar-curvature 表示。

- **2026-11-29**：`nli-6d-lift-recon-w1` 收线：推荐 **A′** —— generic `Jet (n)` 写法
  （`g : Fin n → QI`，full `e : Fin n → Fin n → QI`，`JetEq` 去掉 `h : j ≤ i`），
  只在 `n=6` 实例化，3D `JetD`/wt0 路径 byte-identical。**1,150–1,300** 新写行 +
  666 rename + 150 probe（clone 1,912–2,200）；审计 325 decls/4,256 L（FREE 235、
  BINDER 21、INDEX 60、STRUCT 9）。成本：`f_arith=3.05`、`f_matan=1.94`、聚合 2.55
  ⇒ census ×2.5 数值对、理由错；6D wt0-class 叶 **≈73 s [EST]**；42 债 5,338 h，
  WKGUESB 4,898 h ⇒ **其余 41 条 440 h**。Step 0 `P1–P6` 已写未编（229 行），
  P4 失败则退 clone B。风险：`Fin n`/`Finset` 归约、4.36 maxRecDepth 墙（更重，
  PAUSE 不提限）、oleans 50–80 GB、RSS 8–12 GB ⇒ ≤2 并发。**ERRATA**：checker
  资产只在快照/pool，主仓 git 无 `Wt0JetKit.lean`/`GenericSound.lean`。

- **2026-11-29**：`wt1-cell-pilot-436-w1` 收线：**NO-GO**。`t_box` 32.84/33.77 s
  （闸 28.982）、同日 L1 47.35 s ⇒ 比值 0.694/0.713（闸 0.476）；且 `maxRecDepth
  2e6`/`maxHeartbeats 32e6` 是**必需**的（删后 `s_pos` 与 `chk` decide 都失败）⇒
  本形态在默认深度下不可收。可复用资产：**46/46 闭包模块 4.36 island 全 RC=0**
  （≈700 s，最重 `NliBanks20` 169.2 s），1 处 proof-only 修 `DCMatan.lean:714-718`
  （`convert…; push_cast; ring` → `try push_cast; try ring`）；`Top_pos` 等标准三、
  零 sorryAx。归因：fold DC 物化 ≈18 s、soundness+terminal+桥 5.4 s、对齐 3.3 s；
  per-box 地板 29.89 s。若重启：Dlt 角数据化 → Pt value-only → 对齐 shape-level →
  字面量 `norm_num`。wt1 债已闭（L1 6.30×），本条只影响 cell 成本，暂不续投。

- **2026-11-29**：`nli-checkcell-generic-w1` 收线：**通用 cell 层落快照**。
  `CellSound.checkCell_sound` 对 `β/E` 全泛型、标准三；`NLI2.checkCellN_sound`
  用未改陈述的 `checkNLI2_sound` 逐箱组合。4.36 共享池 `/tmp/nli436-base/pool`
  （138 oleans，manifest 全验，`READY`）。打包实测：真实 wt0 264 节点 **24.03 s /
  251 G / 7.0 GB** per decide；3 箱同 cert 23.84 s（term sharing）；fold-only
  11.5 s、`dSlackOk` +13 s；合成 1,200 节点/6 matan 6.64 s。**4.36 blocker**：
  `wt0_generic_pass` 最终应用撞 elaboration `maxRecDepth`（`hcheck0`/`hstep0` 绿；
  禁 set_option）⇒ 消费方用 `Wt0Check.hcheck0` + `Wt0InstanceND.hstep0`。

- **2026-11-29**：`nli-checker-census-w1` 收线：47 债 **42 条是 6D**，而 `checkNLI2` 是
  `Fin 3 → ℝ`（10 通道）⇒ **零新 tag 可做的下一批 = 空（除 wt0）**；先决条件是
  **6D jet lift（28 通道）**。tag 并集只有 0–8 + 1 个 `matan_arm` 字段（12 ids）+
  `dih`（或 wt1 变换）+ 1 `ite`。`matan` **2.22 s/26.8 G 每节点 [实测]**，主导 41/42 条；
  42 条总 `[EST]` 2,084 h（3D）/5,210 h（6D），**WKGUESB 独占 1,912 h** ⇒ 其余 41 条
  ≈172/430 h。Cheapest-5 在 6D lift 后 0.01–0.55 h。Schema v0 round-trip wt0 264/264、
  wt1 152/152；缺口 G1–G11。

- **2026-11-29**：`wt0-dmatan-w1` 收线：**PASS（技术）/ OVER-BAND（代价）**。tag 8
  `dMatan` 使 6 个 matan 节点全部无条件（`MatanOracle` 删除），`checkNLI2` 系 9 条
  签名独立 diff 逐字节同，leaf 假设 6→0、结论逐字同；标准三、零 sorryAx。代价
  leaf 12.33→**28.41 s / 320.4 G**（六节点 **+13.3 s ≈2.2 s/node**），root slack
  6.304e−3→**4.703e−3**（74.6%）。按 5.07× 同一 net 口径 = **13.5×**（raw 15.4×）；
  lane 自报 11.7× 系 net 比率乘 raw 墙钟比（**ERRATA**）。**5× 已批只覆盖 oracle
  形态、不能关债**；80-pass cell 含 dMatan 外推 ≈11.9× ⇒ **#38 80-cell 暂缓**，
  待 `wt0-matan-cheap-w1`（降阶+余项 / endpoint-monotone hull；零 Lean 灵敏度先做）。

- **2026-11-29 用户裁决（NLI 工具链）**：新 NLI 车道（当前仅 **wt1 / wt0**）默认
  **Lean 4.36.0 + Mathlib `fc4f59e`**；缺的 4.36 olean/依赖就地补（单文件 island，
  禁 `lake build`）。既有 NLI 代码不触碰可不动，需要时 case-by-case migrate。
  已发 `wt1-cell-pilot-436-w1`（1 箱，闸 28.98 s，标准三）。
- **2026-11-29**：`wt0-cell-pilot-w1` 收线：**PASS**。3 pass 共享 `sRoot_f263_share`，
  cell marginal **7.10 s/pass**；cell D5 `(80×7.10+58.35+4.60+3.38)/147.508 = 4.30×`
  （5× 内）。**共享边界**：函数/DAG/对齐可共享；9 个 sqrt 端点与 cQ/wQ 必须 per-pass
  ⇒ R1 卡“cell-shared”假设推翻；cell cert 源 603 KB、olean 38 MB（R1 卡目标的
  10–542×）。仅 3/80 checked；6 matan、79 glue 未动。
- **2026-11-29**：`wt1-cell-checker-recon-w1` 收线：**GO pilot-gated**。152 节点/箱 =
  16 叶 + 87 mul/21 add/9 sub/13 inv/6 matan；需 12–13 个新 tag；cell D5 中心
  **2.29×（4,886 s）**、乐观 1.40×、保守 2.85×；D3 43.5×→~2.9×、D4 0.50×。
  1 箱 pilot 闸 `t_box ≤28.98 s` 且 `≤0.476×` 同日 L1；未批施工。
- **2026-11-29 用户裁决**：**接受 wt0 5× HOL**（3× 带例外），并启动 wt0 cell；
  同时要求 wt1 cell checker 侦查。`wt0-align-w1` 收线：`sRoot_f263` /
  `wt0_leaf_f263` 标准三；`Wt0AlignP` 57.3 s / 1.31 T / 8.51 GB（若 cell-shared
  则一次付；80 pass ≈5.46× wall）。**ERRATA**：对齐根因是 `List.length`，不是
  `Nat.sub`；`idxAt` 同时绕过 length/sub。
- **2026-11-29**：`wt0-fused-checker-w1` 收线：fused single-read **NO-GO**——net 9.2–9.8 s
  与 baseline 9.82–9.87 s 净中性；unsound ceiling（去掉全部 side-condition）仍
  **8.50 s = 4.6× HOL**，高于 5.53 s 1.54× ⇒ 本架构无 fused 变体可进 3×。
  仅剩 **DAG 分段**（last 40 nodes 63.6 G；~250+ 行，待批）。
- **2026-11-29**：`qitnpea-centered-card-v2` 收线：73 叶/0.877× 的 D5 = **33.5×–121.2×
  HOL（point 66.3×；CPU 250×–905×）**；3× 带只允许 1.8–6.5 叶，73 叶超 11–40×。
  整卡 **OVER-BAND**，按用户裁决记录并暂停，不投 Lean。
- **2026-11-29 用户裁决**：带宽 **2×→3×**（≤1.2× `PARITY`，1.2–3× `WITHIN-BAND`/
  「基本合格」，>3× `OVER-BAND` 仅用户明批）。对 wt0：5.07× HOL 仍 >3×，但结构地板
  2.77× 已进带；进带需 ≤5.53 s（差 1.69×）。对 QITNPEA：**记录并暂停**，不投 Lean
  量产，card v2（零 Lean）仅作记录。
- **2026-11-29**：`qitnpea-delta-bernstein-w1` 收线：根 `R3_cert` 从 +∞ 修到 **72.7083**
  （natural operation ranges + exact poly nodes；节点 415→227），**73 叶 / 内容 0.877×**
  （106→73）；1 叶仍死（2,156× 预算），≤30 叶需 affine（λ≤0.28；point-value floor 4 叶）。
  `atan2` 1.01–1.34× 更差，否决。ERRATA：`DELTA` 真值上界 518.048343，不是 580.3。
  编排者独立复跑 `dfs_p.py`：145 cells / 73 leaves / 0 fails / 262.7 s，worst path 逐位同。
- **2026-11-29**：`wt0-generic-literal-w1` 收线：字面量路线 **NO-GO**（per-node 2.1× 回归；
  root literal ≈ baseline）；编排者独立复编 net ≈9.35 s / 119.2 G（2.6× over 2×）。
  **根求值地板 ≈5.1 s > 3.7 s ⇒ 2× 在本 one-decide 架构不可达**，按 §7.3 待用户裁决。
  `f263` 对齐 BLOCKED 于 `idxGetG` 的 `Nat.sub` 深度（128 元累加器；编排者已复现），
  修法 = `idxAt` + 字面位置 + fold invariant。
- **2026-11-29**：`NLI2.checkNLI2_sound` 闭合（425 行，标准三）；wt0 实例 = 一个
  `decide +kernel` + 一次应用，net 8.9 s（2.4× over 2×，0.76× 旧 JetEq 叶）；
  `wt0-generic-literal-w1` 发车（cert 字面量 + `evalStep2` + `f263` 对齐）。
- **2026-11-29**：QITNPEA `R3_cert` 探针：1 叶 **NO-GO**（根盒 `inv(sqrt(4 x_i DELTA))`
  跨零，`R3_cert=+∞`）；106 叶 GO-CANDIDATE，内容 1.27× 回归；`qitnpea-delta-bernstein-w1`
  发车。
- **2026-11-29**：QITNPEA centered 卡判 `UNRESOLVED`（真 R3 3.76×；DAG-certifiable R3 未测；
  D1 是 STRUCTURAL-DIFF；D5 墙钟 vs CPU 口径分叉）。
- **2026-11-29**：wt0 完整 264 叶编译（258/264 + 6 matan 假设；15.30 s / 210 G；
  3.1× over 2×）；sqrt 根因（inline `(by decide)` 5×）定位。
- **2026-11-29**：高阶 Taylor 3–6 **NO-GO**（两对象 0× 叶数）；QITNPEA 的 62.2× 是
  order-1 replay，order-2 SAFE-CSE 已 1.01×；真正的杠杆是 centered order-2。
- **2026-11-29**：成本解剖：1.14 M instr/源字节；import 地板 3.40–3.62 s/模块；
  per-literal `decide` NO-GO；checker 仅在“内核重算”形态 GO。
- **2026-11-29**：数值证书 landscape：Lean 不是算术慢；CoqInterval 8–74×；无 Lean
  Flyspeck NLI 移植；R1 checker 是首选。
- **2026-11-28/29**：wt0 单叶 emitter v2 PASS（134.34 s，标准三，零 sorryAx）；
  D3/D5 双 OVER-BAND（D5 ~73×）。
- **2026-11-28**：SignCert 51 盒全窗口 hcurv 落库（`f433312e`）；ZTG trio w2 证书+桥落库
  （`0f325dd5`）；8/8 数学成立、0/8 真证，SD 是硬墙。

---

## 9. 维护规则

1. **本文件是“路线与阶段”的唯一出处；数字仍以 `priority-queue.md` 为准**。写数必须带
   `(实测 <commit>，<日期>)` 或标 `[EST]`/`stale`；不把 pq 的表抄一遍。
2. **每次阶段/Gate 变化**：更新 §4 状态、§7 风险、§8 加一条日期日志；不改写旧条目
   （需要纠正就加 `ERRATA`）。
3. **每次用户裁决**：在 §8 记“日期 + 裁决 + 影响”；涉及陈述/定义改动的，链到 SF/DEF-FIX。
4. **每次新 PARITY CARD**：在 §3 或 §4 加链接；卡片本身的六维细节不进本文。
5. **本文件不替代** `nli-campaign.md`（债表/分诊）、`hol-parity-gate.md`（带宽规则）、
   `priority-queue.md`（实时账本）；三者冲突时按入口层的权威序处理。
6. **入口层同步**：本文件新增/改名时，同步 `docs/README.md` 与 pq §5–7 的链接。
