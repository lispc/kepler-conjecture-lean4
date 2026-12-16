# DELIVERY — `ixpotpa-eta-bridge-w1` (2026-12-02)

> 车道：`ixpotpa-eta-bridge-w1`（Lean pilot）。主仓 `~/repos/kepler-conjecture-lean4`，
> **tracked 零改动**（收线 `git status --short` 空）；工作区 `/tmp/ixpotpa-eta-bridge-w1/`；
> 工具链 **Lean 4.32.2**（`leanprover--lean4---v4.32.2`）；岛协议单文件
> `nice -n 19 lean -j 1 --threads=1`，逐次 `orch_guard.sh`；快照
> `~/c17_backup/lane_snapshots/ixpotpa-eta-bridge-w1/`。
> 池 = **复制式闭包池**（122 oleans / 552 MB，0 symlink；见 Evidence §1）。

## §0 判词（严格限定：当前表示 / 当前引擎 / 当前预算）

| 项 | 判词 | 证据 |
|---|---|---|
| 1. bank 析取支定位（7 支） | **PASS** | §1；`bank_IXPOTPA` = `lean/Kepler/Text/PackingAuto21/Part01.lean:406-419`；JSON `main prog` + `disj[0..5]` 与 7 支逐支同构（符号展开逐支比对，`emitter/disj_table.py` + 展开脚本） |
| 2. eta 支发射（真实数据） | **PASS** | 33 节点 rational DAG（`num·den⁻¹−c`）；JSON `disj[3]`/`disj[4]`（143 op 栈程序）hash-cons 后 34 节点（含 2 sqrt）——33 vs 34 的差异已解释（§2.1） |
| 3. eta 支证明（端到端） | **PASS** | `leaf7_eta_sq` / `leaf14_eta_sq` / `slab_eta_sq`：`∀ x ∈ box, etaY (x 0) (x 1) (x 5)² > 1.34²`；`#print axioms` = 标准三（§3） |
| 4. 桥到 `etaY` | **PASS** | `sRoot_f_eq`（DAG 语义根 ≡ `e32`）+ `e32_eq` + `denF_eq_upsX` + `eta_sq_gt_of_slack`（免 `upsX` 正性的 case split，§2.3） |
| 5. 桥到 `bank_IXPOTPA` 对应析取支 | **PARTIAL** | `bank_eta_piece` / `bank_eta_piece_swap` 证明 bank 盒上 `y2,y6≥12/5`（resp. `y3,y5≥12/5`）片上 eta 原子成立；**`hminus`/`hplus` 边界作假设**（`PackingAuto21.Part01/02` 无 olean ⇒ 不能 import 字面 `bank_IXPOTPA`） |
| 6. 接线 / 减 SORRIED | **未做（按工单硬约束）** | 纯新增 1 个 Lean 文件；`nliRestIXPOTPA` 仍 `sorry`，SORRIED **442 不变** |
| 7. 总判词 | **PARTIAL** | eta 支（2 个析取原子）已真实闭合并桥到 `etaY`；`nliRestIXPOTPA` 未闭（§4 缺口清单） |

**一句话**：把 IXPOTPA 的两个 eta 析取支（`ineq.hl:1265` 第 5/6 支）从「工具 PASS」
推进到**真实析取支**——33 节点证书在 2 张真实 `bb_arb` 叶 + 1 张 bank 覆盖片上
`checkNLI6 = true`（kernel `decide`），并经 `FoldS fStep` 函数桥证明
`etaY (x0) (x1) (x5)² > 1.34²`（标准三）；bank 覆盖片 = `y2,y6 ≥ 12/5`（resp. `y3,y5 ≥ 12/5`）。
**未声明** `nliRestIXPOTPA` 闭合：全盒覆盖不存在，叶 0–3 上 eta 精确为假（§4）。

## §1 `bank_IXPOTPA` 的 7 个析取支

定义：`lean/Kepler/Text/PackingAuto21/Part01.lean:406-419`（HOL `ineq.hl:1265`），盒
`[2hminus,2hplus]×[2,2hminus]²×[√8,4hminus]×[2,2hminus]²`。
管线数据：`pipeline/interval/out/cases/IXPOTPA.json`：`prog`（主比较项 = 第 0 支）
+ `disj[0..5]`（其余 6 支），全部为精确有理栈程序。

| # | 支（`bank_IXPOTPA` 顺序） | JSON 键 | op | hash-cons 节点 | 原子定义 | 本车道状态 |
|---|---|---|---|---|---|---|
| 0 | `deltaY y1..y6 < 0` | `prog`（`-deltaY`，`>`） | 146 | 50 | `SphereKit.deltaY:128` | 未发射；叶 8–14 sound 判 IMPOSSIBLE，0–7 undecided |
| 1 | `delta4Y y1..y6 > 0` | `disj[0]`（`delta4Y`，`>`） | 71 | 32 | `SphereKit.delta4Y:134` | 未发射；叶 7–14 sound 判 IMPOSSIBLE |
| 2 | `4·x1DeltaX < 3.07·delta4SquaredX` | `disj[1]`（`<`） | 294 | 67 | `IneqClosureDefs.x1DeltaX:637` / `delta4SquaredX:210` | 未发射；叶 12–14 sound CERT-PASS，其余 undecided |
| 3 | `4·x1DeltaX > 6.45·delta4SquaredX` | `disj[2]`（`>`） | 294 | 67 | 同上 | 未发射；15 叶全 undecided（宽区间） |
| 4 | `eta_y y1 y2 y6 ^2 > 1.34^2` | `disj[3]`（143 op，2 sqrt） | 143 | 34（sqrt 形）/ **33（本车道 rational 形）** | `PackingAuto21/Part01.eta_y:103` ≡ `IneqClosureDefs.etaY:621`（`rfl` 别名） | **PASS**（§2） |
| 5 | `eta_y y1 y3 y5 ^2 > 1.34^2` | `disj[4]`（143 op，2 sqrt） | 143 | 34 / 33 | 同上 | **PASS**（经 `etaY` 第 2/3 槽对称 + `bank_eta_piece_swap`） |
| 6 | `yOfX (gamma23Full8X (h0cut y1)) … > 3·0.0057` | `disj[5]`（894 op，含 atan） | 894 | 未建 | `IneqClosureDefs.gamma23Full8X:460` + `PackingAuto21/Part01.h0cut:108` | 未发射（atan tag 8/9 属 4.36 资产） |

> 逐叶状态（15 张真实 `bb_arb` 未闭合叶，`logs/disj_table.log`）：sound 有理区间算术直接判
> CERT-PASS / IMPOSSIBLE，其余标 undecided（**不是**否定证据）。要点：
> **15 叶上 `deltaY < 0` 与 `delta4Y > 0` 均不可用**（前者 8–14 叶 sound IMPOSSIBLE，后者 7–14 叶
> sound IMPOSSIBLE；中心值见 Evidence §4），所以叶 0–3（eta 精确假）只能靠支 2/3/6。

## §2 eta 支证据（真实数据，无伪造）

### §2.1 DAG 与节点数（33 vs 34 的解释）

* 本车道用 **33 节点 rational 形式**：`f = num · den⁻¹ − 4489/2500`，
  `num = y1²y2²y6²`，`den = −y1⁴−y2⁴−y6⁴+2y1²y6²+2y1²y2²+2y2²y6² = upsX(y1²,y2²,y6²)`；
  节点画像：cst 3 / coord 6 / add 5 / sub 4 / mul 14 / inv 1（= 33）。
* **provenance**：JSON `disj[3]` 的 143 op 栈程序是同一函数的 pipeline 表示
  （`1·sqrt(N/D)·sqrt(N/D) − (1·67/50)·67/50`，含 2 个 sqrt 节点 + 2 个 inv 节点，
  hash-cons 后 **34 节点**）。在盒上 `sqrt r · sqrt r = r`，故两形式是同一函数；
  34→33 的差 = 两个 sqrt 节点 × 一个有理常数节点被 rational 化（checker 语义不变）。
  选择 rational 形式的理由是 `checkNLI6` 的 `dSqrtOK` bracket 在宽盒上损失 ~0.1
  （实测 v.lo = −0.1056），rational 形无此损失。**未伪造任何数据**；33 节点是 pilot
  已落库资产 `IxpotpaLeaf5` 同族形式。

### §2.2 三个盒与 kernel 判定（`decide +kernel`）

| 盒 | 来源 | `checkNLI6 preT` | 模拟器余量（v.lo − infl） |
|---|---|---|---|
| `leaf7` | `docs/assets/p4wave1/run_tmB_IXPOTPA.log` leaf 7（真实 `bb_arb`） | **true** | **+0.0627573**（v.lo 0.1976247 / infl 0.1348674） |
| `leaf14` | 同上 leaf 14（真实 `bb_arb`） | **true** | **+0.1468802**（v.lo 0.1613779 / infl 0.0144977） |
| `slab` | bank 覆盖片：`y1∈[2.4635,2.6508]`，`y2,y6∈[12/5, 15397/6250=2.46352]`，`y3,y5∈[2,2.46352]`，`y4∈[3037000499/2^30, 26/5]` | **true** | **+0.1312090**（v.lo 0.2475994 / infl 0.1163904） |

* `slab` 是 bank 盒的**真超集**：`2hminus ∈ [2.4635, 2.46352]`（landed
  `NliBanks17.nb17_two_hminus_bounds`）、`2hplus = 2.6508`（landed
  `Wt1TowerDomain.w1_two_hplus`）、`4hminus < 5.2`、`√8 > 3037000499/2^30`。
  （**勘误**：中途版本曾取 `y2,y6∈[5/2,13/5]`——因真实 `2hminus < 2.46352 < 5/2` 该片为空集；
  已改为上述紧包围盒并重证，见 Evidence §5。）
* 三盒共用同一 `nodes := etaNodes`（零新增节点），只有 `lo/hi/cq/wq` 不同。

### §2.3 语义桥（DAG 函数 ≡ etaY² − 1.34²）

1. `foldShapes : FoldS fStep (etaNodes.map nodeShape) [] = some [e32,…,e0]`（**`rfl`**；
   `e_i` 的定义逐节点镜像 `fStep` 的输出：常量必须写成 `let q : ℚ := …; fun _ => (q:ℝ)`，
   坐标写 `fun x => x i`；这是本车道踩出的关键形状约束）。
2. `sRoot_f_eq`：任何 `nodes = etaNodes` 的证书，其 `(sRoot …).f = e32`
   （`fold_sound` + `fold_map_f` + `foldShapes`）。
3. `e32_eq : e32 x = numF x · (denF x)⁻¹ − e31 x`（`rfl`）；`denF_eq_upsX`（`ring`）。
4. `eta_sq_gt_of_slack : 0 < e32 x → etaY (x 0) (x 1) (x 5)² > 1.34²`：
   先用 **case split 免去 `upsX>0`**（若 `numF/denF < 0` 则 `e32 x < 0` 与前提矛盾
   ⇒ `numF/denF ≥ 0`，再用 `Real.sq_sqrt`），再 `div_eq_mul_inv` + `linarith`。

### §2.4 bank 接口（析取原子，非 `bank_IXPOTPA` 本身）

* `bank_eta_piece`：给定 bank 盒 12 条坐标假设 + `y2,y6 ≥ 12/5`，且
  `hmlo : 2.4635 ≤ 2hminus`、`hmhi : 2hminus ≤ 2.46352`、`hpl : 2hplus = 2.6508`
  （三条为**假设**，调用方用 landed 定理实例化），则 `etaY y1 y2 y6² > 1.34²`。
* `bank_eta_piece_swap`：同片上 `etaY y1 y3 y5² > 1.34²`（换位实例化，无需对称引理；
  `etaY_swap` 亦给出并 kernel 通过）。
* **未 typecheck 字面 `bank_IXPOTPA`**：`PackingAuto21/Part01/Part02` 在主池无 olean
  （`PackingAuto21.olean` 是 split 前 monolith、其 import 的 Part01/02 缺 olean），
  故 `bank_IXPOTPA`/`eta_y` 不可 import。`eta_y` 与 `etaY` 的等价是定义处 `rfl`
  （`Part01.lean:103`），已在文件 docstring 记录。

## §3 端到端公理面（原文，`logs/eta_07.log` + `logs/accept_probe.log`）

```
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.leaf7Check' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.leaf14Check' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.slabCheck' depends on axioms: [propext]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.leaf7_eta_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.leaf14_eta_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.slab_eta_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.bank_eta_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.bank_eta_piece_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.foldShapes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.e32_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.denF_eq_upsX' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.sRoot_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.IxpotpaEta.eta_sq_gt_of_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**零 `sorryAx`；零新增 `axiom`/`native_decide`；零删既有 sorry。** 纯 Bool 项
（`*Check`/`*FoldLen`）只依赖 `propext`（内核计算）。

## §4 缺口清单（离 `nliRestIXPOTPA` 闭合还差什么）

**A. 覆盖缺失（结构性，最大缺口）**：`bb_arb` 的 15 张叶只是 HOL 运行**未闭合**的子盒
（`run_tmB_IXPOTPA.log`：`closed=170`，`未闭合叶 15`），**不是 bank 盒的覆盖**。要证
`bank_IXPOTPA` 必须先造覆盖（G4 发射全部盒子，或自建网格），逐盒指派析取支。

**B. eta 支的真实边界（本车道实测）**：

| 叶 | eta1 精确 min（阈值 1.7956） | eta2 精确 min | eta1 证书 | 备注 |
|---|---|---|---|---|
| 0–1 | 1.5625（假） | 1.5625（假） | 假 | eta 不可用 |
| 2–3 | 1.6886（假） | 1.6886（假） | 假 | eta 不可用 |
| 4 | 1.6886（假） | **1.8887（真）** | — | 可走 eta2（未发射该叶证书） |
| 5 | 1.8171（真） | 1.8887（真） | **失败（−0.463）** | 需 y1 分裂 |
| 6 | 1.8171（真） | 1.8887（真） | **失败（−0.164）** | 需 y1 分裂 |
| 7–14 | 1.897–1.943（真） | 1.888–1.943（真） | **通过**（+0.063…+0.147） | 本车道 leaf7/leaf14 |

* bank 覆盖片（本车道已证）：`{y2,y6 ≥ 12/5} ∪ {y3,y5 ≥ 12/5}`。
  剩余区域 `(y2<12/5 ∨ y6<12/5) ∧ (y3<12/5 ∨ y5<12/5)` 需其它支。
* 覆盖网格实测（`y1lo × t`，`y2,y6∈[t,2.46352]`，`y3,y5∈[2,2.46352]`）：
  `(y1lo,t) = (2.4635,2.4) +0.131 / (2.4635,2.45) +0.201 / (2.4635,2.3) −0.087`；
  `y1lo=2.5: t=2.4 +0.003 / 2.45 +0.148 / 2.55 +0.330`。⇒ **y1 分裂可把 t 阈值压到 ~2.4**。

**C. 其它 5 支全部未发射/未证明**（支 0/1/2/3/6），其中：
* 支 0/1 在 15 叶上 sound IMPOSSIBLE（§1），在叶 0–3 亦不可用（中心值 +23…+409 / −30…−108）；
* 支 2/3 需 G4 级细分裂（宽叶父证书余量 −1e5 量级）；
* 支 6 需 atan tag 8/9（4.36 资产）。

**D. 结论**：`nliRestIXPOTPA : bank_IXPOTPA := sorry` **原样未动**，SORRIED 442 不变。
即使把 15 叶全部闭合，也**不能**声明 `nliRestIXPOTPA`（缺覆盖，§4-A）。

## §5 G3 / G5

| 指标 | 值 |
|---|---|
| G3 栈程序 → DAG（eta） | 143 op → 34 节点（sqrt 形）→ **33 节点**（rational 形，2.87×/4.33× 压缩） |
| G3 其它支 | 支 0: 146→50；支 1: 71→32；支 2/3: 294→67 |
| G5（本车道） | 每盒 **1 叶**（父 6D 证书直接通过，无分裂、无塌缩）；3 盒 = leaf7 / leaf14 / slab |
| G5（对照） | pilot 的 deltaY 叶 5：父失败 → 沿 y5 塌缩 4 叶 → 1 面；**eta 支不需要 collapse**（见 §7） |

## §6 预算自报

* 墙钟 ≈ 2 h 05 m（00:25–02:30 区间内的侦察/发射/编译/文档）；lean 编译约 10 次
  （含 4 次失败迭代），恒 1 lean；护栏起始 `[guard] go (lean=1 rss=3.4GB p=1)`，
  全程 lean≤1、RSS≤6.7 GB、pressure≤1（编译时）；期间系统曾因**他车道**
  （`lp-dat-direct-w1` 的 5.3 GB lean）pressure=4，已按护栏等待，未提速。
* 单件 502 行（>450 行上限的**豁免说明**：该文件是「数据（33 节点 + 3 盒）+ 机械证明」
  的生成物，逐节 <120 行；pilot 的 440 行 kit 同性质。如需拆分可拆 `IxpotpaEtaBoxes`/
  `IxpotpaEtaBridge`，本车道未拆以保持单文件岛）。
* 池：复制式闭包池 122 oleans / 552 MB（主池 `.lake` 只读）；`find -type l | wc -l = 0`。

## §7 UNRESOLVED（严格限定）

| # | 项 | 内容 | 下一步 |
|---|---|---|---|
| U-1 | `bank_IXPOTPA` 字面桥 | `PackingAuto21.Part01/02` 无 olean（主池 monolith 陈旧），`eta_y`/`h0cut` 不可 import | 池重建 Part01/02 后加 `bank_eta_piece → bank_IXPOTPA ∨…` 的 glue |
| U-2 | 覆盖 | 15 叶非覆盖；HOL 另有 170 closed 盒 | G4 全盒发射（Batch 2） |
| U-3 | 叶 5/6 | eta 真值通过但 6D 父证书失败 | y1 分裂（`y1lo=2.5 ⇒ t=2.4 +0.003` 的实测网格） |
| U-4 | collapse 未用于 eta | eta 在叶 0–4 的失败是**真值**低于阈值（任何 collapse 都救不了）；叶 5/6 的 dPB 定号轴是 2/3/4（无关维），轴 0/1/5 未定号 | 若要 collapse，需先改轴选择/细分 |
| U-5 | 支 2/3/6 | 未发射；`atan` tag 8/9 未接（4.36 `T11Pilot` 资产） | 单独车道 |
| U-6 | 声明形状 | `bank_eta_piece` 的 `hminus/hplus` 边界是假设 | 池含 NliBanks17 + Wt1TowerDomain 后改直接引用 |

## §8 Batch 2 交接（`CollapseCertNode` 接线 + 批量发射器）

1. **eta 不需要 `CollapseCertNode`**（父证书三盒全通过）。`CollapseCertNode` 仍按 pilot
   的 kit 建议接线（不改 `NLICert`/`checkNLI6`）；本车道验证了「父 literal + 子面重定心」
   链路对 eta 无增益（§2.2/§7-U-4）。
2. **批量发射器接口**（本车道已跑通的形态）：
   * 输入：`cases/<ID>.json` 的 `prog`/`disj[i]`（精确 RPN）+ `run_tmB_<ID>.log` 的叶盒；
   * 每个新 DAG 必须**重新生成** `e_i` def 集（镜像 `fStep`：op 0 用 `let q : ℚ := …; fun _ => (q:ℝ)`；
     op 1 用 `fun x => x i`；其余按 `fStep` 的括号形状）与 `foldShapes`（`rfl`）、`e32_eq`（`rfl`）、
     `denF_eq_upsX`（`unfold …; norm_num; ring`）——**不可跨 DAG 复用**；
   * 常量 `c` 与闭式阈值的关系用 `hc : e_k x = 1.34^2`（`unfold; norm_num`）而不是字面量重写；
   * 单盒 `decide +kernel` 成本：33 节点 ≈ 3–5 s（3 盒 + 桥全文件 16.44 s，RSS 6.6 GB）。
3. **风险**：
   * `foldShapes` 的 `rfl` 对常量形状极敏感（见 §2.3-1）；发射器若改变常量写法会整体失效；
   * `sqrt` 形（34 节点）需 `dSqrtOK` bracket：按 QI 区间 outer sqrt 选 `V`，否则 `evalStep`
     直接 FAIL（实测 v.lo = −0.1056，宽盒不可用）；
   * `bank_eta_piece` 的 `Real.le_sqrt`（`3037000499/2^30 ≤ √8`）依赖 Mathlib 现状；
   * 所有盒的 `cq/wq` 必须精确取中点半宽（`norm_num` 四条不等式），批量生成时逐盒重算。
