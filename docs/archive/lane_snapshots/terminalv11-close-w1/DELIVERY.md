# DELIVERY — terminalv11-close-w1

车道：`terminalv11-close-w1`（Lean 4.32 island 协议，≤1 lean 进程，`orch_guard.sh`
GUARD_LEAN_MAX=1，无超时）。
工单基线：`088cc10c`。目标文件：`lean/Kepler/Nli/Assembly/Nli.lean`。**未落库、未 push**。

> **重要：中途 re-base 记录（2026-11-30 实测）**——车道在飞期间主仓 HEAD 前移：
> `6ed400a5`（Build: land ox3q1h-linarith-w1 — 46 linear Ox3q1h sub-debts closed by
> linarith, SORRIED 542→496）落库了 46 条 `nliOx3q1h_n0_i*` 真证。车道首版 patch 以
> `088cc10c` 面为 a 侧，对当前工作面 `git apply --check` 虽 PASS，但内容会把这 46 条
> 真证**回退成 `:= sorry`**（静默回归，apply --check 无法拦截）。已按机器证据重新
> splice 到当前主仓工作面（HEAD `fb653485`，文件内容 = `6ed400a5` 版 + 0 改动）并重跑
> 全部闸。**现行 `patch.diff` 以当前主仓工作面为 a 侧，含 0 行 ox3q1h 内容**
> （`grep -c nliOx3q1h patch.diff` = 0），不回退任何他人闭合。原首版 patch 未交付
> （已从快照移除）。

## 0. 结果总表

| 债 | 路由（census §1.9） | 判词 | 路线 | axioms |
|---|---|---|---|---|
| `nliT11_4717061266` | GLUE（接口预留：证书在库 `Cases.C4717061266`） | **CLOSED** | legacy `T11Glue.glue_C4717061266` 内联 + 补 import | `[propext, Classical.choice, Quot.sound]` |
| `nliT11_8405387449` | GLUE（在库 40,785 叶/498 分片，未粘，接线即用） | **CLOSED** | legacy `T11Proofs.t11_8405387449` 内联 + 补 import | 同上 |
| `nliT11_6843920790` | MATH-REDUCE（num1 顶点极小 +52.512319） | **CLOSED** | legacy `T11Proofs.t11_6843920790` 免证书真证**逐字内联** | 同上 |
| `nliT11_4828966562` | MATH-REDUCE（num1 顶点极小 +11.734635） | **CLOSED** | **新写**：e 顶点 case 分解 + 全盒二次正性 nlinarith | 同上 |
| `nliT11_6459846571` | MATH-REDUCE（645 slab deltaY −0.46104538） | **CLOSED** | **新写**：deltaY = x₄·P − 4(x₂−x₃)² 精确分解，P ≤ −3/100 | 同上 |

- 闭合 = 删除面恰好等于真证的声明：5 条 `:= sorry` → `:= by …`，逐条真证，
  零新增 axiom/sorry/admit/native_decide（patch `^+` 行含禁词计数 = 0）。
- 前台四债证明体、其余 104 条 T11 子债：零改动（patch 内被删除的 theorem 行
  恰为 5 条目标；ox3q1h 46 条闭合零触碰）。
- 前台 `nliMainNonlinearTerminalV11` 仍含 sorryAx（未闭子债经合取传导）——任务书预期。
- `sorry` 警告（本文件岛编译口径）：当前主仓面基线 466 → 改后 **461**，差 = 5 = 闭合数。

## 1. 路由依据（工单要求先读的两件）

- `docs/nli-campaign.md` §1.9（TerminalV11 109 支普查，2026-11-16）：route_tag =
  ENGINE-LEAF 21 / FARM-EMIT 85 / **MATH-REDUCE 3**；闭合算术：「3 MATH（余量已测：
  num1 顶点极小 +52.512319 / +11.734635 精确有理、645 slab deltaY −0.46104538 精确——
  三者皆『multiaffine + 单变量凹 ⇒ 64 顶点枚举』即完整证明）+ 1 补粘（8405387449）」；
  「20 支已粘但 T11Glue 未 import 进锥」；§1.9 ERRATA 注「4717061266 补粘合」项即本车道 GLUE。
- `~/c17_backup/lane_snapshots/c549-kcblrqc-recon-w1/RECON.md`：:159「保留：`C8405387449`
  （T11Proofs 活 import）」、:252「（`8405387449`：在库 40,785 叶/498 shard 未粘……）」、
  :257「在库样板：`4717061266` 证书在库（Cases.C4717061266，……优先粘合项）」、
  :357 表「3 MATH……+ `4717061266` 在库粘合 + `8405387449` 补粘（在库 40,785 叶）」。
- 补充考古（本车道实查）：legacy `lean/legacy/Kepler/T11Proofs.lean`（mnt11-rolling M1）
  已含 `t11_6843920790` 免证书真证与 `t11_8405387449` 粘合；`lean/legacy/Kepler/T11Glue.lean:769`
  已含 `glue_C4717061266`。两证书模块（`Kepler.Interval.Cases.C4717061266` / `C8405387449`）
  均为 2026-11-19/20 Bernstein swap 后形态：**无 sorry、无 native_decide**（模块头注明
  「No sorry, no native_decide, no new axioms」），源在主树，4.32 olean 在池内。
  全库实查：两证书模块在活锥内**零 importer**（唯一 importer 是 legacy T11Glue/T11Proofs），
  故 GLUE 必须补 import——即 census §1.9「已粘但未 import 进锥」的接线本体。

## 2. 逐条施工记

### 2.1 GLUE `nliT11_4717061266`（支 109/109）
- 证书 `C4717061266_pos : ∀ ρ, boxMem C4717061266Box ρ → 0 < evalReal ρ`
  （y 空间原形，盒 [2, 2705829397·2⁻³⁰]⁶；CertD Bernstein 最小常数 128 精确）。
- 粘合（组合既有件，零新数学）：`boxMem ![y1..y6]` 逐槽 `constructor/rw/norm_num/linarith`
  + `evalReal = deltaY` 恒等式（证书模块私有版不可见，按 legacy T11Glue 同款 4 行 tactic
  在证明体内重证）→ `hpos` 即目标。2·h0 = 2.52 以 `norm_num [h0]` 锚定。

### 2.2 GLUE `nliT11_8405387449`（支 23/109）
- 证书 `C8405387449_pos : ∃ g ∈ C8405387449Goals, g.eval ρ`（x 空间，40,785 叶全选 goal 0）。
- 粘合 = legacy `T11Proofs.t11_8405387449` 逐字内联（命名空间展开全限定）：
  ρ := ![y1²,…,y6²] 逐槽 `DInterval.mem` + `nlinarith` 盒锚；两析取支分别以
  `evalReal = −(4·(x₁·deltaX) + (−193/50)·deltaX4²)` 恒等式接
  `x1DeltaY_t11`/`delta4SquaredY_t11`/`deltaY` 展开，`nlinarith`/`linarith` 收口。

### 2.3 MATH-REDUCE `nliT11_6843920790`（支 102/109）
- legacy `t11_6843920790`（mnt11-rolling M1）证明体逐字内联：三条 sol0/π 辅助 +
  `num1 = 4(A·e1 + C·e3 + D·(e2−e3))` 分解 + (C,D) 四象限 `hq1..hq4` 二次 `nlinarith` +
  e 盒收口。legacy 对该定理本就用 `set_option maxHeartbeats 1000000 in`，内联保持同款。

### 2.4 MATH-REDUCE `nliT11_4828966562`（支 103/109）——新证
- 数学（精确有理实算复核）：`num1 = 4(A·e1 + D·e2 + (C−D)·e3)`，A = a₂(16−a₂) > 0、
  C = a₂(b₂+c₂−16)、D = a₂(b₂−8) − 8(b₂−c₂)。num1 对 e 线性 ⇒ e 盒极小在 case 顶点；
  按 sign(D)、sign(C−D) 四分支：
  - D≥0, C≥D：和 ≥ A > 0（平凡）；
  - D≥0, C<D：和 ≥ G2 := A+(6/5)C−(1/5)D，全盒极小 = **6816771/1953125** > 0（角点 (a_hi,b_lo,c_lo)）；
  - D<0, C≥D：和 ≥ G3 := A+C+(1/5)D，全盒极小 = **2999133/312500** > 0；
  - D<0, C<D：和 ≥ G4 := A+(6/5)C = (1/5)·a₂·(6b₂+6c₂−5a₂−16)，内因子纯线性分离
    ≥ 6·(5/2)+6·(14161/2500)−5·(3969/625)−16 = **1543/1250** > 0，`mul_pos` 收口。
  G2/G3 全盒正性 `nlinarith [盒六假设]` 闭（证书用 (a₂−5/2)(6.3504−a₂) ≥ 0 类乘积组合；
  精确分数可按 §7.2 在证明体外复算）。e ≤ 6/5 用 sol0/π < 1/5 legacy 辅助。

### 2.5 MATH-REDUCE `nliT11_6459846571`（支 76/109）——新证
- 分支 y4 < 3.915 → `Or.inl`（陈述左支），零数学。
- 右支（y4 ∈ [3.915,4.52]，y5=y6=2）：记 xᵢ=yᵢ²，**精确恒等式**
  `deltaY = x₄·P − 4(x₂−x₃)²`，P = −x₁² + x₁(x₂+x₃+8) + 4x₂+4x₃ − x₂x₃ − 16 − x₁x₄
  （`ring` 闭）。P(x₁) − P(4) = (x₁−4)(x₂+x₃−x₁−x₄+4) ≤ 0；P(4) = 8x₂+8x₃−x₂x₃−4x₄
  ≤ 1.6496·(x₂+x₃) + 40.32758016 − 4·15.327225 ≤ −0.0312 ⇒ P ≤ −3/100（保守余量 0.0012）；
  x₄ ≥ 3.915² ⇒ x₄·P < 0，减去非负平方项仍 < 0。（census −0.46104538 为角点
  (2.52,2.52,2.52,3.915,2,2) 精确值；本证用 −3/100 安全线，同形状。）

## 3. 与「diff 只许触碰这 5 条的证明体」的两处必要偏离（均非陈述/定义改动）

1. **+2 行 import**（`Kepler.Interval.Cases.C4717061266` / `C8405387449`）：两证书模块在活锥内
   零 importer，不 import 则 `_pos` 不在环境——census §1.9 路由本身即「补粘/接线」。
   证书零 sorry/零 native_decide，Final 锥闭包仅增 ≤4 模块，信任类别不变。
2. **+3 行 `set_option maxHeartbeats 1000000 in`**（6843920790 / 4828966562 / 6459846571，
   置于各自 docstring 之上——4.32.2 解析器要求 docstring 直接后随声明）：细化预算，
   无语义影响；6843920790 与 legacy T11Proofs.lean 原文件同款。三条 MATH 在本机 4.32
   环境 200,000 默认心跳 deterministic timeout（logs/probe2.log），非此不可闭。

除上述 5 行外，diff 只触碰 5 条的证明体；全部 5 条陈述文本逐字节冻结（GATE §3）；
前台四债、其余 104 条子债、46 条 ox3q1h 闭合、Ids 侧、banks 零改动。

## 4. 账目口径（re-base 后，全部实测）

- 岛编译 `declaration uses \`sorry\`` 警告：**当前主仓工作面基线 466**（`logs/nli_base_rebase.log`）
  → 改后 **461**（`logs/nli_new_rebase.log`），差 = 5。
- 历史对照：车道开工时基线 `088cc10c` 实测警告 512（`logs/nli_base.log`）；中途 `6ed400a5`
  落库 46 条 ox3q1h 闭合后同口径降为 466；512−46=466、466−5=461，两条链自洽。
- 任务书「542−5=507」：542/496 为 pq 声明级 SORRIED 口径；507 为工单书写的
  「088cc10c 警告 512−5」值。中途主仓前移后按「按实际闭合数调整并精确记账」执行为 461。
- `#print axioms`：5 条闭合件全 `[propext, Classical.choice, Quot.sound]`；前台
  `nliMainNonlinearTerminalV11` = `[propext, sorryAx, Classical.choice, Quot.sound]`
  （`logs/axioms_probe_rebase.log`；验收口径的编排者亲跑为准）。
- UNRESOLVED：无。

## 5. 状态记账（供编排者对表）

- Nli.lean `:= sorry` 行数（re-base 面）：466 基线 → 461（grep 行口径，含注释提及）。
- census §1.9 TerminalV11 109 支：本车道闭 5（2 GLUE + 3 MATH），余 104
  （85 FARM-EMIT + 20 已粘未进锥余量 − 本车道已接的 2 支 ≈ 84+2 口径按 census 原表不减）。
  「差 88 支证明 + 接线」相应减 5。
- FARM-EMIT 85 与其余接线不在本工单范围；46 条 ox3q1h 闭合属 ox3q1h-linarith-w1，
  本 patch 零触碰。
