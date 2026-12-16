# DELIVERY — `c549-a4-align-probe-w1` (C549 G1：R1/R3/R7/R8 探针，零落库)

车道：`c549-a4-align-probe-w1`（用户已批 C549 生产计划；G0=GO 已由编排者独立复编复探）。
工作区 `/tmp/c549-a4-align-probe-w1/`；交付 `~/c17_backup/lane_snapshots/c549-a4-align-probe-w1/`。
**主仓 tracked 零改动 / 不落库**：收工 `git status --porcelain` = 0 行，`HEAD = 78dc590f6f706ff6d4f7ea5d75ebace9ec534be6`
（`logs/git_status_end.log`）；本车道所有写入都在 `/tmp` 与快照。
**Lean 编译探针 6/6 用尽即停**（R1 两轮 + R3/R8 合并 1 次 + R7 三次），无第 7 次编译。

## 0. 判词总表

| 件 | 判词 | rc（文件级） | 关键证据 |
|---|---|---|---|
| **R1 round 1**（`rfl`） | **NO-GO** | 1 | `rfl` 处 `maximum recursion depth has been reached`（`C549AlignProbeA.lean:32:2`）；`Fold ↦ 83`（93 节点未折完）、`sStepC ↦ 83`、`stdStep ↦ 82` |
| **R1 round 2**（`simp only [sRoot, Fold, sStepC, stdStep, idxGetG, nthOptG]`） | **NO-GO** | 1 | 只剩 `(match Fold sStepC c549Cert.nodes [] with …).f x = F549 x`；`c549Cert.nodes` 对 simp 不透明，`Fold` 方程不触发（linter：`sStepC`/`stdStep`/`idxGetG`/`nthOptG` 均 unused） |
| **A4 判词** | **A4-align 需要**；`rfl` 路线在默认 `maxRecDepth` 下关闭（与表达式形状无关，是 Fold 深展开本身过深） | — | 见 §2.4；2D 模板映射与量级估计见 §2.4 |
| **R3a**（公开引理原形） | **GO** | 0（该 example 无 error） | `p25w_atn2_eq_arctan hA` 直接给出 |
| **R3b**（`dihXf` → 显式 `arctan` 比值） | **GO** | 0 | `unfold dihXf; rw [p25w_atn2_eq_arctan hA]` 直接闭合（无需 `ring`/`field_simp`） |
| **R3c**（A1 补充：`dihY` 平方展开） | **GO** | 0 | `rfl` |
| **R8a**（`simp only [lpIneqLookup, lpIneqLookupAux]`） | **NO-GO** | 1 | 只剩 `lpIneqLookupAux lpIneqTable "5490182221" = some lpIneqStatement_089`；`lpIneqTable` 未在 simp 集，`lpIneqLookupAux` 报告 unused |
| **R8b**（`rfl`，不用 `decide`） | **GO** | 0 | `rfl` 直接过；kernel `String.decEq ↦ 90`、`lpIneqLookupAux ↦ 90`、`List.rec ↦ 8513` |
| **R7 AtanN（4.32 池）** | **BLOCKED（工具链）** | 1 | `:20` 首个 missing = `Kepler.Text.TaylorSecond.NLI6.Sem`（`.olean` 不存在） |
| **R7 Sound（4.32 池）** | **BLOCKED（工具链）** | 1 | `:25` 首个 missing = `Kepler.Text.TaylorSecond.NLI6.Steps` |
| **R7 Cell6（4.32 池）** | **BLOCKED（工具链）** | 1 | `:17` 首个 missing = `Kepler.Text.TaylorSecond.NLI6.Sound` |

一句话：**R1 的 `rfl` 路线两轮均 NO-GO（首个卡点 = `SJet.f (sRoot … sStepC)` 的 whnf 把 93 节点 `Fold` 折到 83 层时撞默认深度 1000），A4-align 确认需要**；R3（A2 复用 + `dihXf` glue + A1 `rfl`）全 GO；R8 用 `rfl` 可归约、`simp only` 不可；R7 的 4.32 路线在 NLI6 olean 闭包处即断（**不是** Mathlib API 失败，见 §5）。

## 1. 环境、岛与预算

- 4.36 岛：`/tmp/c549-leaf-assembly-w1/island/leanroot`（G0 的 copy 池；`find -type l` = 0；
  含 `C549W1/Assembly1125.olean`、`C549/C549NLI1125.olean` 与全 4.36 Text 树）。
- 4.36 依赖池：`/tmp/shard-precompile-436-w2/island/build/lib` + `work/baselp.txt`（4.36.0 + Mathlib `fc4f59e577fe`）。
- 4.32 池：`lean/.lake-432/build/lib/lean` + `.lake-432/packages/*/.lake/build/lib/lean` + 4.32.2 toolchain
  （`work/baselp432.txt`）。
- 护栏：每次编译 `source ~/c17_backup/orch_guard.sh` + `guard_wait`（`GUARD_LEAN_MAX=3`），单车道 ≤1 lean。
- 编译包装：`work/compile436.sh`、`work/compile432.sh`；实际 6 次：

| # | 探针 | 源 | rc | wall | peak RSS |
|---|---|---|---|---:|---:|
| 1 | R1 round 1 | `probes/C549AlignProbeA.lean` | 1 | 4.55 s | 5.87 GB |
| 2 | R1 round 2 | `probes/C549AlignProbeB.lean` | 1 | 9.31 s | 6.73 GB |
| 3 | R3 + R8 | `probes/C549AlignProbeC.lean` | 1（仅 R8a 报错） | 4.81 s | 5.91 GB |
| 4 | R7 AtanN | `probes/r7_src/…/AtanN.lean`（4.32） | 1 | 0.16 s | 0.11 GB |
| 5 | R7 Sound | `probes/r7_src/…/Sound.lean`（4.32） | 1 | 0.15 s | 0.11 GB |
| 6 | R7 Cell6 | `probes/r7_src/…/Cell6.lean`（4.32） | 1 | 0.16 s | 0.11 GB |

（`rc` 为 Lean 进程 rc；`ProbeC` 的 rc=1 只因 R8a；R3a/b/c 与 R8b 的 example 无 error。）

## 2. R1 — `sRoot.f` ↔ `F549`（A4）

### 2.1 探针定义（`probes/C549AlignProbeA.lean`，原文）

```lean
noncomputable def dihAtn (x : Fin 6 → ℝ) : ℝ :=
  Real.pi / 2 +
    Real.arctan ((-(deltaX4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) /
      Real.sqrt (4 * x 0 * deltaX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

noncomputable def F549 (x : Fin 6 → ℝ) : ℝ := (1893 : ℝ) / 1000 - dihAtn x

example (x : Fin 6 → ℝ) (hx : x ∈ ctxC.D) :
    ((sRoot c549Cert ctxC sStepC : SJet ctxC.D ctxC.c ctxC.wQ)).f x = F549 x := by
  rfl
```

命名空间：`import Kepler.Text.SphereKit` +
`import Kepler.Text.TaylorSecond.NLI6.C549W1.Assembly1125`；`open Kepler.Text`、
`open Kepler.Text.TaylorSecond.NLI6`、`open …C549NLI1125`。
默认 `maxRecDepth`（全车道未出现 `set_option maxRecDepth` 命令，见 `logs/forbidden_scan.log`）。

### 2.2 Round 1（`rfl`）：NO-GO，rc=1

`logs/ProbeA.out` 原文：

```
C549AlignProbeA.lean:32:2: error: maximum recursion depth has been reached
```

（行 32 = `rfl`；**陈述类型本身 elaboration 成功**，墙只在证明项。）同一次编译的
`[diag] Diagnostics`（`set_option diagnostics true`，非验收项）关键计数：

```
[reduction] unfolded declarations (max: 1241, num: 35):
  Int.rec ↦ 1241      List.rec ↦ 944      Nat.rec ↦ 812
  Add.add ↦ 735       HAdd.hAdd ↦ 735     nthOptG ↦ 722
  HMul.hMul ↦ 537     Mul.mul ↦ 534       Bool.rec ↦ 528
  HSub.hSub ↦ 426     OfNat.ofNat ↦ 381   Sub.sub ↦ 377
  Option.rec ↦ 224    Neg.neg ↦ 196       NatCast.natCast ↦ 195
  idxGetG ↦ 142       Eq.rec ↦ 89         QR.neg ↦ 84
  Fold ↦ 83           sStepC ↦ 83         stdStep ↦ 82
  QR.mul ↦ 57         List.foldl ↦ 56     QR.add ↦ 55
  QR.le ↦ 50          QR.max ↦ 50         QI.iabs ↦ 42
  roundQI ↦ 40        Jet.eL ↦ 36
[reduction] unfolded reducible declarations (max: 1306, num: 20):
  Int.casesOn ↦ 1306 List.casesOn ↦ 944  Nat.casesOn ↦ 812
  Bool.casesOn ↦ 532  Nat.decEq ↦ 348    QR.n ↦ 318
  QR.d ↦ 293          Nat.cast ↦ 195     NNode.op ↦ 158
  evalStep._sparseCasesOn_1 ↦ 141       Option.casesOn ↦ 85
```

**首个 stuck 点**：`SJet.f (sRoot c549Cert ctxC sStepC)` 的结构投影 forced-whnf →
`sRoot` 展开 → `match Fold sStepC c549Cert.nodes []`；`Fold` 只折叠到 **83/93** 个节点
（`Fold ↦ 83`）即在默认深度 1000 撞墙。**这与 `F549` 的写法无关**：即使把 `F549` 写成
与证书 DAG 逐字同形，Fold 的深展开本身仍过不去。

### 2.3 Round 2（唯一一次 `simp only [...]`）：NO-GO，rc=1

`probes/C549AlignProbeB.lean` 证明体只有一行
`simp only [sRoot, Fold, sStepC, stdStep, idxGetG, nthOptG]`。`logs/ProbeB.out`：

```
C549AlignProbeB.lean:28:80: error: unsolved goals
⊢ (match Fold sStepC c549Cert.nodes [] with
      | some (r :: tail) => r
      | x => { f := fun x => ↑0, J := gridJetN (hRatN 0 …), X := dRat dZero, ok := ⋯ }).f
    x = F549 x
```

**首个 stuck 点**：`sRoot` 已成功展开为 match；但 `c549Cert.nodes` 是
`NLICert.nodes c549Cert`（未在 simp 集），simp 无法把它化成 `[]`/`_ :: _`，`Fold` 的方程
不触发。linter 明确报告 `sStepC`、`stdStep`、`idxGetG`、`nthOptG` 四个 simp 实参
**unused**（`logs/ProbeB.out` 尾部）。该尝试的 `[kernel]` 归约计数（部分）：
`Int.casesOn ↦ 241105`、`Int.rec ↦ 211751`、`Int.add.match_1 ↦ 103236`、
`HMul.hMul/Mul.mul ↦ 101475`、`Add.add ↦ 93223`、`QR.n ↦ 35978`、`QR.d ↦ 30369`、
`decide ↦ 18316`、`dite ↦ 18168`、`ite ↦ 16915`——**即使只是展开 cert 字面量，归约量已达 10⁵ 级**，
说明任何"在默认深度下把整条 `sRoot` 折成显式函数再比"的路线都不可行。

> 两轮上限已用尽，按工单停止；未做第 3 次 `simp only [..., c549Cert, piSJet, ...]` 尝试
> （见 §8 UNRESOLVED-1）。

### 2.4 A4-align 判词与 2D→6D 量级

**判词：A4-align 需要。** `rfl`/`change`/平方展开类"定义级对齐"在默认深度下不可行；
必须走 2D 已验证的 **positional fold**（字面位置 + `FoldP` + 生成 `FoldP_step` 链），
它在设计上避开了 `Fold` 的 93 层嵌套 whnf。

**2D 模板实测规模**（HEAD 行数）：

| 文件 | 行数 | 角色 |
|---|---:|---|
| `Wt0W/AlignKit2.lean` | 300 | `idxAt`/`PNode2`/`opIdx`/`posOk(B)`/`FoldP`/`FoldP_step`/`fStepPStd`（tags 0–6,8） |
| `Wt0W/Wt0AlignP.lean` | 3,944 | **264** 个 `pn_k` + 后缀表 `sp_k` + `g_k` 步引理 + `hfoldP`（`Eq.trans` 树，`:3541`）+ `hfoldP263`（`:3808`）+ `hfP` |
| `Wt0W/Wt0Instance.lean` | 853 | `f263`（`:363`）与实例数据 |
| `Wt0W/CellShare8.lean` | 557 | `sRoot_f263_share`（`:542`），任意 cert 共享的收口形态 |

2D = 264 节点 / 3,944 行生成 ≈ **14.9 行/节点**（含 `Eq.trans` 树与后缀表 def）。

**6D C549-1125 证书实测**（`work/py/parse_dag.py`，`logs/DAG_parse.log`）：
**93 节点**；tag 直方图 `{2:33, 4:25, 3:18, 1:7, 0:5, 5:2, 6:1, 7:1, 10:1}`
（add 33 / mul 25 / sub 18 / coord 7 / const 5 / inv 2 / sqrt 1 / pi-literal 1 / atan 1）。
根 = `0 - ((pi * 2⁻¹ + atan(arg)) + 1 * (0 - 1893/1000))`（`logs/DAG_root_tree.log`）。

**量级估计（[EST]，基于上面实测比例）**：

- **手写 6D kit：330–450 行**。`AlignKit2` 300 行逐字移植（`NNode2`→`NNode 6`、
  `Fin 3→Fin 6`、`JetD→Jet 6`）+ `fStepP6` 新增 **tag 10（`fun x => Real.arctan (A x)`）**
  + tag 7 pi literal 分支（`fun _ => Real.pi`，`opIdx` 规则 `a-1` 保留）；
  `sRoot_f_eqP`/`fold_map_fP` 是维数无关的，只改类型参数。
- **生成：1,200–1,800 行**。按 2D 的 14.9 行/节点 × 93 ≈ 1,390；6D 无 matan/tag 8，
  93 节点里只有 1 个 tag 7 与 1 个 tag 10，步引理更短，取 **1,300–1,700** 为中枢。
- **新增：证书 DAG 形 ↔ 显式 `F549` 的代数桥 ≈ 80–200 行（RECON 的 A4-align 估计未含此项）**。
  根因（本车道新钉死）：`FoldP` 的镜像必须与语义步 `S.f` **定义相等**，而 `stdStep` 的形状是
  `gStep` 的 AST 形状：`neg` 编成 `0 - x`、`1.893` 编成 `1 * (0 - 1893/1000)`、常数走
  `ℚ` 商再 cast；`F549`/`dihAtn`/`deltaX4` 是 Lean 源形状（`-(…)`、`(1893:ℝ)/1000`）。
  桥的形态 = `funext x` + 对 `arctan`/`sqrt`/`inv` 的参数用 `ring`/`norm_num` 逐步
  `congrArg`，把 `0 - X → -X`、`1 * Y → Y`、`ℚ cast → ℝ 字面量` 归一。
- **合计 A4-align ≈ 1,600–2,350 行（手写 330–450 + 生成 1,300–1,700 + 桥 80–200）**，
  全机械、无新数学；比 RECON 的 1,800–2,900 略低（6D 节点数 93 < 2D 的 264）。

**替代拆法（建议编排者考虑）**：先证 `(sRoot … sStepC).f = F549cert`（`F549cert` 按证书
DAG 形定义，`FoldP` 链直接 `rfl` 收口），再单独证 `F549cert = F549`（纯实函数代数桥，
与 Fold 机制解耦，可独立测时/复用）。

## 3. R3 — `atn2` 右半平面恒等（A2）

`probes/C549AlignProbeC.lean` 三个 example，**全部无 error**（`logs/ProbeC.out` 只有 R8a 一条 error）：

```lean
-- R3a: 公开引理原形
example (A B : ℝ) (hA : 0 < A) : atn2 A B = Real.arctan (B / A) :=
  p25w_atn2_eq_arctan hA

-- R3b: dihXf 的显式 arctan 比值形（A3 提供 hA）
example (x1 … x6 : ℝ)
    (hA : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.pi / 2 + Real.arctan ((-(deltaX4 x1 x2 x3 x4 x5 x6)) /
        Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  unfold dihXf
  rw [p25w_atn2_eq_arctan hA]

-- R3c (A1 补充): dihY 平方展开
example (y1 … y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 =
      dihXf (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by
  rfl
```

- **rewrite/defeq 路径**：R3a 直接项；R3b `unfold dihXf` 后 `rw [p25w_atn2_eq_arctan hA]`
  **直接闭合**——两侧此后逐字同为
  `Real.pi / 2 + Real.arctan ((-(deltaX4 …)) / Real.sqrt (4 * x1 * deltaX …))`，
  不需要 `ring`/`field_simp`/除法-逆元换算（`dihXf` 与目标都写 `/`）。R3c 是 `rfl`。
- **rc**：三个 example 均无 error；文件 rc=1 仅由同文件 R8a 引起。
- 备注：`dihXf` 的 `atn2` 参数序是 `atn2 (sqrt …) (-(deltaX4 …))`，与引理 `{A B}` 的
  `arctan (B/A)` 方向一致（A=sqrt，B=-(deltaX4)），无需交换。

## 4. R8 — LP 注册表查找归约

同一探针文件 `probes/C549AlignProbeC.lean`（为省编译预算与 R3 合并）：

- **R8a NO-GO**：`simp only [Kepler.Assembly.lpIneqLookup, Kepler.Assembly.lpIneqLookupAux]`
  只剩 `lpIneqLookupAux lpIneqTable "5490182221" = some lpIneqStatement_089`；
  `lpIneqTable` 不在 simp 集，表不展开，`lpIneqLookupAux` 的方程不触发
  （linter：`lpIneqLookupAux` unused）。修复只需把 `lpIneqTable` 加进 simp 集（未再试，预算）。
- **R8b GO**：`by rfl` 直接过（**不用 `decide`**）。kernel 归约计数：
  `String.decEq ↦ 90`、`lpIneqLookupAux ↦ 90`、`List.rec ↦ 8513`、`List.casesOn ↦ 5260`；
  文件 wall 4.81 s（含两个重 import 的底噪），peak RSS 5.91 GB。
- **结论**：最终 `Nli.lean` 接线用
  `rw [show lpIneqLookup "5490182221" = some lpIneqStatement_089 from by rfl]`（或直接 `rfl`）
  可行；**不要**用 `simp only [lpIneqLookup, lpIneqLookupAux]`，也不要用 `by decide`
  （`Option Prop` 无可计算 `DecidableEq`，与 RECON 一致）。

## 5. R7 — 4.32 工具链分叉证据

三次单文件编译（4.32.2 + `.lake-432` 池；源文件是主仓同名文件的逐字节副本，
SHA 见 `SHA256SUMS`；`probes/r7_src/`）：

| 目标 | rc | 首个失败（`logs/R7_*.out` 原文） |
|---|---|---|
| `AtanN.lean` | 1 | `:20:0: error: object file '…/.lake-432/build/lib/lean/Kepler/Text/TaylorSecond/NLI6/Sem.olean' of module Kepler.Text.TaylorSecond.NLI6.Sem does not exist` |
| `Sound.lean` | 1 | `:25:0: error: object file '…/NLI6/Steps.olean' of module Kepler.Text.TaylorSecond.NLI6.Steps does not exist` |
| `Cell6.lean` | 1 | `:17:0: error: object file '…/NLI6/Sound.olean' of module Kepler.Text.TaylorSecond.NLI6.Sound does not exist` |

- **不是 Mathlib API 失败，是 NLI6 olean 闭包缺失**：`.lake-432/build/lib/lean/Kepler/Text/TaylorSecond/NLI6/`
  整个目录不存在（0 个 olean；`.lake` 4.36 池有 42 个）。
- 静态旁证（无需编译）：4.32 Mathlib 池**有** `Mathlib/Analysis/SpecialFunctions/Trigonometric/ArctanDeriv.olean`
  及其源码 `ArctanDeriv.lean`；`Real.pi_gt_d20`/`pi_lt_d20`（`Analysis/Real/Pi/Bounds.lean`）、
  `arctan_lt_pi_div_two`、`neg_pi_div_two_lt_arctan`（`…/Arctan.lean`）、
  `monotoneOn_of_deriv_nonneg`（`Analysis/Calculus/Deriv/MeanValue.lean`）、
  `differentiable_arctan`（`…/ArctanDeriv.lean`）均在 4.32 源码中存在。
  因此 AtanN 的 Mathlib 依赖**未发现** 4.36-only 面；但"4.32 下真能编过"未被测试
  （被 Sem/Steps/Sound 的 import 墙挡住）。
- **工具链分叉裁决含义**：4.32 路线必须先重建 NLI6 闭包（`Sem`→`Steps`→`Sound`→`Cell6`，
  以及 AtanN 所需链）的 4.32 olean，才能测 API；当前 4.36 池里编好的 NLI6 olean 不能被
  4.32 二进制使用（版本不同）。本车道不裁决，只给上述证据。

## 6. `#print axioms` 口径

- 本车道探针全部是 **`example`（匿名声明）**，`#print axioms` 无名字可打；R1 两轮均
  **失败（无证明项）**，不存在可审计项。
- R3 的证明项是**对既有定理 `Kepler.Text.p25w_atn2_eq_arctan` 的直接引用**；该引理在 4.36 Text 锥。
  同族（私有副本）的既有审计样例：`docs/archive/lane-archives/la1-bimport-w1/logs/ax-la16-base.log`
  记 `Kepler.Text.atn2_eq_arctan_div_p16` = `[propext, choice, Quot.sound]`（标准三）。
- R8b 是 `Eq.refl` 经 kernel 归约：不引入任何公理。
- 探针源中 `axiom`/`sorry`/`admit`/`native_decide` 的命令行计数 = **0**；
  `set_option maxRecDepth` 命令 = **0**；仅 `set_option diagnostics true`（诊断用，允许）
  ——`logs/forbidden_scan.log` 原文。
- **形式化 `#print axioms` 未跑**：6 个编译探针预算已用尽（停止条件），且匿名 `example`
  需先改成命名 `theorem` 才能打。若编排者要补一次正式审计，最小代价 = **1 次单文件编译**：
  把 `probes/C549AlignProbeC.lean` 的 R3b/R8b 命名后加 `#print axioms`（预期
  R3b = 标准三 ∪ `p25w_atn2_eq_arctan` 的公理集；R8b = 空）。这是本车道唯一的
  "交付口径缺口"，不是证明缺口。

## 7. 交付物

| 路径 | 内容 |
|---|---|
| `probes/C549AlignProbeA.lean` | R1 round 1（`rfl`，含 `dihAtn`/`F549` 定义） |
| `probes/C549AlignProbeB.lean` | R1 round 2（`simp only [...]` 唯一一次） |
| `probes/C549AlignProbeC.lean` | R3a/b/c + R8a/b（合并编译） |
| `probes/r7_src/…/{AtanN,Sound,Cell6}.lean` | R7 的 4.32 编译输入（与主仓逐字节同，SHA 见 `SHA256SUMS`） |
| `logs/Probe{A,B,C}.{log,out,time}` | 每 probe 的 rc/wall/RSS + 完整 error/diagnostics |
| `logs/R7_*432.{log,out,time}` | R7 三次 4.32 编译的 rc/首个 missing |
| `logs/DAG_parse.log` | 93 节点、tag 直方图、根节点 id、深度 |
| `logs/DAG_root_tree.log`、`logs/DAG_node85_tree.log` | 证书根 / `atan` 参数子树的完整 AST（`0 -`/`1 * (0 - 1.893)` 编码证据） |
| `logs/forbidden_scan.log` | 禁用命令扫描（0）与允许的 `set_option diagnostics` |
| `logs/git_status_end.log` | 主仓收工 `git status` = 0 行、HEAD |
| `work/compile436.sh`、`work/compile432.sh` | 4.36 / 4.32 单文件岛协议 + guard 包装 |
| `work/baselp.txt`、`work/baselp432.txt` | 两套 LEAN_PATH |
| `work/py/parse_dag.py`、`work/py/print_tree.py` | 证书 DAG 解析/打印（只读、`python3 -I`） |
| `SHA256SUMS` | 全交付物哈希；`find -type l` = 0 |

复现：把 `probes/C549AlignProbe{A,B,C}.lean` 拷到 4.36 岛根，跑
`work/compile436.sh …`；把 `probes/r7_src` 拷到 `/tmp/.../island432src`，跑
`work/compile432.sh …`。**不需要**改主仓。

## 8. UNRESOLVED（需编排者/用户裁决或后续车道）

1. **R1 第 3 次 `simp only` 是否值得**：round 2 的 stuck 点是 `c549Cert.nodes` 不透明；
   把 `c549Cert`（及 `piSJet`）加进 simp 集是否能把 Fold 推完，未测（两轮上限 + 预算）。
   但 `[kernel]` 计数已达 10⁵ 级，A4-align（FoldP）仍是主路线。
2. **A4-align 量级是 [EST]**：1,600–2,350 行（含新发现的"DAG 形 ↔ 显式 `F549`"代数桥 80–200 行），
   以 2D 实测比例外推；实际生成器/桥的行数需 G1 立项时再核。
3. **R7 的 API 面未测**：4.32 路径在 NLI6 olean 闭包缺失处即断；静态看 4.32 Mathlib 已有
   AtanN 所需引理，但"重建闭包后在 4.32 真编过"未验证。
4. **`#print axioms` 未跑**（匿名 `example` + 6 探针预算用尽）；补一次命名审计即可，见 §6。
5. **R8a 修复路径未验证**：`simp only [lpIneqLookup, lpIneqLookupAux, lpIneqTable]` 预期可过，
   但未编译；R8b 的 `rfl` 已是可用路径，故不阻塞。
