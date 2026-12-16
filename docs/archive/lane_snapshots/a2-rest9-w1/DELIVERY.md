# DELIVERY — Lane A2-W1：nli rest 9（QITNPEA 3725403817）超越粘合波

> 2026-10-23。车道工作区 `/tmp/a2-rest9/repo/lean`（基线 75dbef35）。
> **零 git 操作；主仓 tracked 文件零改动**（克隆内仅新增未跟踪 scratch：
> `Kepler/A2QITNPEAGlue.lean`；探针件已清场）。
> 产出四件套 + 附件均在本目录：`Glue.lean`、`RUNBOOK-G4.md`、`DELIVERY.md`（本文）、
> `APPLY-DRAFT.md`、`QITNPEA3725403817-prog-nodes.md`、`appendix-sanity.py`。

## 0. 验证摘要

| 检查 | 结果 |
|---|---|
| `lock_build nice -n 19 lake build Kepler.A2QITNPEAGlue`（工作区克隆） | exit 0（8725 jobs 含依赖重放） |
| `#print axioms A2Rest9W1.iteTree_eq_atn2` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms A2Rest9W1.evalReal_eq_dihY` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms A2Rest9W1.nliRestQITNPEA3725403817_slot` | `[propext, Classical.choice, Quot.sound]` |
| 禁词扫描（`grep -in "sorry\|admit\|native_decide" Glue.lean`） | 零命中（含注释） |
| `git status --porcelain`（车道克隆） | 仅 `?? Kepler/A2QITNPEAGlue.lean`，零 tracked 改动 |
| 数值对证（Python，`appendix-sanity.py`） | 464 点全部 **0.0** 误差（见 §4） |
| Glue 内 Base 三 defs 与库内 Base.lean 逐字节比对（Python 正则提取） | `MkExpr` IDENTICAL / `Box` IDENTICAL |
| 前提槽形状 | 与库内 `Kepler.Interval.Cases.CQITNPEAx3725403817_pos` 签名逐字一致（Base 头注释 + 顶模块 :2803 实读） |

## 1. 三分类

### 1a. 粘合件已闭合（全部标准三公理，无占位体）
1. **桥引理** `A2Rest9W1.iteTree_eq_atn2`：证书表达式的三分支 ite 树
   （`if |−A|−S<0 → arctan(−A/S)；else if 0−(−A)<0 → B/T−arctan(S/(−A))；
   else if −A−0<0 → −(B/T)−arctan(S/(−A))；else B`，其中 B/T 以泛型变量进入保证
   dyadic cast 无关性）= `atn2 S (−A)`。证明：`unfold atn2` + 三层 `split` +
   `if_pos/if_neg` + `4 * Real.arctan 1 = Real.pi`（`Real.arctan_one` + ring）。
   逐分支与 `atn2 x y`（SphereKit.lean:37）对表——**无语义差**。
2. **evalReal 恒等式** `A2Rest9W1.evalReal_eq_dihY`：
   `(CQITNPEAx3725403817Expr).evalReal ρ = 39/25 − dihY (ρ 1) … (ρ 6)`（对任意 ρ）。
   证明：`dsimp only [Expr, MkExpr, IExpr.evalReal, transReal]` +
   `simp only [Dyadic.toReal_int, Int.cast_ofNat, Int.cast_one, Int.cast_zero]`
   （⚠ `Int.cast_one` 必须在列——`⟨1,0⟩` 的 cast 只走它，见 §5 探针记录）+
   `rw [iteTree_eq_atn2]` + `unfold dihY dihXf deltaX deltaX4` +
   `simp only [4*arctan 1 = π]`——此后两侧**定义即相等**（发射器保留了 deltaX/deltaX4
   的项序，无需 ring_nf）。dihY 按 Lean 定义展开 =
   `π/2 + atn2 (√(4·x1·deltaX x…)) (−(deltaX4 x…))`，x_i := ρ i * ρ i。
3. **端点嵌入**（Glue.lean §3 内联，`fin_cases i` + 逐维 `show` 字面 DInterval +
   `Dyadic.toReal_def` + `norm_num` + `linarith`，A1 雷区 #382/#383/#386 手法全数复用）：
   - dim0（hminus 槽，prog 不读）：`1.2 ≤ hminus < 1.3`（mi_hminus_prop）∈
     [322122547·2⁻²⁸, 348966093·2⁻²⁸]；
   - dim1：2hminus ≥ 2.4 > 2576980377·2⁻³⁰；2hplus = 2.6508（`norm_num [hplus]`）
     ≤ 711568707·2⁻²⁸ = 2.6508000009；
   - dims 2/3/5/6：2 ≤ y_i；y_i ≤ 2hminus < 2.6 < 2791728743·2⁻³⁰；
   - dim4：2 ≤ y4；2.1 ≤ 2254857831·2⁻³⁰ = 2.1000000006。全部外扩方向正确。
4. **终局形状** `A2Rest9W1.nliRestQITNPEA3725403817_slot`：前提槽代入 →
   `boxMem` 七维嵌入 → `_pos` → 恒等式改写 → `0 < 39/25 − dihY …` → `dihY … < 1.56`
   （39/25 = 1.56 精确，`norm_num`）。**bank 陈述的全部门（12 条盒前件）逐条消费，
   无前提缺口。**

### 1b. 卡桥（显式前提槽 + 上游阻断，均已具名）
1. **唯一前提槽**：`QITNPEA3725403817_pos : ∀ ρ : Fin 7 → ℝ,
   boxMem CQITNPEAx3725403817Box ρ → 0 < (CQITNPEAx3725403817Expr).evalReal ρ`
   （显式具名 Prop 假设，**非占位体**）。代入件 = 库内
   `Kepler.Interval.Cases.CQITNPEAx3725403817_pos`（顶模块 :2803，`bb_soundG` + 内核
   decide 叶），一行代入即闭（`APPLY-DRAFT.md` 给了那一行）。
2. **上游阻断**：`Kepler.Interval.CertG` 当前编不过（两枚 TM demo `decide = false`，
   CertG.lean:248/:420）——挡住 Base → 2775 分片 → `_pos` 的整条依赖链。根因 =
   CertTM 语义演进（尤其 SF-42 3e8cdca6 换 sqrt 证书源）后 demo 参数未重烤，且该次
   提交明确把 CertG/Cases 排除在默认构建闭包外（已知尾波债）。修复方案/先例/兜底见
   RUNBOOK-G4 §1。**这是 W2 的第 0 步。**

### 1c. 疑似假陈述
**无。** 陈述保真对账（逐前提）：
- HOL 原文 ineq.hl:1221：`all_forall [(&2*hminus,y1,&2*hplus); (&2,y2,&2*hminus);
  (&2,y3,&2*hminus); (#2,y4,#2.1); (&2,y5,&2*hminus); (&2,y6,&2*hminus)]
  (dih_y y1…y6 < #1.56)`；
- Lean `bank_QITNPEA3725403817`（PackingAuto21.lean:498）与上者逐前提一致；
- Assembly.lean:733-739 rest 9/62 骨架引用同一 bank 定义，docstring 与本波事实相符
  （唯"本仓无证书件"一句已过时——分片源在库，见 RUNBOOK §0）；
- 方向校验：证书证 `0 < 39/25 − dihY` ⟺ `dihY < 39/25 = 1.56`，与 bank 同向；
  prog 恒等式的方向经 Python 双独立实现（栈机求值 vs SphereKit 公式）对证，无反向。
- A1 交付书 §6 的两处小勘误（不影响操作）：叶数应为 964,984（非 964,792）；
  上界 2254857831·2⁻³⁰ 挂在 dim4（y4），非 y5。

## 2. prog 节点 ↔ kit 支持对照（结论：无缺口）

| prog 节点 | 全树计数 | emit_lean.py 支持 | Lean 侧落点（实测） |
|---|---|---|---|
| push_var | 500 | v1 原生 | `IExpr.var`，evalReal → `ρ i`；**var 0（hminus 槽）全树未引用** |
| push_const | 18 | v1 原生 | `Dyadic.const ⟨m,e⟩`，全部 e=0 |
| add / sub / mul / neg | 91 / 60 / 354 / 23 | v1 原生 | evalReal 逐点 |
| div | 6 | v1 原生（out 域仅区间层用） | evalReal = 纯实除法 |
| abs | 1 | v1 原生 | `Real.abs` |
| **ite** | 3（嵌套深 3） | v1 原生 | `if c.evalReal < 0 then t else e`——与 atn2 三分支**逐臂同构** |
| **atan** | 7 | v2 `--bbg`（TRANS_KIND atan→arctanK，(N,out) 阶梯） | `.trans .arctanK`：闭式 atan(1)×4 处 N=1024，变量 atan×3 处 N=12；evalReal 定义性 = `Real.arctan` |
| **sqrt** | 4 | v2 sqrt 槽参数（`--fill`/`--bbg` 注水） | `.sqrt e s₁ s₂`，evalReal **丢弃证书槽** = `Real.sqrt` |

- 支持面依据：emit_lean.py 头注 v1 scope（push_var/push_const/add/sub/mul/neg/abs/div/ite）
  + v2（sqrt/atan/sin/cos/ln）+ `TRANS_KIND = {"atan": "arctanK", …}`；
  且**库内既有发射产物本身即存在性证明**（2,777 文件已 tracked，头注释 prec 64 bb_arb）。
- **结论：本 case 无 kit 不支持节点；无 N2 式 hybrid 补丁需求**（N2 的 `_hybrid_sin` 是
  sin 覆盖缺口专属；本 case 的 atan 覆盖 (−1,1) 全域，闭式 atan(1) 直取）。
- ite/atan 主值圈风险核查：见 §3 与附件 `QITNPEA3725403817-prog-nodes.md`。
  盒内**仅 atn2 第 1 分支活跃**（400/400 采样 |Δ4| < √(4x1Δ)），但恒等式按全分支
  对臂证明，不依赖活跃性。

## 3. 与 prog 语义的对证（任务书 2.1 的"对证"清单）
1. ite 分支条件：prog 的三重 ite 是 atn2 的规范化编码（条件各差一个 `−0/sub_lt_zero`/
   `abs_neg/neg_pos` 层），Glue 桥引理逐臂消解——**语义一致，无分歧**。
2. atan 主值圈：prog 的 atan 节点全是主值 `Real.arctan`；atn2 的 π/2/π 平移全部由
   分支结构显式承担（then2/then3/else3），不存在隐式主值回卷——**无圈风险**。
3. dihY 展开 vs prog 运算树：Python 双实现对证（§4）逐点相等；Lean 侧 unfold 后
   `simp only [hpi]` 即闭，说明发射器逐字保留了 deltaX/deltaX4 体——**无分歧**。
4. hminus 维：case JSON 的 7 维盒把 hminus 作为第 0 变量，但 prog 全树不引用 var 0
   （notes "choice const hminus: 特征方程丢弃，按外扩盒 [6/5,13/10] 处理"）；粘合时
   直接以常量 `hminus`（mi_hminus_prop 给界）占位 dim0——**一致**。

## 4. 数值 sanity（任务书 2.4；脚本 = `appendix-sanity.py`，Python 3 标准库）
- 方法：解析库内 Base.lean 的 `MkExpr` 项为表达式树，按 `IExpr.evalReal` 语义求值
  （ite 以 `cond < 0` 分支、div/sqrt/trans 的域外字段丢弃、const = m·2^e）；
  独立实现 dihY（SphereKit 公式：π/2 + atn2(√(4x1Δ), −Δ4)，x_i = y_i²）；
- 结果：盒内均匀随机 400 点（seed 42，dim0 ∈ [1.205,1.295]，dims1-6 内点）+ 64 角点
  （盒端点 ±1e-9 收缩），max |prog − (39/25 − dihY)| = **0.000e+00**（浮点逐位一致）；
- 分量级：A_expr = deltaX4(y²)、sqrt 实参 = 4·y1²·deltaX(y²) 在全部探针点精确相等；
- 分支普查：盒内 100% 落 atn2 第 1 分支（|Δ4| < √(4x1Δ)）⇒ 盒内 dihY ∈ (π/4, π/2)，
  与命题余量一致（1.56 = π/2 − 0.0108）。

## 5. 本波新雷区（W2/W3 注意）
- **R1（最高优先）**：CertG.lean:248/:420 两枚 demo `decide = false`（详见 RUNBOOK §1）；
  主仓 tracked 树在当前状态下**任何** import CertG 的构建都会死在第一步，不止本 case。
- **R2**：`Dyadic.toReal ⟨1,0⟩` 的 cast 归约只吃 `Int.cast_one`（`Int.cast_ofNat` 对
  字面 1 不点火，对 39/25/4/2/0 则点火）——恒等式 simp 集必须含两者；漏掉时 rw 匹配
  失败，报错形似"pattern not found"但根因是 cast。
- **R3**：`norm_num` 会把目标里的 `Real.arctan 1` 直接折叠成 `Real.pi/4` 并重排
  A 多项式——恒等式**先 rw 桥引理、后（仅端点嵌入处）norm_num**，顺序反了桥匹配即碎。
- **R4**：Task 书发射命令的 `--name` 选项不存在；模块名由 out.lean basename 决定
  （RUNBOOK §2）。
- **R5**：Glue 的 Base 三 defs 副本与真 Base 同名——落库时**必须删副本、恢复真 import**
  （APPLY-DRAFT 第 1 步），否则与分片 import 冲突（duplicate declaration）。
- **R6**：顶模块 `_pos` 的公理审计要等 2,775 分片建完才能跑（顶模块自带
  `#print axioms`，日志 grep 即得）；本波只验证了粘合件三引理。
- **R7**：A1 交付书 §6 的"y5 上界 2254857831·2⁻³⁰"系 dim4/y4 之误；以 Base.lean Box 为准。

## 6. 给 W2（G4 发射/构建波）的接口注记
1. 你的第 0 步不是发射，是 **RUNBOOK §1 的 CertG 补丁**（选项 A 重烤 / 选项 B 删 demo 链）。
2. 发射可跳过：库内 2,777 文件即证书（RUNBOOK §0 四条证据）；重发射 CLI 事实也在 §2。
3. 构建/回灌/落库照 RUNBOOK §3–§5；落库改动 = APPLY-DRAFT 的两文件四处。
4. 本波粘合件对你**零改动可用**：Glue.lean 里要动的只有头注声明的那两处落库编辑
   （删副本 + 恢复 import），引理与终局定理逐字保留；前提槽由
   `Kepler.Interval.Cases.CQITNPEAx3725403817_pos` 一行代入。
5. 完工后请在 Assembly 侧跑 `#print axioms Kepler.Assembly.nliRestQITNPEA3725403817`
   留档（期望标准三；其公理闭包 = 粘合件标准三 + 分片树 decide 闭包）。
