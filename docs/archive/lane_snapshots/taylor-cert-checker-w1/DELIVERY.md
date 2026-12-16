# DELIVERY — `taylor-cert-checker-w1`（TaylorCert 通用局部检查器）

> 车道 `taylor-cert-checker-w1`（2026-12-02；Lean 4.32.2，单 lean，无子 agent）。
> 工作目录 `/tmp/taylor-cert-checker-w1/`；快照
> `~/c17_backup/lane_snapshots/taylor-cert-checker-w1/`。
> **主仓 tracked 零改动**；未跑 `lake build` / `auto_gate.sh` / 地图仪器；
> 零新增 `axiom` / `sorry` / `admit` / `native_decide`；不改陈述 / FQN。
> 池：主仓 `.lake/build/lib/lean/Kepler` 的 APFS 克隆（`cp -Rc`，0 symlink），
> `LEAN_PATH` = 克隆 overlay 第一 + 主仓 lake 其余 entry；单文件 `-o` 岛编译。

---

## §0 判词

**Variant A（仿射，HOL `m_taylor_interval` 同形）为主验收：** 数据模型、checker、
负控与 toy 全部落成；`tmCheckA_sound` = **标准三、零 `sorryAx`**（`propext`,
`Classical.choice`, `Quot.sound`）。Hessian **全箱**包含放在 `ValidA` hypothesis，
checker 只核结构/算术（T1 SPEC_NOTE §A/§B 的硬约束）。

**Variant B（二次点中心 + 余项区间）保留为第二对象**，按用户 2026-12-02 的
T1 裁决在卡上标 **`NO-COUNTERPART`**：HOL 的 `m_taylor_interval` 多项式部分
是**一次（仿射）**，二阶只进余项（`multivariate_taylor.vhl:737-743,1290-1296`）；
二次多项式 + 三阶余项是**新对象**，不是「HOL 同形」。`tmCheck_sound` 同样
**标准三、零 `sorryAx`**。

**数字**：7 个纯新增文件 / **1,388 行**；全部 RC=0；每个模块 type checking
7.24–182 ms（含 `decide` 证书回放）、wall 4.52–5.58 s（其中 import ≈3.3 s）、
峰值 RSS 5.74–5.81 GB、olean 211 KB–711 KB。**6D 真实叶**的每叶字节/墙钟
本车道无数据（UNRESOLVED，见 §7 G8）。

---

## §1 对象与依据

- 章程：`docs/taylor-cert-layer.md` §4.1/§5；`docs/priority-queue.md` 文件头
  （2026-12-02 用户定调 TaylorCert）。
- **HOL 算术口径**：`~/c17_backup/lane_snapshots/taylor-cert-hol-t1-w1/SPEC_NOTE.md`
  §A/§B + `PARITY_CARD.md`（`taylor-cert-hol-t1-w1` 收线件，2026-12-02）：
  - `m_cell_domain`（`multivariate_taylor.vhl:1175-1177`）：`lo_i ≤ c_i ≤ hi_i`，
    `max(c_i−lo_i, hi_i−c_i) ≤ w_i`；
  - `m_lin_approx`（`:33-36`）：`f(c) ∈ f_int`、`∂_i f(c) ∈ g_int_i`（**点**区间）；
  - `second_bounded`（`:2407-2410`）：`∀x∈[lo,hi], ∂²_{j,i}f(x) ∈ H_int[i,j]`
    （**全箱**）；
  - pass：`0 < f_int.lo − (Σ_i w_i|g_int_i| + err/2)`，
    `err = Σ_i w_i(w_i|H_int_ii| + 2Σ_{j<i} w_j|H_int_ji|)`，
    `err/2` 精确 `1/2`（`informal_taylor.hl:49,135-141`）。
- 机制复用：`Kepler.Text.TaylorSecond.NLI6.Jet6/Sem`（已落库）——
  `Jet` 满矩阵 + `Jet.eL` 对称取子、`dSum2`/`dErr`/`dInfl`/`dSlackOk`、
  `HOL2JetN`（`e_mem` 全箱）、`slack_of_checkN`、`pos_of_slackN`。
- 参考资产（未落库，只读）：`ox-hol-faithful-engine-w1` 的
  `leafCheckWith`/`leafBound_soundWith`/`QBox.adaptiveSplit`；
  `t11-deriv-cert-channel-w1` 的 `iaStep_sound`/`iaFold_sound` 局部区间算术模式。

---

## §2 数据模型（纯新增，`lean/Kepler/Text/TaylorCert/`）

### 2.1 Variant A（主验收，`Affine.lean`）

```lean
structure AffineData (n : Nat) where
  c : Fin n → QR       -- 中心（有理，checker 核 lo≤c≤hi）
  w : Fin n → QR       -- 证书半宽（checker 核 0≤w ∧ max(c-lo,hi-c)≤w）
  fint : QI            -- f(c) 点包含
  gint : Fin n → QI    -- ∂ᵢf(c) 点包含
  Hint : Fin n → Fin n → QI  -- 全箱 Hessian 包含（满矩阵存储；只读下三角）
```

与 SPEC_NOTE §A 逐项对应：

| SPEC 字段 | 本实现 | 由谁核 |
|---|---|---|
| `lo[6],hi[6]` | `Box.lo/hi : Fin n → QR` | `Box.check`（`lo_i ≤ hi_i`） |
| `c[6]` | `AffineData.c` | `centerOk`（`lo_i ≤ c_i ≤ hi_i`） |
| `w[6]`（`w_i ≥ 0`） | `AffineData.w` | `widthOk`（`0 ≤ w_i` ∧ `max(c−lo,hi−c) ≤ w_i`） |
| `f_int` | `fint` | `ValidA.f_mem`（语义） |
| `g_int[6]` | `gint` | `ValidA.g_mem`（语义） |
| `H_int[21]`（下三角） | `Hint`（满矩阵，`Jet.eL` 取对称下三角） | `ValidA.h_mem`（**全箱**语义） |
| `pp`/base-200 元数据 | **无** | 格式缺口 G1 |
| 分裂路径/父箱 | **无** | 格式缺口 G2 |

`ValidA`（生成器声明，checker 不证）：

```lean
structure ValidA (f) (B) (d : AffineData n) : Prop where
  f_mem  : d.fint.toQI.mem (f d.cR)
  g_mem  : ∀ i, (d.gint i).toQI.mem (partial1 i f d.cR)
  h_mem  : ∀ x ∈ B.toSet, ∀ i j (hij : j ≤ i),
             (d.Hint i j).toQI.mem (partial2 j i f x)   -- 全箱，HOL second_bounded
  diff2c : ∀ x ∈ B.toSet, ContDiffAt ℝ 2 f x
```

**点 Hessian + 全局 Lipschitz 没有作为免费假设**：本 lane 不提供该通道；
若 Phase 1 采用 SPEC §B(b) 的「点值 + 三阶界」，必须把它作为**新的 `Valid`
字段**显式加入（届时 `h_mem` 由该字段 + Taylor 定理重证），不得让 checker
从点数据推出全箱界。

### 2.2 Variant B（第二对象，`Expr.lean`/`Box.lean`/`Data.lean`）

- `Expr α`：抽象多项式表达式（`atom | const | add | sub | mul | neg | scale`），
  `Expr.eval : (α → QI) → Expr α → QI` 精确区间求值；
  `Expr.Sem : (α → ℝ) → Expr α → ℝ` 实语义；
  `Expr.eval_sound`：原子包含 ⇒ 求值区间包含实语义。
  **checker 不依赖具体 `f`**：它只回放 `Expr` 树。
- `Atom n`：`val | grad i | coord i | hess i j | rem`。
- `TaylorData n`：`c : Fin n → QR`、`v/g/h : QI`、`rem : QI`。
- `taylorExpr : Expr (Atom n)` = `v + Σ gᵢ(xᵢ−cᵢ) + ½ΣΣ hᵢⱼ(xᵢ−cᵢ)(xⱼ−cⱼ)`；
  `TaylorData.taylor2` = 同一多项式的真实导数版（`List` 同序）。
- `Sem_taylorExpr`：`Sem σ taylorExpr = taylor2`，`σ` 为证书原子逐点赋值。
- `Valid`：`center_mem`、`val_mem`、`grad_mem`、`hess_mem`、`rem_mem`
  （`rem_mem : ∀x∈B, rem.mem (f x − taylor2 f x)`）。
- **链的表示**：`taylorExpr` 的每个节点就是一步 `op`（系数 = `const` 的 `QR`，
  界 = `Expr.eval` 在该节点的精确 `QI`，结论 = 根节点的 `lower` + `Cert.lb`）。
  `tmCheck` 在内核中重算整棵树（比「信任生成器的中间值」更强）。
  展平的 step list 未物化（格式缺口 G4）。

---

## §3 Checker

### 3.1 `tmCheckA`（HOL 同形，主验收）

```lean
def tmCheckA (cert : CertA n) : Bool :=
  cert.box.check && centerOk cert.box cert.data && widthOk cert.box cert.data &&
  intervalsOk cert.data && dSlackOk cert.data.w (AffineData.toJet cert.data)
```

- `intervalsOk`：`f_int`、`g_int_i`、以及 `H_int` 的**读取下三角项**端点非降。
- `dSlackOk w X = (dInfl w X).lt X.v.lo`（已落库 `Jet6.lean:89`）。
  `dInfl = dSum2 + dHalf * dErr`，其中
  `dSum2 = Σ_i w_i |g_i|`、`dErr = Σ_i Σ_j w_i w_j |eL i j|`（`Jet6.lean:62-80`）。
  `eL` 把满矩阵对称化：对角计一次、每个非对角项在 `(i,j)` 与 `(j,i)` 各计一次
  ⇒ 系数恰为 `2`，即 SPEC 的三角公式；`dHalf` = 精确 `1/2`
  （`toQ_dHalf`）。这与 `pos_of_slackN`/`dInfl` 的 HOL 口径一致（SPEC §B.4）。
- **不核**：`H_int` 是否含真值（语义，在 `ValidA.h_mem`）；`f_int/g_int` 是否
  含真值（在 `ValidA.f_mem/g_mem`）；上三角死字段（见 G3）。

### 3.2 `tmCheck`（Variant B）

```lean
def tmCheck (cert : Cert n) : Bool :=
  cert.box.check &&
  (cert.data.rem.lo).le (cert.data.rem.hi) &&
  (cert.lb).le (finalI cert).lo &&
  dZero.lt cert.lb
```

- `finalI cert = Expr.eval env (taylorExpr + rem)`，`env` 把 `coord i ↦ [lo_i,hi_i]`、
  其余原子 ↦ 证书区间。
- `lb` 是生成器声明的下界；checker 核 `lb ≤ 根区间 lower` 且 `0 < lb`。

---

## §4 Soundness

### 4.1 `tmCheckA_sound`（主验收）

```lean
theorem tmCheckA_sound {f} {cert : CertA n}
    (hV : ValidA f cert.box cert.data) (hck : tmCheckA cert = true) :
    ∀ x ∈ cert.box.toSet, 0 < f x
```

证明路径：解码结构检查 → 由 `centerOk`/`widthOk` + `Box.abs_sub_le_width` 得
`hw : |x_i − c_i| ≤ w_i`；由 `Box.convex_combo` 得 `hconv`（盒凸性）；
把证书装成 `HOL2JetN B.toSet cR wQ f`（`v_mem/g_mem/e_mem/diff2c` 来自 `ValidA`）；
`JetEqN` 是 `rfl`/`cases`；`slack_of_checkN` 把数据 `dSlackOk` 转成语义
`0 < slackN`；最后 `pos_of_slackN`（已落库的 HOL `check_cell` pass 终端）。
**Hessian 全箱包含的唯一承重点 = `ValidA.h_mem`**；`pos_of_slackN` 里的
`partial2_comm`（`Basic.lean:83`）用 `diff2c` 处理 `j > i` 的对称项。

### 4.2 `tmCheck_sound`（Variant B）

```lean
theorem tmCheck_sound {f} {cert : Cert n}
    (hV : TaylorData.Valid f cert.box cert.data) (hck : tmCheck cert = true) :
    ∀ x ∈ cert.box.toSet, 0 < f x
```

对每个 `x` 取原子赋值 `σ`（`val ↦ f c`、`grad ↦ ∇f(c)`、`coord ↦ x`、
`hess ↦ ∇²f(c)`、`rem ↦ f x − T₂(x)`），`Expr.eval_sound` 给出根区间含
`Sem σ = T₂(x) + (f x − T₂(x)) = f x`；`0 < lb ≤ 根 lower ≤ f x`。
`Valid` 的 `rem_mem` 是唯一分析性义务（Phase 1 pilot 负责）。

### 4.3 公理审计（原文见 `logs/`）

| 定理 | `#print axioms` |
|---|---|
| `tmCheckA_sound` | `[propext, Classical.choice, Quot.sound]` |
| `tmCheck_sound` | `[propext, Classical.choice, Quot.sound]` |
| `tmCheck_holds` | `[propext, Classical.choice, Quot.sound]` |
| `Toy.toySound1` | `[propext, Classical.choice, Quot.sound]` |
| `Toy.affineSound1` | `[propext, Classical.choice, Quot.sound]` |
| `ToyTrans.atanSound` | `[propext, Classical.choice, Quot.sound]` |
| `ToyTrans.quadSound` | `[propext, Classical.choice, Quot.sound]` |
| `Toy.forgedPass_notValid` | `[propext, Classical.choice, Quot.sound]` |
| `Toy.narrowHintA_notValid` | `[propext, Classical.choice, Quot.sound]` |
| `ToyTrans.atan_rem_bound` | `[propext, Classical.choice, Quot.sound]` |

全部零 `sorryAx`；7 个模块 RC=0。

---

## §5 Toy / 负控（全部编译通过）

### 5.1 正控

| 对象 | 文件 | 内容 | `tmCheck*` | 公理 |
|---|---|---|---|---|
| `x²+1` on `[0,1]`，c=1/2（Variant B 二次） | `Toy.lean` | 精确数据 rem=0；`taylor2 = x²+1` 有真证 | `toyCheck1 = true` | 标准三（`toySound1`） |
| `x²+1` on `[0,1]`，c=1/2，w=1/2（**Variant A 仿射**） | `Toy.lean` | `f_int=5/4`、`g_int=1`、`H_int=2`（全箱常数）；slack `= 5/4−(1/2+1/4)=1/2` | `affineCheck1 = true` | 标准三（`affineSound1`） |
| `atan x + 1` on `[0,1/2]`，c=0（Variant B） | `ToyTrans.lean` | `h=0`；余项 `\|atan x−x\| ≤ 1/24` **真证**（单调性） | `atanCheck = true` | 标准三（`atanSound`） |
| `x² + atan x + 1` on `[0,1/2]`，c=0（**二次 + 三阶余项**） | `ToyTrans.lean` | `taylor2 = 1+x+x²`；同一三次余项界 | `quadCheck = true` | 标准三（`quadSound`） |

`atan_rem_bound` 的证明是自足的：`G=atan t−t+t³/3` 与 `H=t−atan t` 在
`[0,1/2]` 上用 `monotoneOn_of_deriv_nonneg` + 求导（`G'=t⁴/(1+t²)`,
`H'=t²/(1+t²)`），不依赖 Mathlib 的 `arctan_le_self`（本池 olean 陈旧、该
lemma 不可用，见 Evidence §E）。

### 5.2 负控（checker 结构性拒绝，`decide` 证 `false`）

| 控制 | 构造 | 结果 |
|---|---|---|
| A 中心移出箱 | `c = 2 ∉ [0,1]` | `badCenterA_rejected : tmCheckA = false` |
| A `w` 小于真实半宽 | `w = 1/4 < 1/2` | `badWidthA_rejected = false` |
| A 余项端点反了 | `f_int = [5/4, 1]`（`lo>hi`） | `badFintA_rejected = false` |
| A `H` 端点反了 | 读取项 `[2,1]` | `badHintShapeA_rejected = false` |
| B 中心移出箱 | `c = 2`，精确区间求值转负 | `badCenterB_rejected = false` |
| B 余项移负 | `rem=[-2,-2]` | `badRemB_rejected = false` |
| B 余项端点反 | `rem=[1,0]` | `badRemShapeB_rejected = false` |
| B 伪造梯度 | `g=[4,4]` | `forgedB_rejected = false` |
| B 越界盒 | `lo=1 > hi=0` | `badBoxB_rejected = false` |

### 5.3 语义拒绝（`Valid` 失败，checker 通过）

- **A `H_int` 收窄到不含真值**：`H_int=[0,0]`（真值 2）是良构区间 ⇒
  `narrowHintA_check : tmCheckA = true`，但
  `narrowHintA_notValid : ¬ ValidA ...`（在 `x=0` 处 `0 ≤ 2 ≤ 0` 矛盾）。
  这正是 SPEC §B.3 的分工：**checker 不假装从点数据推出全箱界**；语义拒绝由
  `ValidA` 承担。
- **伪造通过**：`x²−1/4` on `[0,1]`，伪造 `f(1/2)=1` ⇒
  `forgedPass_check : tmCheck = true`，但
  `forgedPass_false : ¬ ∀x∈box, 0 < x²−1/4`（witness `x=0`），且
  `forgedPass_notValid : ¬ Valid`。数据检查 ≠ 语义定理；`Valid` 承重。

---

## §6 A/B（本机实测，`/usr/bin/time -l` + `--profile`）

| 模块 | 行 | wall | type checking | max RSS | olean (B) |
|---|---:|---:|---:|---:|---:|
| `Expr` | 115 | 4.53 s | 29.9 ms | 5.74 GB | 667,320 |
| `Box` | 132 | 4.75 s | 19.9 ms | 5.75 GB | 352,032 |
| `Data` | 173 | 4.60 s | 19.6 ms | 5.74 GB | 649,472 |
| `Check` | 118 | 4.52 s | 7.24 ms | 5.74 GB | 211,456 |
| `Affine` | 190 | 4.60 s | 25.8 ms | 5.74 GB | 389,264 |
| `Toy` | 296 | 4.82 s | 107 ms | 5.77 GB | 496,880 |
| `ToyTrans` | 364 | 5.58 s | 182 ms | 5.81 GB | 710,832 |

- wall 中 import ≈3.3 s（固定 kit 成本）；type checking 是含内核
  `decide` 回放的增量。
- **每叶 6D 成本**：本车道没有 6D 真实叶数据；`dErr` 的核内成本是 `n²` 个
  `QR.mul`/`QR.add`（n=6 → 36 项）+ `dSum2` 6 项，量级远小于 107 ms 的
  `Toy` 总 type checking；**UNRESOLVED**（G8），Phase 1 用 C549 93 节点叶实测。
- 数据字节：SPEC 的内容下界 = 80 有理数 × 50 bit = **500 B/叶**（下三角口径）
  或 110 字段；本 lane 未物化二进制编码（G8）。

---

## §7 接口对表（`docs/taylor-cert-layer.md` §4.1 / T1 SPEC_NOTE §A）与格式缺口

已对齐：

1. 叶级数据 = 中心 + 多项式部分 + 余项 + 链（B）/ 中心 + f/∇f 点区间 + 全箱
   Hessian（A）。
2. 生成器不受信：checker 只吃 `TaylorData`/`AffineData`；`Valid*` 是 hypothesis。
3. 局部算术：A 用 `dSlackOk` 的固定 HOL 公式；B 用 `Expr` DAG 的精确区间求值。
4. `leafCheckWith` 的显式 `w` 接口：A 的 `w` 是字段且被 `widthOk` 对照盒核验。
5. 零新公理：见 §4.3。

**格式缺口（交 `taylor-cert-format-bench-w1` 统一）：**

- **G1 `pp`/舍入元数据缺失**：本 lane 全部用精确 `QR`（`n/(d+1)`）；HOL
  生成器用 base=200、min_exp=50、pp=6 外向舍入（`arith_options.hl:11,21`）。
  若格式保留精确有理数，需明确「精确端点 vs 声明 pp」两口径及字节下界。
- **G2 分裂路径/父箱/叶序列缺失**：本 lane 的 `CertA` 是单叶；覆盖与分裂
  口径（`float_inv2*(x+z)` 上取整 vs legacy C double、`depth≥200` 终止）须由
  bench 固定，并接 `SplitTree`/`adaptiveSplit`（Ox 引擎快照 `Box.lean`）。
- **G3 `H_int` 编码**：本实现存满矩阵（`Fin n → Fin n → QI`），只读下三角
  （`Jet.eL`），**上三角死字段不核**。bench 须二选一：下三角 21 字段（内容
  80 有理数）或满矩阵 110 字段（并声明死字段是否要求良构）。
- **G4 链的表示**：Variant B 的链是 `Expr` DAG（每节点 op/系数/区间界/根结论），
  未物化展平的 step list。若 bench 需要 wire 级 step 数组，可在 `Expr.eval` 上
  无损展平；Variant A 用固定公式，无 per-step 生成物。
- **G5 字段缺失**：函数编码无「缺失字段」；数组编码需显式长度/格式校验
  （本 lane 的 `intervalsOk` 只覆盖「端点非降」）。
- **G6 `w` 语义**：checker 核 `max(c−lo,hi−c) ≤ w`（允许 `w` 大于真实半宽，
  保守）；bench 不得把 `w` 写成真实半宽的等式。
- **G7 `ε_H`/`ε_3` 分项缺失**：SPEC §B 要求生成器独立报告 Hessian **箱**
  包络宽度与三阶余项界；本 lane 的数据结构不带这两个元数据字段。
- **G8 每叶字节/墙钟目标未测**：500/600 B、≤4.3 s/叶（3× OXLZLEZ 3.606 s）
  需要 6D 真实叶（C549 box1 或 Ox S2a）；本 lane 只有 toy。

---

## §8 Phase 1 接入建议

1. **主格式用 Variant A**：`lo/hi/c/w/f_int/g_int/H_int`（SPEC §A），
   `tmCheckA_sound` 作为叶终端；`H_int` 的全箱包含由生成器的
   (a) 表达式重放 / (b) 点值 + 显式三阶界 / (c) 细分 三条路线之一提供，
   并作为 `ValidA.h_mem` 的证明来源。
2. **不要把「点 Hessian + Lipschitz」塞进 checker**：若采用，新增
   `ValidA.lip`/`third` 字段并在文档标 `STRUCTURAL-DIFF`/`NO-COUNTERPART`。
3. **覆盖层**：把 Ox 引擎快照的 `SplitTree`/`adaptiveSplit_sound` 接在
   `tmCheckA_sound` 上（叶序列 → root），分裂点算术按 SPEC §C.6 钉死。
4. **Variant B** 只在明确需要二次多项式时使用（T11/WKGUESB/FHB 的二阶数据
   通道候选），并按 T1 裁决标 `NO-COUNTERPART`；其 `Valid.rem_mem` 由
   Phase 1 的三阶余项分析提供（atan toy 已给 `|atan x−x|≤1/24` 的真证样板）。
5. **机器可读发射**：本 lane 的 `QR` 字面量可直接由生成器发射；bench 定好
   packed 编码后，`AffineData`/`TaylorData` 的构造函数不需要改陈述。

---

## §9 合规

- 主仓 tracked 零改动（`git status --porcelain` 空）；`patch.diff` 纯新增
  7 文件 / 1,388 行，`git apply --check` PASS。
- 单 lean、`nice -n 19`、`-o` 岛编译；未跑 `lake build` / `auto_gate.sh` /
  地图仪器；0 symlink；无子 agent、无 timeout。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；不改陈述 / FQN。
