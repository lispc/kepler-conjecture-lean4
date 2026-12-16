# DELIVERY — `nli-signcert-gapA-w1`（SignCert / V4 y6 的 C.2 原子恒等式）

车道 `nli-signcert-gapA-w1`，2026-11-28。基线 **`5f4c405e`**（主仓 main clean）。
工具链 **4.32.2**（NLI 锥 / `.lake-432` 口径），单 `lean` 进程，复制式池
`/tmp/nli-signcert-gapA-w1/pool`（`cp -Rc` 自 `lean/.lake-432/build/lib/lean`，
删 4 条 `shadow/` 外指链后 `find -type l | wc -l` = **0**）。
**主仓 tracked 零改动**（`git status --porcelain` 空），无 commit / 无 push。

快照：`~/c17_backup/lane_snapshots/nli-signcert-gapA-w1/`
（`patch.diff` / `src/` / `logs/` / `scratch/` / `scripts/` / `SHA256SUMS`）。

---

## 0. 判词（一句话）

**缺口 A 全闭（6/6 `ztgDihY2_y*` + 12/12 x 空间原子 + 11 条叶子恒等式）、缺口 B 全闭
（`lmfun` 六腿 + `L·g4dDDihY1` + `g4cpS2_6`/`g4cpD2_6`/`g4cpCurv6` 三条 `*_eval`）**：
单文件 1,404 行，**0 error / 0 sorry / 0 axiom**，51 条 `#print axioms`
= 49 × `[propext, Classical.choice, Quot.sound]` + 2 × `[propext, Quot.sound]`（内核 `decide`）。
缺口 C（样本 `hcurv`）**未全闭**：`(2, 2+9/512) = (2, 2.017578)` 这段已用 8 个重叠子盒 + `SignCert.glue` **真闭**（机制证明），
全窗口需 **119 个子盒 @ w=1/256**（实测 `O(w)`，不是 `O(w²)`），1 盒 ≈ 11 s / 5.8 GB
⇒ 全窗口 ≈ 23 min 内核，超本车道 ≤450 行止损线，已把定标与残差写死在 §5。

| 件 | 判词 |
|---|---|
| 缺口 A：6 个 `ztgDihY2_y*` 的 C.2 | **闭 6/6**（`dih2y1..6_eval`） |
| 缺口 A 依赖：12 个 x 空间原子 | **闭 12/12**（`dihX1..6_eval`、`dih2x1..6_eval`） |
| 缺口 A 叶子（`Δ/Δ4/Δ5/Δ6/g4dDX1..3/upsX/g4sP44/q1`） | **闭 11/11** |
| 缺口 B：`lmfun` 腿 + `L·g4dDDihY1` | **闭**（`lm_eval` 复核 + `dihY1_eval` + `g4cpD2_6_eval`） |
| 缺口 B：单条 `g4cpCurv6 *_eval` | **闭**（`g4cpS2_6_eval`、`g4cpCurv6_eval`，3 腿接成 1 条） |
| 缺口 C：样本 `hcurv` 全窗口 | **UNRESOLVED**（`(2, 2.017578)` 已真闭；全窗口定标见 §5） |
| 12 片批量 / 5D 盒 | 未开始（不在本车道） |

---

## 1. 缺口 A：C.2 恒等式的真解（**诊断修正**）

### 1.1 上一车道的诊断不对：不需要非零假设，也不需要 `div_eq_div_iff`

`nli-signcert-smoke-w1` 判「467 KB 域恒等式，`ring` 不闭，须 `div_eq_div_iff` + 每原子
2–4 条非零假设」。**实测否**：残差的真因有两条，都是**原子形状不匹配**：

1. **`↑4` vs `4`**：影子 `C 4` 走 `Dyadic.toReal` 得到 `(↑(4:ℤ) : ℝ)`，实数侧是
   `OfNat 4`。`ring` 把 `√(…)` 当不透明原子，**不进入其参数**，于是同一个 `√` 被拆成
   两个原子而无法配对。修法：`simp only [...]` 之后加一行 **`push_cast`**（把
   `↑n` 归一成字面量），radicand 两侧变成逐字符相同。
2. **不想展开的展开**：`simp only [IExpr.evalReal, …]` 会把 `deltaX`/`upsX`/`deltaX5`
   一起展开成多项式，两侧因结合律不同而**多项式正规形不同**，同样把 `√` 拆成两个原子。

**正解（本车道 recipe，零非零假设）**：

```lean
  simp only [<影子定义…>, IExpr.evalReal, Dyadic.toReal_int, <实数侧定义…>]
  push_cast
  ring
```

两侧 `√X` / `upsX a b c` / `deltaX5 a b c d e f` 逐字符相同（`ring` 视其为原子），
`(s·u)⁻¹` 在两侧带同一原子多重集，`ring` 直接约掉——**不需要** `div_eq_div_iff`，
**不需要** `√(4x₁Δ) ≠ 0` / `upsX ≠ 0`。共 12 条原子恒等式全部这样一次过。

### 1.2 组合型恒等式（`y` 空间 / 三腿）用 `generalize` 保持原子不透明

`dih2y* = 2·g4dDihX* + 4·a_k²·ztgDihX2_x*` 是**组合**，而 `g4cpD2_6` 里还有
`lm`（`ite` 节点）。直接全展开会把 `ite` 也展开成表达式（不可能 `ring` 掉）。
做法：先 `simp only [<外层定义>]` 把影子/闭式**结构**摊开，再
`generalize h : <原子子项> = X` 把每个原子抽象成局部变量，然后
`simp only [A2, M2, C, IExpr.evalReal, Dyadic.toReal_int]` 只走**结构节点**，
最后 `rw [show X.evalReal ρ = <实数值> from by rw [← h]; exact <原子恒等式>]`
逐条换成实数侧，收尾 `ring`（通常是 `rfl` 级）。

### 1.3 具体件（全部标准三，见 §7 审计清单）

* **x 空间**：`dihX1..6_eval`（→ `g4dDihX1..6`）、`dih2x1..6_eval`（→ `ztgDihX2_x1..6`）；
* **y 空间**：`dih2y1..6_eval`（→ `ztgDihY2_y1..6`）——**任务书要求的 6 条**；
* **叶子**：`D_eval`/`DX1..3_eval`/`D4_eval`/`D5x_eval`/`DX6_eval`/`U_eval`/
  `SP44_eval`/`Q1_eval`/`SA_eval`（11 条，纯多项式，`ring` 或 `rfl` 级）；
* **结构件**：`evalR_add/sub/mul/neg/div/sqrt/const/c2/c4/var/p2`（11 条，`simp only` 一步）。

代价（实测）：12 条 x 空间原子**全部**走「全展开 + ring」时实测 **108 s / 13.7 GB**
（`logs/AtomEval3.log` 那版，`dih2x1` 是主因）；把 `dih2x1` 改成组合式后**整文件**
（含 6+6+6 条原子）只要 **8.25 s / 6.31 GB**（`logs/AtomEval5.log`，
`/usr/bin/time -l` 实测 6,312,050,688 B）。
这是本车道最重要的工程结论：**大原子一律分层，不做单条大 `ring`**。

---

## 2. 缺口 B：`lmfun` 常数腿 + `L·g4dDDihY1` + 完整闭式

* `lm`（`ite` 影子）与 `lm_eval`：**复核通过**（pilot 的证法在本树可用），
  `(lm y).evalReal ρ = lmfun (y.evalReal ρ / 2)`，公理标准三。
  `h0` 影子 = `63/50`，斜率影子 `LC = (−50)/13`，`LC_eval : LC.evalReal ρ = −50/13`。
* `dihY1_eval`：`2·a₁·dihX1 (a²) …` = `g4dDDihY1`。
* **`g4cpD2_6_eval`**（`L = −50/13`）：六腿 `lm a * dih2y*` + `LC * dihY1`，
  排列与 `Gamma4ConcavePieces.g4cpD2_6` 逐项对照（`y6,y1,y5,y3,y4,y2` 等）。
* **`g4cpS2_6_eval`**：`solY` 的 12 项 `dih2y*` 排列（4 组三元组）。
* **`g4cpCurv6_eval`（单条 `*_eval`）**：
  `curv6 a b c d e f` = `volY2 (P2 a)… − (2mm1/π)·S2v6 + (8mm2/π)·D2v6`，
  身份

  ```lean
  theorem g4cpCurv6_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ)
      (h6 : ρ 6 = mm1) (h7 : ρ 7 = Real.pi) (h8 : ρ 8 = mm2) :
      (curv6 a b c d e f).evalReal ρ =
        g4cpCurv6 (a.evalReal ρ) … (f.evalReal ρ) (-50 / 13)
  ```

  三腿各自走自己的 `*_eval`（`volY2_eval` 复用 `Gamma4SignSmoke`），无新数学缺口。
  槽位约定：`ρ 0 = t = y6`，`ρ 6/7/8 = mm1/π/mm2`（`2mm1/π`、`8mm2/π` 走 `V 6/V 7/V 8`）。

---

## 3. 样本 `hcurv`：8 子盒真闭（缺口 C 的机制）

样本 `(y1,y2,y3,y4,y5) = (5/2, 9/4, 5/2, 11/4, 2)`，`y6 = t`：

* `curv6S` = **联合**影子（三腿），`curv6SGoal = 0 − curv6S`；
* `curv6S_eval_sample`：`curv6S.evalReal (curvRho t) = g4cpCurv6 (5/2) (9/4) (5/2) (11/4) 2 t (−50/13)`；
* **8 个内核证书** `curv6_check_b0..b7 : checkPos (fillSqrt (sBox k) curv6SGoal) (sBox k) = true
  := by decide`，公理 **`[propext, Quot.sound]`**；
* 8 个 `SignCert` + **`SignCert.glue` 链**（严格重叠 `2+(k+1)/512 < 2+(k+2)/512`）：

  ```
  curv6_signCert_demo : SignCert (fun t => g4cpCurv6 (5/2) (9/4) (5/2) (11/4) 2 t (−50/13))
                          (2 + 0/512) (2 + 9/512)
  ```

  i.e. **样本 `hcurv` 在 `(2, 2.017578)` 上真闭**（分腿组装在
  `Gamma4SignSmoke.curv6_le_of_legs` 只到 −0.22 且需要独立腿界，本车道走联合求值）。

盒参数（`sBox`）：`t ∈ [2+k/512, 2+(k+2)/512]`（宽 1/256），
`mm1 ∈ [1053399,1063257]·2⁻²⁰ ⊇ [5023/5000, 507/500]`（`g4d_mm1_bounds`），
`π ∈ [3294197,3294207]·2⁻²⁰ ⊇ (3.141592, 3.1416)`（`g4d_pi_bounds`），
`mm2 ∈ [26004,26813]·2⁻²⁰ ⊇ [0.0248, 0.02557]`（`g4d_mm2_bounds`；
三个常数盒只需包住已证界，**误差贡献 ≈ 0.005**，可忽略）。

---

## 4. 编译 / 公理 / patch（实测）

```
nice -n 19 lean 4.32.2 --threads 1 -R <root> -o <pool>/…/Gamma4SignAtomEval.olean <src>
```

| 文件 | 墙钟 | 峰值 RSS | RC | error | olean |
|---|---|---|---|---|---|
| `Kepler/Nli/Kernels/Gamma4/Gamma4SignAtomEval.lean`（1,404 行） | **100.2 s** | **6.93 GB** | 0 | 0 | 19,410,408 B |
| 同上，**pristine `5f4c405e` + patch** 岛协议复跑 | 99.7 s | 6.93 GB | 0 | 0 | 19,410,440 B |

* 公理：51 条 `#print axioms` = **49 × `[propext, Classical.choice, Quot.sound]`**
  + **2 × `[propext, Quot.sound]`**（`curv6_check_b0`、`curv6_check_b7`，内核 `decide`）；
  **零 `sorryAx`**，零新增 `axiom`/`sorry`/`admit`/`native_decide`（grep 全文仅注释提及）。
* error 计数 **0**：`grep -cE "error(\(|:)" logs/Final.log`（注意 `error(lean.…):`
  形式的错误 `grep "error:"` 抓不到，见 §8 ERRATA-4）；olean 产物 19,410,408 B 存在。
* `patch.diff`：1 文件 / **+1,404 行**，`sha256` 见 `SHA256SUMS`；
  在独立 pristine `5f4c405e` worktree 上 `git apply --check` **PASS**，apply 后与车道文件
  **逐字节一致**（`a375b33a341d9e45b5c77e41daf0a1e5b19f25713af61b7e8fd2d5d99a913dda`）。
  岛协议：pristine 树 `lean -o pristineout/Gamma4SignAtomEval.olean` RC=0（0 error，
  99.7 s / 6.93 GB / olean 19,410,440 B，`logs/Pristine.log`+`Pristine.time`）。
  **另**：收线时主仓 HEAD 已前进到 `b2611286`（三条 docs commit，未触及本文件），
  `git apply --check` 在该 HEAD 上同样 PASS；patch 本身仍以 `5f4c405e` 为基准。
* 主仓 `git status --porcelain` **0 行**；无 commit / 无 push。
* 依赖面：只 `import` 既有模块（`Gamma4SignSmoke`、`Interval.Expr`、`Kepler.Text.Gamma4EnvNum`）；
  **既有陈述/定义零改动**（patch 只有新文件）。

---

## 5. 缺口 C 定标（精确残差 + 所需子盒数）

单盒 `[2, 2+w]` 上 `0 − curv6` 的区间（`#eval` 实测，`scratch/Cal2.lean`，
`logs/Cal2.log`；盒参数同 §3）：

| 宽度 `w` | 区间 | 过？ |
|---|---|---|
| 1/64 (0.01563) | `[−0.395381, +1.010655]` | ✗ |
| 1/128 (0.00781) | `[−0.031875, +0.675459]` | ✗ |
| 1/256 (0.00391) | `[+0.146738, +0.504428]` | **✓** |
| 1/512 | `[+0.235382, +0.417593]` | ✓ |
| 1/1024 | `[+0.279557, +0.373828]` | ✓ |
| 1/2048 | `[+0.301609, +0.351857]` | ✓ |

* 区间**宽度随 `w` 线性下降**（1.406 → 0.707 → 0.358 → 0.182 → 0.094 → 0.050）：
  **`O(w)`，系数 ≈ 90 = Σ|f'|**。真值（`w→0` 的极限）`= +0.3268 ⇒ curv6(2) = −0.3268`
  （与 smoke 的 float 导航 −0.3268 吻合，互为独立核对）。
* 判据是 `lo > 0`（`checkPos` 要 `I.lo.isPos`），所以需要 `90·w < 0.3268 ⇒ w ≤ 1/256`。
* **全窗口 `[2, 631/256]` = 119 个子盒 @1/256**：`#eval` 全扫 **119/119 过**，
  最小下端点 **+0.146737**（`scratch/Cal3.lean`，`logs/Cal3.log`）。
* 成本：单盒内核证书 **≈ 11 s / 5.8 GB**（`scratch/Cert1.lean` 实测，`[propext, Quot.sound]`）
  ⇒ 119 盒 ≈ **23 min 内核**、约 500–600 行胶水 ⇒ **超 AGENTS §7 的 ~450 行止损线**，
  本车道不做，交下一张工单。
* **O(w²) 是上一车道的乐观估计**（smoke DELIVERY §5.3「按 O(w²) 估 8–32 子盒」）：
  实测是 `O(w)`，`8–32 子盒`口径不成立。要把 119 压到 ~11 需要 **centered form /
  均值形式**（`f(t) ∈ f(c) + f'([a,b])(t−c)`，即 campaign 已有的 `CertTM2`/`Jet3` 杠杆），
  属于引擎工作，不属本车道。

**未闭项的精确 residual**：demo 覆盖 `(2, 2+9/512) = (2, 2.017578)`，
余下 `t ≥ 2+9/512` 需 ≈ **115 个无重叠 1/256 子盒**（全窗口 119 个，
demo 的覆盖长度 0.017578 = 4.5 个盒）；每盒的 residual 由 §5 表给出
（`w=1/256` 时首盒 `lo = +0.1467`，余量随 `t` 增大而增大；`w=1/128` 首盒
`lo = −0.031875`，差 0.032 过线；`w=1/64` 差 0.395）。

---

## 6. 下一步最小工单（按性价比）

1. **`signcert-curv6-119-w1`（缺口 C 收尾，机械）**：盒沿用 §3 的 `sBox k`
   （`t ∈ [2+k/512, 2+(k+2)/512]`，宽 1/256，**步长 1/256、无重叠**，`k = 0..118`
   覆盖 `[2, 2+238/512] = [2, 2.46484375] ⊃ (2, 2.4635)`），生成 119 条
   `curv6_check_b{k}`（内核 `decide`）+ 119 条 `curv6_nonpos_b{k}`（闭盒号），
   用本文件已备的 **`SignCertIcc.glue`（闭合链，零重叠）** 串成
   `SignCertIcc (…curv6 sample…) (2+0/512) (2+238/512)`，`SignCertIcc.toSignCert`
   → `SignCert`，再 `SignCert.weaken` 收成 `(2, 2.4635)`。
   预算：**≈ 22 min 内核 / 6.8 GB（单进程）**，≈ 480 行；**需用户明批超 450 行**。
   （若坚持用已有 `SignCert.glue`（开区间、需严格重叠）则盒数 ×2 = 238，
   预算 ≈ 45 min / ≈ 950 行——所以本车道预置了 `SignCertIcc.glue`。）
2. **`signcert-centered-form-w1`（引擎，杠杆最大）**：给 `IExpr` 加均值形式节点
   （或一条 `centered_eval` 证书规则），把 `O(w)` 压到 `O(w²)` ⇒ 同样余量只需
   ~11 子盒、~130 行、~2 min。这也是 campaign 的 `CertTM2`/`Jet3` 方向。
3. **12 片 V4**：需 5D 盒；本车道的 1D 样本只证明接口与原子恒等式可闭，
   **不能**外推 12 片可批量（smoke §6 同结论）。5D 盒的盒数按 `Σ|∂f|` 逐维估。

---

## 7. 审计清单（49 条，全绿）

```
标准三（49）：D_eval DX1_eval DX2_eval DX3_eval D4_eval D5x_eval DX6_eval U_eval
  SP44_eval SA_eval Q1_eval dihX1..6_eval dih2x1..6_eval dih2y1..6_eval lm_eval LC_eval
  dihY1_eval g4cpD2_6_eval g4cpS2_6_eval g4cpCurv6_eval curv6S_eval_sample
  curv6_nonpos_b0 curv6_signCert_demo
  evalR_add/sub/mul/neg/div/sqrt/const/var/p2   SignCertIcc.glue SignCertIcc.toSignCert
内核 decide（2）：curv6_check_b0 curv6_check_b7   = [propext, Quot.sound]
```

（`logs/Final.log` 是唯一出处；`Pristine.log` 在 pristine+patch 树上逐条复现同一分布。）

---

## 8. ERRATA / 对前车道判词的修正

1. **「467 KB 域恒等式须 `div_eq_div_iff` + 非零假设」→ 错**（§1.1）：
   真因是 `↑4` vs `4` 与多项式展开后的 `√` 参数失配；`push_cast` +（对组合型）
   `generalize` 即可，**零非零假设**。
2. **「O(w²)，8–32 子盒」→ 错**（§5）：实测 `O(w)`，全窗口 119 盒。
3. **`sBox` 的 π 盒**：初版误用 `3294953/2^20`（= 3.1423… > π，**不含 π**）；
   已改 `3294197..3294207`（`3.1415910..3.1416006`）。上表与证书均为修正后实测。
   （`#eval` 不检查盒与真值的关系，只有 `decide` 证书 + `sBox_mem` 才把它钉住，
   所以这类错必须在 `sBox_mem` 侧验；本车道第一次编译即被 `linarith` 抓出。）
4. **`grep -c "error:"` 会漏 `error(lean.…):` 形式**（本车道实踩，AGENTS §7.1-9 的
   「双检」又一变体）：`curvRho` 引用了 `noncomputable` 的 `mm1`，Lean 报
   `error(lean.dependsOnNoncomputable):`（**不是** `error:`），于是 `grep -c "error:"`
   计数为 0、`#print axioms` 照常输出，**但 olean 不写**（RC=0 也没有产物）。
   排查花了 9 次 100 s 重编才发现。**验收口径改为 `grep -cE "error(\(|:)"` + 检查
   olean 产物存在 + `#print axioms`** 三件套。修法：`noncomputable abbrev curvRho`。
5. **`lean -o <path>` 的文件名必须等于模块名**（实测）：`-o out/FINAL.olean` /
   `out/Gamma4SignAtomEval_pristine.olean` 都是 RC=0 但**不写产物**；
   `-o out/Gamma4SignAtomEval.olean` 才写。跨目录（绝对路径）本身没问题，
   名字不匹配就静默不写。
6. **`Gamma4SignSmoke` 的 `volY6_check` 口径沿用**（`0 − V2 > 0` 即 `V2 < 0`），
   本车道 `curv6SGoal = 0 − curv6S` 同口径；`checkPos` 判据是 `lo > 0`，不是 `hi ≤ 0`。

## 9. 文件清单

```
lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignAtomEval.lean  1,404 行（唯一新文件）
patch.diff                                              +1,404 行 / 1 文件
```

快照内另有：`src/`（文件副本）、`logs/`（Final / Pristine / Cal1-3 / Cert1 / AtomEval1）、
`scratch/`（`Cal1-3.lean` 定标、`Cert1.lean` 单盒内核证书、`S5/S6/S7.lean` 原子探针）、
`scripts/`（`env.sh` / `lean1.sh` = 单进程 wrapper + PPID orphan guard）。
