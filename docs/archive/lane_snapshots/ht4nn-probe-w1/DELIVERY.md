# DELIVERY — ht4nn-probe-w1（`ht4nn` 单盒有界可行性微探针）

车道 `ht4nn-probe-w1`，2026-11-14，4h 预算（实耗 18:41–20:10 CST，约 1.6 h）。
起点 `c9d551331`；worktree `/tmp/ht4nn-probe-w1`（detached）；主仓 tracked **零改动**。
授权：用户明批的 `ht4nn` 单盒 certtm 有界探针；TM3 量产 / Mono\* / D 证书层 **未碰**。
**本单未收口、未出主仓 patch、未 commit、未 push。**

---

## 0. 判词（TL;DR）

**NO-GO —— 两条独立理由，第一条是决定性的：**

1. **陈述为假（数学层，已在 Lean 内核证实）**：`ht4nn` 的箱陈述
   `∀ y1 y2 y3 y5 ∈ [2,2.52]³×[3.01,3.915], 0 ≤ taum y1 y2 y3 2 y5 2`
   在箱内取负。**机器证据（本单新产出，`kernel/refute_witness.lean`，rc=0）**：

   ```lean
   -- kernel/refute_witness.lean（见证 A，箱边界）
   theorem ht4nn_witness_neg : taum 2 2 2 2 (883/256) 2 < 0
   theorem ht4nn_box_false : ¬ (∀ y1 y2 y3 y5 : ℝ, 2 ≤ y1 → y1 ≤ 2*h0 → … → 0 ≤ taum y1 y2 y3 2 y5 2)
   -- kernel/refute_witnessB.lean（见证 B，箱内部，三个范数都 > 2）
   theorem ht4nn_witnessB_neg :
       taum (2392/1024) (2109/1024) (2392/1024) 2 (3823/1024) 2 < 0
   -- #print axioms（三条都是）: [propext, Classical.choice, Quot.sound]；零 sorryAx
   ```

   见证 A：883/256 = 3.4492 ∈ [3.01,3.915]、2 ∈ [2,2.52]；`taum ≈ −0.3737`，`deltaY = +4.64`。
   见证 B：(2.336, 2.060, 2.336, 2, 3.733, 2)，`taum ≈ −0.2719`，`deltaY = +13.77`
   （**内部点**，排除"只在边界薄层成立"的读法）。
   任何证书/任何解析证明都不可能存在。
   LP-OBLIGATION §O1 的「箱 min ≈ 1.07」是 `hex6t1prep-w1/logs/taum_min2.py` 的
   `deltaX`/`deltaX4` 与 Lean 体不一致造成的**假数**（§3）。
   ⇒ **`empty_6T1_p22_of_ht4nn` 不能按原计划补齐**；HOL 原语句是四项和，见 §5。
2. **检查器成本/宽度锁（工程层，即使陈述被修正仍存在）**：实测 `checkPosTMHullC` 的镜像
   在**点箱**上 PASS（真下界），但单 `dihY` 在宽度 0.26 的箱上 **FAIL**（宽度 0.03 才 PASS）；
   全表达式在根箱/中等箱 **FAIL**。要在 4 维箱（0.52³×0.905）上落到可 PASS 的叶宽，
   叶数 ≥10³–10⁵，外推 **20–3,000 CPU·小时**（单核单 lean），且宽度锁的精确边界未测。

**R2（解析）同样 NO-GO**：树内无 `taum ≥ 0` 的通用解析件（`TAUM_STD_POS_p23'` 只覆盖
`[2,2.52]^6`，且是 extremal+registry 驱动）；LP 档设想的「球面三角」路线缺
`azim↔arccos(dot)` 桥，且面对同一个假陈述。

---

## 1. 编码实测（R1 的"能不能编码"这一问：**能，≈40 min**）

用仓库自带 `pipeline/interval/emit_lean.py` 的 `hull_expr(case, rungN, rungOut)`
（case-JSON RPN → IExpr 文本）：无需从 pilot 的 `certs/expr.txt` 抽取任何子项，
`SphereKit.lean` 的 `atn2/deltaX/deltaX4/dihXf/dihY/solY/ly/taum` 可逐字翻译成 RPN
（`push_var/push_const/add/sub/mul/neg/abs/div/sqrt/atan/ite`）。

| 编码 | IExpr 节点 | 字符 | sqrt | div | trans | glue 估计 |
|---|---|---|---|---|---|---|
| **factored**（`Σ rho_i d_i − (1+c1)π`） | **2,908** | 26,858 | 19 | 29 | 43 | ring 恒等 + 3×rho |
| **definitional**（`solY(1+c1) − c1 Σ lnazim`，逐字） | **5,481** | 49,141 | 26 | 28 | 49 | 逐字 unfold |

互校：AST 的 mpmath 求值 vs `numcheck2.taum`（Lean 逐字实现）逐点残差 ≤ **1.2e-40**；
`const1` 用 `(6·atan(1/√2) − π)/π`（≈15 节点）。

**glue 已实做并过内核**（不是估计）：`kernel/refute_witness.lean` 里 137 行引理
（`ht4nn_pi4`/`ht4nn_halfpi`/`ht4nn_cos_two_arctan`/`ht4nn_acos_third`/
`ht4nn_dih_two`（照抄 `LocalAuto19.lean:438` 的 `hdih` 证明）/`ht4nn_solY_two`/
`ht4nn_const1_eq`）+ 主 glue `Ht4nnNe.evalReal rho0 = - taum 2 2 2 2 (883/256) 2`
（`simp only` 展开 + `norm_num` + 常量对齐 + `split_ifs <;> ring_nf`）。
⇒ **编码+点值 glue 总成本 ≈ 1h**（远低于工单 2h 门槛；全 ∀ρ 形式的 glue 未做，见 §7）。

## 2. 检查器实测（`tmHullLeafProbeC`，= `checkPosTMHullC` 的编译期镜像；单 lean，nice 19）

### 2.1 `-taum`（definitional，5,481 节点）—— 反例的检查器证据

| 盒 | 判定 | loBound | 真值 | 耗时 | 备注 |
|---|---|---|---|---|---|
| 见证 A：`[441/128,221/64]`（宽 0.008） | **PASS** | **0.32816** | −taum ≈ 0.3737 | **65.0 s** | `0 < -taum` ⇒ **taum < 0** |
| 见证 A′：点 `55/16` | **PASS** | **0.30473** | 0.3740 | 67.6 s | 点箱 |
| 对照：点 `y5=2`（真值 0） | NEG | −0.00394 | 0 | 56.2 s | 排除"恒 PASS" |
| 见证 **B**：`(2392/1024,2109/1024,2392/1024,3823/1024)` 点箱 | **PASS** | **0.26634** | 0.2719 | 67.2 s | 内部点 |

⇒ 检查器（其 soundness 在内核有证）**确认了反例**；单叶成本 56–68 s（5.5k 节点），
14/26 个 sqrt 节点被求值到（其余在未选 ite 分支），峰值 RSS **5.57 GB**。

**内核重放（新）**：把镜像返回的 14 条 sqrt triple 填回 `TMParams`，`kernel/refute_witness.lean`
里 `checkPosTMHullC Ht4nnNe Ht4nnBoxv Ht4nnPsk = true := by decide` **在内核 50 s 通过**
（ole an 产物在快照 `kernel/refute_witness.olean`）；再经 `checkPosTMHullC_sound` 得到
`0 < Ht4nnNe.evalReal rho0`，配合点值 glue 得到上面的 `ht4nn_witness_neg` / `ht4nn_box_false`。
两条定理 `#print axioms` = **`[propext, Classical.choice, Quot.sound]`**（零 `sorryAx`、
零新公理、零 `native_decide`）。⇒ **反例是内核定理，不是数值传闻**。

### 2.2 真命题上的宽度/精度标定（同一检查器）

| 表达式 | 箱 | 判定 | loBound | 耗时 |
|---|---|---|---|---|
| factored `taum+3/5` | 根箱 `[2,2.52]³×[3.01,3.915]` | **FAIL** | — | 44 s（`evalTMHullFill2C = none`） |
| factored `taum+3/5` | y5 下半（同根箱其它维） | 未完成（>1 min 被杀） | — | — |
| factored `taum` | 点箱 ×3（合法区） | **FAIL** | — | 44–46 s/叶 |
| definitional `taum` | 合法子箱 `[2,2.26]³×[3.01,3.1]`（Δ≥62.9） | **FAIL** | — | 2.0 s |
| definitional `taum` | 根箱 | **FAIL** | — | 2.0 s |
| 单 `d1`（900 节点） | 合法子箱宽 **0.26** | **FAIL** | — | 2.0 s |
| 单 `d1` | 宽 **0.03** | **PASS** | 0.256 | 4.2 s |
| 单 `d1` | 宽 **0.008** | **PASS** | 0.181 | 2.0 s |
| 单 `atn2` 节点 | 宽 0.26 | **FAIL** | — | 19 ms |
| 单 `atn2` 节点 | 宽 0.03 / 0.008 | NEG / NEG | — | 2.2 s / 47 ms |

读法：
1. **根箱与合法子箱都 FAIL**：不是"精度不够判 NEG"，而是求值器直接返回 `none`。
   根箱的 `FAIL` 与 Δ<0 角点（`Real.sqrt` 负根）一致；**合法子箱（Δ≥62.9，全程正）也 FAIL**，
   且 2 s 就退——失败点定位在 `atn2`（`atn2` 单节点在宽 0.26 的箱上 19 ms 即 FAIL，
   宽 0.03 才不 FAIL）。根因未完全隔离（候选：ite 守卫跨 0 时两支都求值 + 分支内
   `x/y` 或 `y/x` 的区间/证书条件；`arctanI` 本身有全域归约，不是 atan 定义域）。
   **标 UNRESOLVED-1**，不影响判词。
2. **叶宽锁实测量级**：单 `dihY` 的可用叶宽在 **0.03 与 0.26 之间**；全表达式 ≤0.26（未测更低）。
3. **factored 形式在点箱上 FAIL 而 definitional 在点箱上 PASS**（同一有理点）——factored 的
   逐节点失败原因未隔离（**UNRESOLVED-2**；不影响结论，definitional 是逐字体、以它为准）。

### 2.3 外推（若把它当作"修正目标"的证书路线）

4 维箱 `0.52³×0.905`，若可用叶宽 w：

| w | 叶数 ≈ ⌈0.52/w⌉³·⌈0.905/w⌉ | 单叶 60 s 外推 |
|---|---|---|
| 0.10 | 6³×10 = 2,160 | **36 CPU·h** |
| 0.05 | 11³×19 = 25,000 | 420 CPU·h |
| 0.03 | 18³×31 = 181,000 | **3,000 CPU·h** |
| 0.01 | 52³×91 = 12.8M | 2×10⁵ CPU·h |

对比 pilot：其 6,512 叶是**已经**把 4 个维度的初始宽度压到 0.01 之后才得到的；
本盒初始宽度是 0.52/0.905，叶数天然高 2–3 个数量级。

---

## 3. 上游 "1.07" 的勘误（ERRATA 级，交编排者）

`~/c17_backup/lane_snapshots/hex6t1prep-w1/logs/taum_min2.py` 的两个函数与 Lean 体不符：

* `deltaX`（其第 3–5 行）缺 Lean 的第四个负乘积项 `− x4*x5*x6`（`SphereKit.lean:46`）；
* `deltaX4`（其第 6–8 行）是**另一个函数**（`-2x4²-x1²-…`），而 Lean 的
  `SphereKit.lean:78` 是 `−x2x3 −x1x4 +x2x5 +x3x6 −x5x6 + x1(−x1+x2+x3−x4+x5+x6)`。

交叉检验：`x=(4,4,4,4,4,4)` 时 `deltaX4` = **16**（Lean，与树内
`LocalAuto19.lean:435` `taugen_pi_mul_const1` 的证明一致）vs **−32**（prep 脚本）；
`dihY 2 2 2 2 2 2` = **1.23096 (= arccos(1/3))** vs **π**；
`taum 2 2 2 2 2 2` = **0**（恒等式）vs **5.73**。

⇒ `taum_min2.out` 的 `min taum (all): 1.0720141186892733` 与
`min taum (delta<0 only): 1.0720141186892733` 全部作废；`LP-OBLIGATION-6T1.md` §O1
的「数值边距 ≈ 1.07、问题不是真伪」同样作废。**建议**：在 `hex6t1prep-w1` 快照与
pq §8 加 ERRATA 指针（本单不改主仓文档）。

---

## 4. 真下界（供修正目标参考）

`scripts/numcheck2.py`（Lean 逐字体，mpmath dps=40）：

| 区域 | min taum | 位置 |
|---|---|---|
| 全箱 | **−0.5513** | (2,2,2, y5≈3.576)，`deltaY=−40`（invalid） |
| **`deltaY ≥ 0`（几何可实现）** | **−0.4906** | (2,2,2, y5=3.4625)，`deltaY=+0.532` |
| `y_i ≥ 2.03` 且 `deltaY≥0` | **−0.284** | (2.324,2.03,2.324,3.734)，`deltaY=+15.05` |
| `y_i ≥ 2.06` 且 `deltaY≥0` | **−0.274** | (2.336,2.06,2.336,3.734)，`deltaY=+13.45` |

⇒ 若走"补偿式"（§5-2），K 至少要 **0.56**（全箱）/ **0.50**（valid 区）。

### 4.1 几何旁证：六边形环族（⚠ 未验证 `ConvexLocalFan`）

取半径为 `R ∈ (2, 2.52]` 的**绕轴正六边形环**（6 点等角分布，圆柱半径 = 2）：
相邻弦 = 2 ✓、两步对角 = 2√3 = 3.4641 ∈ [3.01,6] ✓、三步对角 = 4 ✓、范数 = R ✓。
其第四耳的 `taum`：

| R | 2.00 | 2.02 | 2.05 | 2.10 | 2.20 | 2.30 | 2.52 |
|---|---|---|---|---|---|---|---|
| taum(耳) | −0.551 | −0.376 | −0.272 | −0.161 | −0.013 | **+0.102** | **+0.320** |
| deltaY | 0 | 3.86 | 9.72 | 19.7 | 40.3 | 61.9 | 112.8 |

⇒ 若这些环满足 `BBsV39 scs6T1` 的 `ConvexLocalFan`（本单**未验证**：`FAN`/`Dih2k` 套件
未跑），则 `ht4nn` 在**真实构型**上也为假（R < 2.22 段），而不只是箱角。
四项和在该族上恒 ≥ 1.6（> 0.712）⇒ 与 Flyspeck 定理不矛盾——单耳为负、中间项补偿。
**这是"改装配（四项和）"路线的又一条动机**，但因 `ConvexLocalFan` 未验证，标 UNRESOLVED-3。

---

## 5. 剩余路线（需用户/编排者裁决；均超本单授权面）

1. **改装配（与 HOL 对齐，唯一干净路线）**：HOL 的真实目标是四项和
   `0.712 ≤ tau3(vv0,vv1,vv2)+tau3(vv0,vv2,vv4)+tau3(vv0,vv4,vv5)+tau3(vv2,vv3,vv4)`
   （`reference/flyspeck/.../OCBICBY.hl:3040`；单耳可以为负，由中间项 +5.73 补偿）。
   TM 证书面 = 9 变量、~4×taum ≈ 6–12k 节点——**9 维叶数爆炸**，本单 §2.3 的 4 维外推
   再乘 ≥2 个量级 ⇒ 现状检查器下不可行。需要一个新的 LP 箱 + registry 条目（禁项）。
2. **补偿式**：`taum(耳) ≥ −K`（K≈0.56）+ `hnum` 强化到 `Σ3 > 0.712+K`。
   `hnum` 来自 registry `6459846571` 的固定常数 0.712，**无 slack** ⇒ 同样需要新 registry 条目。
3. **几何侧**：若 `he6t1-w1` 的 `hE` 路线能顺带给出更强的四点构型约束（例如把耳朵三元
   限制到 `taum ≥ 0` 的子域），`ht4nn` 仍可能以**收窄箱**的形式成立——本单未找到这样的约束
   （反例点在 `ConvexLocalFan` 的 plausible 内部），不乐观。
4. **检查器侧**（若将来要重开 TM 路线）：补 `dihY` 的专用规则（把 atn2 的守卫/分支
   在 TM 里单支化，或给 `atan` 的区间/证书加更宽的通道），否则叶宽锁在 0.03 量级。

---

## 6. 交付物清单（全部在 `~/c17_backup/lane_snapshots/ht4nn-probe-w1/`）

| 文件 | 内容 |
|---|---|
| `RECON.md` | Phase 0 路线评估 + 假陈述发现（判决底稿） |
| `DELIVERY.md` | 本文件（判词 + 实测表 + 外推 + 剩余路线） |
| `Evidence.md` | 逐条证据（命令/日志/互校/不变量） |
| `STATUS.md` | 收线状态 + 纪律核查 + 时间账 |
| `scripts/` | `numcheck.py`/`numcheck2.py`（Lean 逐字体）、`taum_expr.py`（AST→RPN→IExpr）、`gen_probe.py`/`gen_debug.py`/`gen_surface.py`/`gen_d1.py`/`gen_defn_box.py`、`run_probe.sh`（PPID 自检） |
| `certs_probe/` | `probe_{neg,pos,valid,pt,debug,surface,d1,defnbox}.lean`（自包含探针）、`expr_{factored,defn}.txt`、`case_*.json`、`lean_path.txt` |
| `logs/` | 全部探针日志（含 `/usr/bin/time -l` 的 RSS） |

无 `patch_skeleton.diff`：R2 没有可写骨架（§0/§5）；本单不出主仓 patch。

---

## 7. 未决项（诚实清单）

* **UNRESOLVED-1**：合法子箱上 `atn2` 的 FAIL 精确根因（19 ms 即退）。已定位到节点级
  （`atn2` 单节点可复现），未定位到具体区间条件；不影响判词（假陈述已足够）。
* **UNRESOLVED-2**：factored 形式在点箱上 FAIL 而 definitional PASS 的原因（疑与
  `rho_i` 的乘子/证书队列有关）。definitional 是逐字体，结论以其为准。
* **UNRESOLVED-3**：`taum < 0` 的反例是否能在**完整 6 点构型**（`BBsV39 scs6T1`）里实现——
  本单只证了**箱陈述**为假（这足以杀死 `ht4nn` 的供证计划），未构造完整 6 点配置。
  若要据此断言"HOL 侧也有洞"，需另立几何侦察。
* **已完成**：内核 `decide` 级反例重放 + 点值 glue ⇒ `ht4nn_witness_neg` / `ht4nn_box_false`
  （`kernel/refute_witness.lean`，rc=0，标准三）。
* 未做：**全 `∀ρ` 形式**的 glue（`Ht4nnNe.evalReal ρ = -taum (ρ 0) …` 对任意 ρ）——
  本单只证了点值（ρ = (2,2,2,883/256)），够用于反例；若将来要拿这份证书去证**真**命题，
  需要把 `split_ifs` 的守卫做成一般引理（估 60–120 行，本单未做）。
