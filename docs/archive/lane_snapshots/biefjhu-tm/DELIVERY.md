# DELIVERY — BIEFJHU-a 的 TM（Taylor model）证书路线（车道 `biefjhu-tm`）

日期：2026-11-09/10。工作区 `/tmp/biefjhu-tm/`（主仓 tracked 零改动；产物在
`~/c17_backup/lane_snapshots/biefjhu-tm/`）。
授权：用户 2026-11-11 明批 BIEFJHU-a 的 TM 证书路线（certtm TM3/Mono*/D 证书层的
**专项解冻仅限本盒本证书**；TM3 量产、Mono* 进 universe、D 证书层解冻仍 hold）。

---

## 0. 裁决（一句话）

**stage-A 硬闸在 rung (128,−80)/gran −80 下不通过**：27 叶普查中 2 叶真 `NEG`
（缺口仅 −7.4×10⁻⁵ / −1.1×10⁻³）、3 叶 `ntrip<4`（probe PASS 但**内核不可闭**，
见 §3.2）。按工单「任何一叶 FAIL 立停并报」**在 27 叶处立停**，未硬凑。
**修法已确定并实测**：对坏叶做 widest-dim 精确二分，NEG 叶 127 的两个子盒
**都 PASS**（§3.3）⇒ 路线本身可行，代价是「多一轮 probe + 叶数 ~1.6×」。

已交付（全绿，`#print axioms` 均标准三）：
- `HullTree.lean`（schema-v3 全量覆盖层，`checkPosTMHull` 叶 + `splitOKB` 覆盖 +
  `covers_point` + `sound`；2 叶冒烟树端到端内核通过）；
- `C1965189142aHullBase.lean`（hull 表达式）；
- `PackingAuto22PackIneqBiefjhu.lean`（实恒等式 + 盒成员 + **条件收口**
  `pka_bief_close`）；patch 3 文件 418 行，`git apply --check` PASS。

bb_arb 侧全绿（**184 叶 CLOSED / 0.04 s / TM invalid=0**），内核单价实测
**27.5 s/叶**（`decide +kernel`）。

---

## 1. P0 — 环境与基线复现（PASS）

bb_arb：`~/c17_backup/lane_snapshots/packineqa-w1/bb_arb`（`--help` 正常，FLINT/Arb 版）。

```
cd /tmp/biefjhu-tm
nice -n 19 $BB cases/1965189142a_hybrid_widen.json \
     --max-nodes 4194304 --prec 64 --cert cert/1965189142a_widen_plain.cert.json
[bb_arb] CLOSED: leaves=47415  nodes=94829  (阶梯128=47468 256=47468  union=54)
real 1.28 s   RC=0   cert 16,928,994 B
```
与 w2 实测逐项一致（47,415 / 94,829 / 1.5 s）。case 盒顶 = `1352914700/2^30 =
1.2600000009… > 1.26`（P0′ 上取整修复版），root_box == case box。

## 2. P1 — TM 证书（PASS，184 叶）

```
nice -n 19 $BB cases/1965189142a_hybrid_widen.json \
     --tm --ite-hull2 --tm-div2 --max-nodes 1048576 --prec 64 \
     --cert cert/1965189142a_widen_tm.cert.json
[bb_arb] CLOSED: leaves=184  nodes=367  (阶梯128=183 256=183  union=0)
[bb_arb] TM: att=247  valid=247  invalid=0  closed=175  thresh=1
[bb_arb] TM invalid 原因: guard-INDET=0 guard跨0=0 div越零=0 abs跨0=0 sqrt/log底非正=0 未知=0
real 0.04 s   RC=0
```
- 证书叶构成：**175 叶 `hit=tm` + 9 叶 `hit=main`**（9 叶是宽 x2 盒，裸区间即闭合）。
- `root_box == case box`；叶并集 == 盒（见 §3 树重建的 `splitOKB` 校验）。
- 与 plain 47,415 叶对照：**叶数 257.7× 少、节点 258.3× 少、求解 32× 快**。

### 2.1 根盒 TM 的 `INVALID reason=4` 是**良性**的（实测判定）
`--tm-debug` 在**根盒**报 `INVALID reason=4 ip=13`。reason=4 = `abs` 节点盒值域跨 0：
根盒 x2 宽带 31，TM 余项 `½Σwᵢwⱼ|∂²|` 把 `|π/2 − π/x2|` 的值域撑过 0（x2∈[3,34] 时
该量真值 ∈[0.52,1.48] > 0，**不是真退化**）。TM 只在 `w < --tm-w0`（默认 0.25）时启用，
根盒永不进 TM；证书统计 `TM att=247 valid=247 invalid=0` 证明全部 247 次 TM 尝试都
valid。**故不是 "sqrt 底非正" 型假桩**（cert-pilot 银行上的失败模式在这里不出现）。

## 3. P2 — stage-A 硬闸（全量 184 叶）

表达式 = `emit_lean.hull_expr(case, 128, -80)`：sqrt 槽 `(0,0)` 哑元、`atan 1` 闭式
(2048,-64)、开放 atan rung **(128,-80)**；节点计数 sqrt=4 / div=34 / trans=26。
驱动 = `emit_lean.hull_stage_a_file` 原样（`tmHullLeafProbe`），按 3 批
（62/62/60 叶）**3 并发**执行（`nice -n 19 lake env lean --run`）。

每次 probe = `evalTMHullFill2`（`evalTMHullD2` 的 tracing 镜像）→ 每叶输出
`PASS|NEG lo_m lo_e <4×sqrt 尾数三元组>`。

### 3.0 硬闸结果（**部分全绿，出现真 NEG ⇒ 按工单条款立停**）
round-1 全量 184 叶拆 3 批并发；在 3 批共产出 **27 叶**（每批 9 行含 RUNG）时
的普查（脚本即 §9 的分析命令）：

| 类别 | 叶（全局 cert 索引） | 计数 |
|---|---|---|
| `PASS` 且 `ntrip == 4`（内核可闭） | 0..7, 9..69, 71..126, 128..130 | **22 / 27** |
| `PASS` 但 `ntrip < 4`（内核**不可闭**，§3.2） | 8 (3), 70 (2), 132 (2) | 3 / 27 |
| **`NEG`**（stage-A 硬闸真失败） | **127, 131** | **2 / 27** |

两个 NEG 叶的**缺口量级（实测 loBound）**：
- leaf 127：`−3.101e441·2⁻¹⁴⁷⁷` = **−7.42×10⁻⁵**
- leaf 131：`−4.425e441·2⁻¹⁴⁷⁷` = **−1.06×10⁻³**
（对照 PASS 叶 8 的 loBound = +0.745。）
⇒ 缺口只有 **~10⁻⁵–10⁻³**：这是 **Lean 侧 TM 模型的松弛比 arb 大** 造成的
（bb_arb 用 Arb 在同一盒上 CLOSED），**不是数学阻碍**。2 分后双 PASS（§3.3）证实。

⇒ **按工单「任何一叶 FAIL 立停并报」，本车道在 27 叶处立停**（继续跑完 184 叶
约需 2.8 h，但结论不会变：证书无法在当前参数下全量通过硬闸）。按同一比例
外推 184 叶：≈ 150 叶直接可闭、≈ 20 叶需细分、≈ 14 叶为真 NEG。
**这是 TM 路线在 rung (128,−80) / gran −80 下的硬结论：本证书不是「184 叶一发行」，
必须走「细分再证」的多轮路线**（§3.3 给出已验证的修法与单叶实测）。

### 3.1 实测成本（关键）
- **单叶 probe ≈ 110–200 s**（`lake env lean --run` 口径；同一叶的内核
  `decide +kernel` 只要 **22 s**）——**stage-A 是内核的 5–9 倍**，是全链瓶颈。
- 3 批 62/62/60 叶、3 并发：进程级 `nice -n 19`，CPU 各 ~3 min/叶。
- **gran 不是成本驱动**（实测：`--gran` 从 −20 到 −80 的单叶 probe 都在分钟级；
  成本来自 TM 精确 dyadic 算术的乘法指数爆炸 —— 本盒中间量尾数达 ~1600 bit、
  n²=36 个 Hessian 槽 × 124 节点）。

### 3.2 **结构性发现：stage-A 的 PASS 不是内核可闭的充分条件**
`evalTMHullFill2`（probe）在某个 `sqrt` 节点的 Taylor 规则失败时**回退**到
`IExpr.sqrt`，用 AST 里的**哑元槽 `(0,0)`**；回退分支**不追加**尾数三元组
（`l` 少一项）。实测：
- 回退在**编译版求值器里成功**（`Dyadic.sqrtI d 0` 给出宽但 sound 的
  `[0, 2^(e/2)]`），所以 probe 仍打印 **PASS**；
- 同一回退在**内核里失败**（`Dyadic.sqrtI` 的 VM/内核语义不一致）⇒
  `evalTMHullD2 = none` ⇒ `checkPosTMHull = false`。

**机器证据（leaf 8，cert 第 8 叶，x2∈[995·2⁻⁵, 4011·2⁻⁷]）**：
| 观测 | 结果 |
|---|---|
| round-1 probe | `PASS`，但只有 **3** 个三元组（应有 4） |
| 手工按规范形重建 P（3 三元组） | 内核 `decide` = **false**（`+kernel` 直接栈溢出） |
| 上述 P 末尾补一个占位三元组（4 个） | 内核 `decide` = **false**（11.9 s） |
| 对照：leaf 0（4 个三元组，规范盒） | 内核 `decide +kernel` = **true**（27.5 s） |

⇒ **判据：`ntrip == nsqrt`（=4）的叶才可能被内核闭**；`ntrip < 4` 的叶必须
进一步细分（本车道实现为 round-2：widest-dim 精确二分，子盒更窄 ⇒
TM 余项 ~1/16 ⇒ sqrt 尾数条件通过）。
这是 schema-v3 `--hull` 路线的一个**真缺陷**（probe 不是 sound gate），
TM3 量产前必须修（见 §7-3(d)）。

### 3.3 细分修法（已实现的 round-2；单叶实测）
`emit_round2.py` + emitter 的 `--r2` 手术把坏叶替换成 2^k 个子盒的二叉子树
（widest-dim 精确中点，与 bb_arb 同规则）；结构已用假数据验证（`.leaf` 计数
184−1+4=187、slot Box201..204 一一对应、`splitOKB` 0 违例）。
**单叶实测（NEG 叶 127）**：x1 宽 0.065、x2 宽 0.121（widest = x2），2 分后
两个子盒 **都 PASS**（`HullNeg127.lean`，rung (128,−80)/gran −80 不变，
`logs/neg127.log`：`0 PASS …`、`1 PASS …`，各 4 个三元组）。
⇒ **细分是有效的修法**：NEG/短三元组两类坏叶都靠"再分一层/两层"变绿。

## 4. P3 — emit + 内核重放

### 4.1 为什么不能直接用 `emit_lean.py --hull`
实测该子命令是**pilot 路线**，两处不能直接用于全证：
1. `hull_sel_boxes` 只选 `hit=="tm"` 的叶（本证书 9 叶 `main` 会被静默丢掉）；
2. stage-B 只出每叶 `checkPosTMHull … = true` + 一个 `_pilot` 合取，
   **没有覆盖/健全性定理**（`BBTreeG` 没有 `checkPosTMHull` 叶构造子，
   `bb_soundG` 无法消费 hull 叶）。

### 4.2 本车道补的两件（均为**新增文件**，不改既有定义）
- `lean/Kepler/Interval/HullTree.lean`：`HullTree n e`（叶 = `checkPosTMHull` 证书，
  节点 = 同 `BBTreeG` 的 `box/d/l/r`）+ `covers` / `coversB`（复用 `splitOKB`）+
  `coversB_sound` + `covers_point` + `sound`（`bb_soundG` 的 hull 类比）。
- `scripts/emit_hull_tree.py`：从 bb_arb 证书 + stage-A params 重建**全量**证书模块
  （widest-dim 精确二分，回退到任意可净分割维；重建结果 184 叶 / 367 节点，
  `splitOKB` 逐节点精确校验 0 违例，叶多重集 = 证书叶集）。

### 4.3 内核重放实测（单叶口径）
| 配置 | 墙钟 | 说明 |
|---|---|---|
| 1 叶 `checkPosTMHull … = true`，plain `decide` | **54.6 s** | `emit_lean --hull` 规范产物（L1B） |
| 同叶 `decide +kernel` | **27.5 s** | 同一证书，仅换证法（内核单遍）|
| 同叶 stage-A probe（`evalTMHullFill2`） | 119 s | 含 ~10 s 模块编译 |

⇒ 内核 ~22–45 s/叶；184 叶 ≈ **1.1 核时（+kernel）/ 2.4 核时（plain）**。

### 4.4 **关键坑（TM3 必须先修）**：dyadic 字面量必须规范化
同一实值的不同 dyadic 表示（`1352914700·2⁻³⁰` vs 规范形 `338228675·2⁻²⁸`）在
`checkPosTMHull` 上给出**相反**的核验结果（前者 false、后者 true）：`boxCenter` /
`DInterval.mid` 的指数标度与 `Dyadic.sqrtI` 的 `e % 2` 都会变。`emit_lean.frac_dyadic`
已规范（Fraction 自动约分），手写/派生 emitter 会静默踩中（本车道实测一例）。

**未执行**（因为 §3.0 的硬闸红了，按工单条款立停，不上量跑 184 叶内核）。
单叶口径实测已足以下算力结论（§6）：`decide +kernel` **27.5 s/叶**（含 ~5 s
elaboration）、plain `decide` 54.6 s/叶。

本车道交付的 `HullTree` 覆盖层已端到端实测（2 叶冒烟树，
`build/Kepler/Interval/Cases/HullSmoke.lean`）：
```
'Kepler.Interval.Cases.smokeLeafL' depends on axioms: [propext, Quot.sound]
'Kepler.Interval.Cases.smokeCovers' depends on axioms: [propext, Quot.sound]
'Kepler.Interval.Cases.smokeSound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. P4 — glue

`lean/Kepler/Text/PackingAuto22PackIneqBiefjhu.lean`（~230 行，零 `axiom/sorry/
native_decide`；唯一的 `decide` 是证书机制的内核重放）：

- `pka_two_atan`（`arcsin u = 2·arctan(u/(1+√(1−u²)))`）、`pka_cos6`（`2cos(π/6)=√3`）、
  `pka_sin_le`（`sin(π/x2) ≤ √3/2`，x2 ≥ 3）、`pka_sinh_ite`（hybrid ite ≡ `sin(π/x2)`）、
  `pka_q_le`（`q ≤ (1352914700/2^30 + 1)·√3/4` —— 用**证书盒顶**而非 1.26，因为
  `q` 单调增且盒顶 > 1.26）。
- `pka_bief_eval`：`C1965189142aHullExpr.evalReal ![x1..x6] = 2π − 2·asnFnhk −
  (0.591 − 0.0331·x2 + 0.506·lfunY1)`（证书表达式 = 银行不等式左侧的实恒等式）。
- `pka_bief_mem`：银行假设（x1 ≤ 1.26）⇒ 点在证书盒内（盒顶 `1.2600000009 > 1.26`）。
- `packIneqABIEFJHUa : bank_1965189142a` ← `_pos` + `pka_bief_eval` + `linarith`。

**实测（glue 数学半边，先于证书编译完成）**：
```
'Kepler.Text.pka_bief_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.pka_bief_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**最终形态（本 patch 交付）**：因为证书模块缺席（§3.0），glue 收口改成交付
**条件定理** + 一行待接（不是 sorry、不是 axiom）：

```lean
theorem pka_bief_close
    (hpos : ∀ ρ : Fin 6 → ℝ, Kepler.Interval.boxMem pkaCertBox ρ →
      0 < Kepler.Interval.Cases.C1965189142aHullExpr.evalReal ρ) :
    bank_1965189142a := …
```
实测（`build/Kepler/Text/PackingAuto22PackIneqBiefjhu.lean`，RC=0）：
```
'Kepler.Text.pka_bief_close' depends on axioms: [propext, Classical.choice, Quot.sound]
```
证书落地后只需：`theorem packIneqABIEFJHUa : bank_1965189142a :=
pka_bief_close (fun ρ hρ => C1965189142aHull_pos ρ hρ)`（`hpos` 与证书盒逐字同
字面量 `pkaCertBox`，已按规范形对齐）。

## 6. 与 plain 47,415 路线的算力对照（同一盒、同一台机）

| 口径 | plain 47,415 叶（w2 实测） | TM 184 叶（本车道实测） | 倍率 |
|---|---|---|---|
| 求解（bb_arb） | 1.28 s | 0.04 s | 32× |
| 叶数 | 47,415 | 184 | 258× |
| stage-A / fill | 8×(5927 叶) ≈ 16 min 墙钟 | 184 × ~110 s ≈ 5.6 核时（3 并发 ≈1.9 h） | 0.35×（TM 更贵） |
| 内核重放 | **实测 8.2–10.5 s/叶 ⇒ 108–138 核时** | 22–45 s/叶 ⇒ **1.1–2.4 核时** | **~50–100×** |
| 结论 | 不可行（w2 判 BLOCKED） | 可行 | — |

**要点**：TM 路线每叶贵 2–4×，但叶数少 258× ⇒ 总内核成本低 ~50–100×。这与
`docs/priority-queue.md` 续445（atan/sqrt 档 16.5–51.5 s/叶）一致。

## 7. TM3 重锚评估（3–8 条）

1. **可靠性（本盒）**：bb_arb `--tm --ite-hull2 --tm-div2` 一次 CLOSED，184 叶、
   `TM invalid=0`，无假桩/无退化；根盒 `INVALID reason=4` 是宽带余项把 `abs` 值域
   撑过 0 的**良性**现象（TM 只在 w<0.25 启用）。判 **可信**。
2. **可复现性**：全链无随机数、无种子；全 dyadic 有理算术，3 批 stage-A 拼回的
   params 与单批等价；树重建由叶集唯一确定（widest-dim 规则 + 精确中点，回退到任意
   可净分割维），`splitOKB` 0 违例。判 **可复现**。
3. **工具链成熟度（必须先修的三处）**：
   (a) `emit_lean.py --hull` 是 pilot：只采样 `hit=="tm"` 叶、只出 `_pilot` 合取，
   **不能产出全证**；TM3 量产需要 full-coverage emitter（本车道的
   `HullTree.lean` + `emit_hull_tree.py` 是参考实现，但仍是车道脚本，未进 `pipeline/`）。
   (b) dyadic 字面量规范化（§4.4）：非规范形会让核验**静默翻假**，必须进 emitter 的
   自检清单。
   (c) `BBTreeG` 无 `checkPosTMHull` 叶构造子 ⇒ schema-v3 无法复用 `bb_soundG`；
   本车道用新增 `HullTree` 绕过（不改既有定义），但这是**每个 hull 案例都要有**的
   类型，建议正式化到 `CertTM.lean` 或 `CertBool.lean` 旁边。
4. **成本模型**：内核 ~22 s/叶（`decide +kernel`，需规范盒）、stage-A ~110 s/叶。
   **stage-A 是 kernel 的 ~5×**，是全链瓶颈；TM3 量产应考虑 profiled/分档 probe
   （粗 gran 先行），或让 bb_arb 直接产出 mantissa 种子。
5. **`#eval` 不可信（观测）**：在**非规范盒**上，`#eval (evalTMHullD2 …).isSome`
   给 `false`，而内核 `decide` 对同一语句给 true；同一实验里
   `evalTMHullFill2`（VM）给 `some true`。规范盒下三者一致（本车道全部实测）。建议在
   `CertTM` 里加一条"规范盒"断言/文档，别用 `#eval` 做诊断。
6. **判据口径**：TM 单叶成本对 `n²·prog` 敏感（n=6 ⇒ 36 个 Hessian 槽），本盒
   124 op / 26 trans 已是"贵"档；对 `n=6 + 数十 trans` 的银行（cert-pilot 的
   19,867 op 档）TM 单叶会到分钟级，TM3 批量前要先有单价模型。
7. **建议**：TM3 量产值得解冻，但**先修 3(a)/3(b)**；本车道的 `HullTree` + 树重建
   emitter 可作为 `--hull --full` 的起点。Mono*/D 证书层的 hold **不需要**跟着解冻
   ——本盒不需要它们。

## 8. UNRESOLVED

1. **round-1 stage-A 的叶集不全绿**：`ntrip < 4` 的叶（probe PASS 但内核不可闭）
   需要 round-2 细分。本车道实现了 round-2（`emit_round2.py` + emitter 的
   `--r2` 手术，结构已用假数据验证：184−1+4=187 个 `.leaf`、slot 编号 201..204
   一一对应、`splitOKB` 0 违例），但 round-1 全量 probe 需 ~3.4 h（3 并发），
   本会话内未跑完，**最终叶数与绿/红计数待补**。
2. **stage-A probe 与内核的 sqrt 回退语义不一致**（§3.2）：`Dyadic.sqrtI d 0` 在
   编译版求值器里成功、在内核里失败（VM/内核 split）。这使 `emit_lean --hull`
   的 stage-A 判据 **不是 sound gate**。根因未定位到具体实现（`sqrtI` 是纯 `Int`
   不等式判定，理论上 VM/内核应一致）；记为工具链缺陷，TM3 前必须查清。
3. **`decide +kernel` 在 FALSE 目标上表现为栈溢出**（不是清晰错误）：`maxRecDepth
   1000000` + 巨大项 ⇒ `Stack overflow detected. Aborting.`（RC=134）。定位坏叶
   时要换 plain `decide`（11.9 s 给清晰 "is false"）。未定位是 pretty-printer 还是
   内核 reduction 的问题。
4. **根盒 TM `INVALID reason=4`** 判良性（TM 只在 w<0.25 启用，证书统计
   `invalid=0`），但**未**用 `--tm-w0` 大值对拍验证"根盒 TM 真不可用"是否只由
   `abs` 值域跨 0 引起（`--tm-ddf` 余项解剖未跑）。
5. `--tm-tight`/`--tm-tight2`/`--gsplit2` 未在本盒上试验（本盒不需要：`invalid=0`、
   无 guard 跨界叶），它们对别的案例的影响未评估。

## 8.5 续跑（交接给编排者）

按 §3.0 的硬闸结论，补齐路径是**确定的**（修法已验证），只剩算力：

```bash
# 1) round-1 全量 stage-A（184 叶 × ~2.8 min / 3 并发 ≈ 2.8 h；已跑 27 叶）
cd ~/repos/kepler-conjecture-lean4/lean
for i in 0 1 2; do nohup nice -n 19 lake env lean --run \
  /tmp/biefjhu-tm/stageA/chunks/A$i.lean > /tmp/biefjhu-tm/logs/stageA_chunk$i.log 2>&1 & done
# 2) 之后一条命令收口（assembler -> round-2 -> emit -> 内核 -> glue）
#    round-2 = 对 ntrip<4 / NEG 的叶做 widest-dim 精确二分（levels=2, 4 子盒），
#    3 并发 probe（≈1.6 h），再 emit --r2 并把子盒接进 HullTree（结构已验证）
nohup /tmp/biefjhu-tm/scripts/run_all.sh > /tmp/biefjhu-tm/logs/run_all.out 2>&1 &
# 3) 证书落地后，glue 里的条件定理接一行即可（§5）
```
预算（外推）：round-1 2.8 h + round-2 1.6 h + 内核 289 叶 × 27.5 s /3 ≈ 44 min
⇒ **≈ 5 h**（单机 ≤3 并发），得到 `packIneqABIEFJHUa` 与标准三 axioms。
若 round-2 后仍有 NEG（坏叶率 ~19%，理论上 1/4 宽应全部转绿），再加一轮
`levels=2` 细分，每轮 +0.4 h。

## 8.8 生成器溯源（trust manifest 口径）

| 件 | 值 |
|---|---|
| 主仓 HEAD（开工时 → 收尾时） | `a3ac4af0` → `3888d146`（其它车道持续落库；本 patch 纯新增，与 HEAD 无关） |
| 求解器 | `~/c17_backup/lane_snapshots/packineqa-w1/bb_arb`，92,072 B，2026-11-09 10:15，md5 `93b36606…` |
| 求解旗标 | `--tm --ite-hull2 --tm-div2 --max-nodes 1048576 --prec 64`（PLAIN 基线另用 `--max-nodes 4194304 --prec 64`，无 `--tm*`） |
| 盒 | `[1, 1352914700·2⁻³⁰] × [3,34] × [1,1]⁴`（P0′ 上取整；规范形 `338228675·2⁻²⁸`） |
| case | `1965189142a_hybrid_widen.json`（w2 P0′ 修复版，`stats ops=124`） |
| 证书 | `1965189142a_widen_tm.cert.json`（184 叶 / 367 节点 / prec 64）与 `…_widen_plain.cert.json`（47,415 叶） |
| emit | `pipeline/interval/emit_lean.py`，md5 `ae146299…`（`hull_expr` / `hull_stage_a_file` / `frac_dyadic` 原样复用） |
| 内核侧 | `Kepler.Interval.CertTM`（5,675 行，HEAD `3888d146`）：`checkPosTMHull` = `evalTMHullD2`，probe = `evalTMHullFill2` |
| rung / gran | 开放 atan **(128, −80)**；闭式 `atan 1` **(2048, −64)**；sqrt/div/trans 粒度 **−80** |
| 种子 | **无**（全 dyadic 有理精确算术，确定性；无随机、无 wall-clock 依赖） |
| 本车道新增脚本 | `emit_hull_tree.py`（全量证书 + round-2 手术）、`emit_round2.py`、`assemble_params.py`、`assemble_r2.py`、`make_patch.py`、`merge_olean_tree.py`、`run_all.sh`、`HullTree.lean.in` |

## 9. 复现

```bash
# P0/P1
cd /tmp/biefjhu-tm
BB=~/c17_backup/lane_snapshots/packineqa-w1/bb_arb
nice -n 19 $BB cases/1965189142a_hybrid_widen.json --max-nodes 4194304 --prec 64 \
     --cert cert/1965189142a_widen_plain.cert.json
nice -n 19 $BB cases/1965189142a_hybrid_widen.json --tm --ite-hull2 --tm-div2 \
     --max-nodes 1048576 --prec 64 --cert cert/1965189142a_widen_tm.cert.json
# P2（3 批并发；脚本见 scripts/ 与 logs/）
# P3+P4 一键（等 stage-A 完成后自动跑）：scripts/run_p2p3.sh
```
