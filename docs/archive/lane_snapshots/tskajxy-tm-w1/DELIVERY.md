# DELIVERY — tskajxy-tm-w1（TSKAJXY-XLLIPLS 单盒 TM pilot，给 nli* 流水线定标）

日期：2026-11-14。车道 `tskajxy-tm-w1`。HEAD 起点 `f2290c2a`（patch 在 `4b5bbca0` 上 apply-check 亦 PASS）。主仓 tracked **零改动**。
授权：用户 2026-11-14 明批的**单盒 certtm 专项 pilot**（仅 `TSKAJXY-XLLIPLS`）；
TM3 量产 / Mono\* / D 证书层未碰。

## 0. 结论（TL;DR）

**胶水（glue）完成且标准三；证书路线 NO-GO，且不是"工时不够"而是两把独立的锁。**

1. **glue（可复用资产）**：`Kepler/Text/TskXLLIPLSLemmas.lean` + `Kepler/Text/PackIneqTskXLLIPLS.lean`
   （259 行，patch 已备）。三条定理 axioms = **`[propext, Classical.choice, Quot.sound]`**，
   零 `sorryAx`、零新公理：
   - `tsk_eval`：`TskXLLIPLSExpr.evalReal ρ = gamma4fgcy ρ₀…ρ₅ lmfun`（**对全 ℝ⁶ 成立**，无需盒前提）；
   - `tsk_mem`：bank 盒 ⊂ 证书盒（四个 dyadic 端点逐一对表）；
   - `packIneqTskXLLIPLS_of_hull`：条件收口（hHull 显式前提）。
2. **锁 1（精度饱和，先决）**：3/3 采样叶在 `checkPosTMHullC` 镜像下 **NEG**（loBound ≈ −2^186）。
   切片实验定位到形态：单 `dihY`（1,065 节点）PASS 且界紧（≈2.0，真值 2.2）；`Σ6 lmfun·dihY`
   （6,534 节点）PASS 但界已饱和到 **1.4e−48**（真值 ~13，即 100% 误差）；全式（19,614 节点）
   必然穿零。**atan rung 是精度旋钮**：N=128→512 把 S6 的界从 1e−48 抬到 0.125（47 个数量级），
   但耗时 150×（4 s → >600 s）。⇒ 即使时间无限，本证书在这个 checker 配置下**内核也过不了**；
   `bb_arb` 侧能闭合是因为它自己有一套更紧的 TM 引擎（`--tm-prec 256` + div2/loa 通道）。
3. **锁 2（成本）**：6,512 叶 × 454–480 s/叶（镜像实测）≈ **36 CPU·天**；内核侧按 BIEFJHU
   mirror→kernel 比值 1–2× ⇒ **36–72 CPU·天**。6 h 窗口覆盖 **0.7%** 的树。
4. **候选 B 勘误**：`QZECFIC wt0` 实测**同样不闭合**（`invalid=32,769`，全为
   `sqrt/log底非正`，`max_nodes` 到顶）⇒ 工单 §3.5 的"全档 NEG 就切 B"在本轮**不能照办**；
   正确顺序是**先补 kernel 的 div2/loa 规则**（或产出 guard 定号叶），再谈下一盒。

## 1. 实测标定表

| 量 | 实测 | 证据 |
|---|---|---|
| 原始格数（HOL/2012） | 1,826（scout 引用） | `reference/flyspeck/.../qed_log_2012.txt` |
| **TM 叶数** | **6,512** | `logs/bbarb_full.log`：`CLOSED: leaves=6512 nodes=13023` |
| 树节点 | 13,023；深度 8–21（中位 14） | 同上 + `emit_hull_tree.rebuild` 复算一致 |
| 叶类型 | 全 `hit=tm`（零 plain/main） | cert json |
| 生成秒数 | **50.6 s**（C++ 单核） | 同上（`--gsplit2` 无差别：50.3 s / 6,512 叶） |
| 表达式节点 | **19,614**（sqrt 79 / div 165 / atan 143 / ite 60 / abs 18 / sin,cos 0） | `certs/expr.txt` + `certs/TskXLLIPLSBase.lean` |
| 发射体积 | Base.lean 166,866 B（表达式文本 164,385 字符） | `certs/TskXLLIPLSBase.lean` |
| Base 编译 | rc=0，**6.4 s**，峰值 RSS **1.12 GB**，olean 1.25 MB | §E5 |
| **内核 s/叶（代理）** | **454 s**（叶 657）/ **~480 s**（叶 0）——镜像 `tmHullLeafProbeC` | `logs/probe_leaf657_run.log` / `probe_leaf0_run.log` |
| 镜像内存峰值 | 866 MB（叶 657 单独跑） | `/usr/bin/time -l` |
| stage-A 抽样结果 | **3/3 NEG**（叶 0 / 657 完整；6277 >25 min 杀） | 上述日志 |
| glue 编译 | 两模块 rc=0/err0，3.6 s + 4.8 s，峰值 RSS 0.89 / 0.92 GB | §E5 |
| 总工时 | 本车道 ~50 min（含 3 次探针 8–25 min） | — |

## 2. 成本模型（对 BIEFJHU 300 叶标定）

| 量 | BIEFJHU (w2) | TSKAJXY (本盒) | 比 |
|---|---|---|---|
| 表达式节点 | 124 | 19,614 | **158×** |
| ite | 1 | 60 | 60× |
| 超越节点（sqrt+atan） | 4+26 = 30 | 79+143 = 222 | 7.4× |
| 叶数 | 300 | 6,512 | 21.7× |
| 镜像 s/叶 | ~15 s（估） | **454–480 s** | ~30× |
| 内核 s/叶 | 10–28 s | 未实测（≥镜像量级） | — |
| 全量重放 | 49 min | **36–72 CPU·天** | ~1,000–2,000× |

**结论**：s/叶 大致随**表达式节点数**线性（158× 节点 → ~30× s/叶，其余被 TM 的超越节点占比吃掉），
而**叶数又随 prog 的 ite/尺寸暴涨**（21.7×）。两因子相乘 ⇒ 单盒 10^3 CPU·h 量级。
nli\* 的 54 条若按此模型，需 **10^4–10^5 CPU·h**，不是"多排窗口"能解决的。

## 3. 两把锁的机器证据

### 锁 1：内核检查器缺 div2/loa 规则

| 实验 | 结果 |
|---|---|
| `bb_arb --tm --ite-hull2 --tm-div2` | `CLOSED 6512 叶`，`invalid=0`，`div2 认证 n=54 saved=54` |
| `bb_arb --tm --ite-hull2`（去 div2） | 仍 6,512 叶，但 **`invalid=3`，原因全 `div越零`**，定位 `div 失败 ip 表: 221@225t(x3,s1)` |
| `tmHullLeafProbeC`（C 变体镜像，= `checkPosTMHullC` 的对应物） | 叶 0 / 657 均 **NEG**，loBound ≈ −2^186，**43/79** triples |

读法：证书在 bb_arb 侧成立**只因为** div2 通道；Lean 侧同一节点走 TM 区间倒数，分母跨 0 ⇒
误差 2^186 ⇒ 该叶判负，并且误差沿树向下传染（36 个 sqrt 的 `fB.lo−W>0` 失效 → fallback）。
两种盒宽（1.0e-2 与 2.5e-3）给出完全相同的 43/79 与同量级 loBound ⇒ 与盒宽无关，纯结构。
BIEFJHU 全通的原因：它的唯一 guard 的非选中分支里没有除法。

### 锁 2：成本（见 §2）

## 4. 可复用资产（下一盒直接吃）

1. `Kepler.Text.TskXLLIPLSLemmas`：`tsk_pi4` / `tsk_h0` / `tsk_acos` / `tsk_cos_two_arctan` /
   `tsk_lmfun_ite` —— `emit_rpn.py` 的四类内联（`pi→4·atan 1`、`h0→63/50`、`acos` 半角、
   `ite(c<0)` 守卫）的归一引理，任何 case JSON 的桥都要用。
2. `Kepler.Text.PackIneqTskXLLIPLS`：`gamma4fgcy` 的 `evalReal` 桥（**对全 ℝ⁶**）+ 盒成员桥 +
   条件收口。族 #1/#2/#3/#8（≥15 条 nli\*）的主支都用 `gamma4fgcy`，**换盒只需换 Base 与盒界**。
3. `scripts/tk_base.py`（case→Base+manifest）、`scripts/tk_probe.py`（全叶镜像探针，带 idx 分块）、
   `scripts/tk_kernel_probe.py`（单叶内核计时模块）、`scripts/emit_hull_tree.py`（w2 版，`--mod` 通用）。
4. `certs/PackIneqTskXLLIPLSClose.lean`：证书落地即插的 closer（**不入本 patch**，因证书模块不存在）。

## 5. 收口状态

- **未收口**。`Assembly.lean:980` **未动**（`nliTskXLLIPLS : bank_TSKAJXYXLLIPLS := sorry` 保持原样）。
- 交付物是**条件收口件**：`packIneqTskXLLIPLS_of_hull (hHull : ∀ ρ ∈ tskCertBox, 0 < Expr.evalReal ρ)`，
  hHull 由证书顶层的 `TskXLLIPLS_pos` 供给（closer 已备）。
- 删除面：**0 条 sorry**（本 patch 只增两文件，不改任何既有陈述）。

## 6. 残余精确清单（交编排者）

1. **BLOCKED-A（结构）**：`checkPosTMHullC` 需要 div2/loa 规则（或 `--gsplit2` 型 guard 定号叶）才能
   吃本盒证书。建议新建 checker 变体（如 `checkPosTMHullD`），规则来源：`bb_arb.c` 的 div2 通道 +
   `CertTM.evalTMHullD2C` 的 div 分支。这是**新工程**，不是本 pilot 授权面。
2. **NO-GO-成本**：36–72 CPU·天/盒（单核单 lean）。即使锁 1 解开，也需要 ~10^2 提速
   （分片并行 × 更强 rung / 更粗 TMParams 粒度 / 更小的 prog）。
3. **候选 B 勘误**：`QZECFIC wt0` 的 bb_arb 证书不闭合（`invalid=32,769` `sqrt/log底非正`），
   不能作为"止损即切"的目标；需要先查它的 sqrt 底退化（y1=y2=y3=1 点盒 + hminus 哑元）。
4. **UNRESOLVED-1**：误差累积的**逐节点归因**未做（`CertTM` 无逐节点 trace 设施）。
   已排除"单个坏分母"（切片实验）；剩下的两个嫌疑：(a) `atan` 输出的 2^-80 粒度在 6k+ 节点上
   累积；(b) `sqrt` 的 `sc` 相对mantissa 在 `fB.lo−W` 变薄后放大。二者都指向
   "检查器需要 `--tm-tight` 型收紧或更小的表达式"，而不是某个数学错误。
5. **UNRESOLVED-2**：内核 `decide +kernel` 的真实 s/叶未测（无 faithful 全 triple 叶）；镜像
   454–480 s 是下界代理（BIEFJHU 经验 kernel ≈ 1–2× mirror）。

## 7. 纪律核查

- 主仓 tracked 零改动（`git status` 空）；全部工作在 `/tmp/tskajxy-tm-w1` + 快照。
- 零新增 `axiom`/`admit`/`native_decide`/`sorry`；未改任何既有陈述；未新增 registry id。
- 并发：全程单 lean（起编前 `pgrep -x lean` ≤2；与 `ocbicby6t4-w1` 并存时各自 1 个）；
  `nice -n 19`；pressure 全程 1；无 orphan（后台探针带 PPID 自检，两次手动收线）。
- 未跑 `lake build` / `auto_gate` / 地图仪器 / root 探针；未 commit / 未 push。
- 数字口径：全部带日志/文件出处；估 vs 实测已分别标注（§2 的 BIEFJHU 侧"~15 s 估"沿用 w2 快照）。
