# DELIVERY — `mvt-collapse-checker-w1` (2026-12-03)

> 车道：`mvt-collapse-checker-w1`（研究性 pilot：HOL `allow_derivatives` 单调端点代入
> / corner-collapse 的 NLI6 可选节点 + soundness + 829 实测）。
> 主仓 `~/repos/kepler-conjecture-lean4`，基线 **`83af55139`**；
> 工具链 Lean 4.32.2（主仓 `.lake` 默认池）；车道 `/tmp/mvt-collapse-checker-w1/`，
> 快照 `~/c17_backup/lane_snapshots/mvt-collapse-checker-w1/`。
> **本车道 tracked 零改动；未新增 `axiom`/`sorry`/`admit`/`native_decide`；不做量产、不接线。**

## §0 判词

| 项 | 判词 | 证据 |
|---|---|---|
| Phase 0 语义 / soundness 命题 | **GO**（无需新公理；数学核心前序 `mvt-collapse-kit-w1` 已落库） | `GAP.md`；`MVTCollapse.lean:76-81,88-121,158-193,380-440` |
| 可选新证书节点 | **CLOSED（新增文件，零既有定义改动）** | `impl/CollapseCheck.lean`：`CollapseCert` / `toParent` / `toFace` / `facePair` / `faceBoxOK` / `checkCollapseCert` |
| 包装 soundness | **CLOSED（标准三）** | `checkCollapseCert_sound` `#print axioms` = `[propext, Classical.choice, Quot.sound]`（`logs/collapsecheck_03.log`） |
| 合成 1D 探针 | **PASS** | `probe/Probe1D.lean`：父 slack 失败 / collapse 通过 / 面闭合 / 端到端标准三；负控 5 条 |
| 合成 2D 包装探针 | **PASS** | `probe/ProbeWrap2D_full.lean`：`cc2Check` kernel true，`cc2Sound` 标准三，3 条负控 kernel false |
| 829 真实子盒验证 | **数据级 CLOSED；`JetEqN` UNRESOLVED** | `probe/Real829Check.lean`：sub 3 根盒真实 jet 上 `checkCollapse` fires（axis 3 hi / 4 lo），父 slack 失败，错侧拒绝；面 inflation 缩小但**同分辨率不闭合** |
| Phase 2 叶数（HOL 忠实多目标规则） | **0 减叶**（sub 3 / 0 / 5 均 `collapses=0`） | `logs/bb_sub3_sound.log`、`logs/bb_sub0_5_sound.log` |
| per-target（混合目标）collapse | **UNSOUND（负控）** | 假覆盖 1 leaf；`logs/bb_sub3.log`，§4.2 |
| 全 333 箱 / 量产 | **未做（UNRESOLVED）**，不外推 | §5 |

**一句话**：新节点与 soundness 已落（标准三、零新增公理）；合成例端到端 PASS；
真实 829 数据上定号检查可触发；但 **HOL 忠实多目标 collapse 在实测的 829 代表盒上
一次也未触发**（f1/f2 的 `dPB` 定号方向不一致），叶数无下降；把规则放宽成
per-target 会产生**不健全的混合目标覆盖**（负控）。这是「当前表示 / 当前引擎 /
当前 3 箱」的实测判词，不是数学 NO-GO。

## §1 `collapse(i, side)` 语义与 soundness（详见 `GAP.md`）

- 盒 `B = Box lo hi`，`J : HOL2JetN B c wQ f`；`PBqN J i` 为 `∂_i f` 的盒包络
  （`Sem.lean:130,307`）；数据检查 `checkCollapse w X ⟨i,side⟩`
  （`MVTCollapse.lean:76-81`）：`side=lo` ⟺ `0 ≤ (dPB w X i).lo`，
  `side=hi` ⟺ `(dPB w X i).hi < 0`。
- **命题**：`side=lo`（`∂_i f ≥ 0`）⇒ `∀ x∈B, f(update x i (lo i)) ≤ f x`；
  `side=hi`（`∂_i f ≤ 0`）⇒ `∀ x∈B, f(update x i (hi i)) ≤ f x`。终端：面正 ⇒ 盒正。
- 方向：NLI pass = 正性 ⇒ 塌缩**最小面**（`lo` 侧 `∂≥0`，`hi` 侧 `∂<0`）；
  HOL `has_monotone` 是反例搜索、保留**最大面**（`allpos→z`，`allneg→x`），
  单调性定理相同、面相反。HOL 形式证书节点 `Result_mono(mono_status list, child)`
  （`certificate.hl:22-24`，`m_verifier.hl:1259-1310`）的 Lean 镜像即本包装。
- `Jet.g` 只是**中心点**梯度；盒上定号必须用 `dPB`（Hessian 行和），与
  `Sem.lean:558-560` 的 pass 终端（`pos_of_slackN`）互补而非替代：collapse 终端
  **换掉** slack 前提为「父盒定号 + 面终端」，结论同为 `∀x∈D, 0<f x`。

## §2 新文件 `lean/Kepler/Text/TaylorSecond/NLI6/CollapseCheck.lean`（561 行）

| 名称 | 作用 |
|---|---|
| `CollapseCert n` | `nodes` + 父盒(`parentLo/Hi/Cq/Wq`) + 面盒(`faceLo/Hi/Cq/Wq`) + `mono : CollapseNode n` |
| `toParent` / `toFace` | 同一 `nodes` 的两个 `NLICert` |
| `facePair` / `faceBoxOK` | 面盒必须 = 父盒按 `mono` 钉住端点的盒（数据检查） |
| `checkCollapseCert pre cc` | `nodes.all pre ∧ faceBoxOK ∧ (父 fold 根 jet 过 checkCollapse) ∧ checkNLI pre toFace` |
| `mkCtxBox` | 通用盒上下文构造（同 `T11Pilot.Common.mkCtx` 的义务，`n` 泛型） |
| `mono_along_of_partial_nonneg/_nonpos` | 点值导数号 ⇒ 沿轴单调（MVT；中间面不必含父中心） |
| `pos_of_collapse_lo_of_deriv` / `_hi_of_deriv` | 面正 ⇒ 盒正（点值导数形式） |
| `checkCollapseCert_sound` | **包装 soundness**：`hfun`（同一 `nodes` 两 `sRoot.f` 相等）+ 面 `checkNLI_sound` + 父 `checkCollapse` ⇒ 父盒正性 |

- **零既有定义改动**：`NNode`/`NLICert`/`evalStep`/`checkNLI`/`dSlackOk`/`MVTCollapse`
  全部原样复用。面终端就是既有 `checkNLI`。
- `hfun` 是唯一未由检查器内部消去的接口前提（HOL 证书总是对**同一函数**读）；
  同 `nodes` 时由 `rfl` 消解（2D 探针的 `cc2Fun`）。
- 一包装一次塌缩；多轴 = 包装的逐层组合（HOL 的 `mono_status list` 的逐步形式）。
- 规模：文件 561 行（结构 + checker + 上下文构造 + 辅助引理）；其中
  `checkCollapseCert_sound` 本体 **198 行**，未触发 400 行止损线；3 轮编译收敛
  （无结构性卡死）。

## §3 Phase 1 结果

### §3.1 合成 1D（`probe/Probe1D.lean`，rc=0，5.54 s / 5.61 GB）

`f(x)=x²` on `[1,3]`：`parentSlackFails=false`（`v=4, infl=5`）；
`checkCollapse lo=true`（`dPB=[2,6]`）；`hi=false`；面 `x=1` slack true；
`endToEnd : ∀x∈[1,3], 0<x²` 标准三。负控：非单调 `dPB=[−2,2]` 双侧 false；
递减 `3−x` hi true / lo false；边界 `dPB=[0,4]` lo true（`0≤0`）/ hi false。

### §3.2 合成 2D 包装（`probe/ProbeWrap2D_full.lean`，rc=0，6.7 s / 5.69 GB）

`f(x,y)=x·y+1/2` on `[0,1]²`，共享 5 节点 DAG，父 slack 恰 0（既有终端拒绝），
`dPB(axis0)=[0,1]`，面 `x=0` slack `1/2`。

- `cc2Check : checkCollapseCert pre2 cc2 = true`（kernel，`[propext, Quot.sound]`）
- `cc2Sound`（包装 soundness 端到端）= 标准三
- 负控（kernel false）：错侧、错端点（面钉 `x=1`）、非单调父盒 `[-1,1]²`
- `cc2Fun : sRoot父.f = sRoot面.f` = `rfl`

### §3.3 真实 829 子盒（`probe/Real829Check.lean`，rc=0，5.25 s）

对象：`subboxes_829.json` **sub 3** 根盒（msec 749，`LLLLLFFF`）；数据 =
`f829.F1AST` exact Fraction kit（2^-256），`g=−f1`。kernel：

- `parentSlackFails`：父盒 pass 终端失败；
- `collapseHiAxis3` / `collapseLoAxis4`：真实 `dPB` 定号（`∂₃f1∈[709,2757]`、
  `∂₄f1∈[−1362,−375.7]`），检查通过；
- `wrongSideAxis3LoFalse`：错侧拒绝；
- `faceSlackFails`：axis-4 `lo` 面**同分辨率仍失败**（诚实记录，单步不闭合）；
- `faceInflShrinks`：面 inflation 严格更小。

**限制**：这是数据级验证（发射器侧义务）；真实 829 表达式的 `JetEqN` 未在 Lean
形式化，端到端 829 证书不在本 pilot。

## §4 Phase 2：829 B&B 叶数对照（同一 packed 引擎 = pilot `fastjet`/`f829`）

### §4.1 忠实 HOL 多目标规则（`py/bb_collapse.py`）

规则：当一个胞上**所有仍可能为负的目标**（f1、f2 都未闭合）在**同一轴同一方向**
`dPB` 定号时，才把它们一起推到最大面（HOL `has_monotone`/`going_strong`）。

| 箱 | plain leaves / evals / guards / wall | collapse leaves / evals / collapses / wall |
|---|---|---|
| sub 3（1.120× HOL） | 4626 / 9251 / 14 / 171.3 s | **4626 / 9251 / 0 / 174.8 s** |
| sub 0（0.799×） | 1974 / 3947 / 25 / — | **1974 / 3947 / 0 / 74.8 s** |
| sub 5（0.119×） | 1104 / 2207 / 18 / — | **1104 / 2207 / 0 / 43.0 s** |

**结论**：三个代表盒上 `collapses=0` —— 全目标同向单调条件一次未成立，
叶数零下降。原因（实测）：f1 的 `dPB` 在多数轴定号，但 f2 的 `dPB` 在同轴跨 0
（粗盒还触发 `InvCrossZero`：VB 通道跨 0，`guards` 14–25/cell-set）。

### §4.2 负控：per-target（混合目标）collapse —— **不可引用**

`logs/bb_sub3.log`（**UNSOUND**）显示 per-target 规则给 1 leaf / 5 evals；
该叶由 f2 闭合而 collapse 是 f1 的 ⇒ 分划不成立（父盒未被任一 disjunct 覆盖）。
**该 1 叶数字是假覆盖，不得当作收益引用**。它证明：去掉全目标同向条件 =
失去 disjunction 的保持。

### §4.3 per-target 齐次对照（`py/bb_target.py`，单 disjunct 叶）— **UNRESOLVED（预算）**

该对照回答「叶证书固定证一个 disjunct 时，单目标 collapse 的减叶」。f1-only plain
搜索在 60000 evals cap 内未收线（CPU >1.5 min 仍在跑；f1 单独覆盖比 disjunctive 树
深得多），按 AGENTS §7 止损，**未完成、不报数字**。脚本与命令留在 `py/bb_target.py`；
后续若需要：`python3 -I py/bb_target.py 3 <cap>`。

## §5 UNRESOLVED / 限定（AGENTS §7.2 口径）

| # | 项 | 限定 |
|---|---|---|
| U-1 | 全 333 箱叶数 | **未测**；只报 sub 3 / 0 / 5 实测，不外推 |
| U-2 | 真实 829 的 `JetEqN` / 端到端证书 | 未形式化；§3.3 是数据级 |
| U-3 | `hfun`（同一 `nodes` 函数一致） | 探针用 `rfl`；一般 `NLICert` 需要 same-nodes 归纳引理（未做） |
| U-4 | 多轴 collapse 的单一包装 | 未做；现为逐层包装组合（HOL list 的逐步形式） |
| U-5 | 面覆盖 certificates | 面若需细分，面证书是 cover tree（非单 `NLICert`）；包装的 `hfun` 接口按单证书设计 |
| U-6 | 严格性 | checker `hi` 用 `<0`（HOL 口径）；数学 `≤0` 足够（kit U-5 未改） |
| U-7 | 量产/接线 | **不做**（工单明确 pilot） |

## §6 交付物 / 复验

- `patch.diff`（26,895 B）：**纯新增** `lean/Kepler/Text/TaylorSecond/NLI6/CollapseCheck.lean`
  （561 行），双侧 `a/lean/... b/lean/...`；主仓 `git apply --check` **PASS**。
- `GAP.md`、`Evidence.md`、`logs/`、`probe/`、`impl/`、`py/`。
- 复验：
  ```bash
  cd lean && source ~/c17_backup/orch_guard.sh && guard_wait
  nice -n 19 lake env lean /tmp/mvt-collapse-checker-w1/impl/CollapseCheck.lean   # rc=0
  nice -n 19 lake env lean /tmp/mvt-collapse-checker-w1/probe/Probe1D.lean        # rc=0
  nice -n 19 lake env lean /tmp/mvt-collapse-checker-w1/probe/ProbeWrap2D_full.lean # rc=0
  nice -n 19 lake env lean /tmp/mvt-collapse-checker-w1/probe/Real829Check.lean   # rc=0
  cd /tmp/mvt-collapse-checker-w1 && python3 -I py/bb_collapse.py 3 plain,collapse
  ```
- 主仓 `git status --porcelain` 收线时见 §7（本车道零 tracked；并行文档车道改的
  `docs/nli-campaign.md` / `docs/priority-queue.md` 不是本车道产物，未触碰）。

## §7 纪律自查

- 未新增 `axiom`/`sorry`/`admit`/`native_decide`；探针 `decide +kernel` 仅数据判定。
- 编译全程单文件、`lean ≤3`、过 `orch_guard.sh`；无 `lake build`/`auto_gate.sh`/地图仪器。
- 车道池未建（未复制主池）；主仓 `.lake` 只读（`lake env lean` 不写 olean）。
- 快照 0 symlink；`SHA256SUMS` 收线生成。
