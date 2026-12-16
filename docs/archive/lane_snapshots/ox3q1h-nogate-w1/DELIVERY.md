# DELIVERY — 车道 `ox3q1h-nogate-w1`（ox3q1h 双前线：46 LINEAR 源 + 184 γ4 角点表证书与 Lean 形状）

> 2026-11-17 停轮。主仓 tracked **零改动**（全程 `git status` 无 tracked 变更）。
> 工作区 `/tmp/ox3q1h-nogate-w1/`；快照 `$S`（含 `wip-tmp-mirror/` 全量镜像）。

## 0. 三行结论

1. **前线 1 完成 + 编译验证**：`Ox3q1hLin46.lean`（46 条 `ox3q1hP25` LINEAR 合取，
   陈述逐字、纯 linarith）探针 **RC=0 / error 0 / sorryAx 0 / 46/46 标准三**
   （`logs/probe_lin46_v3.log`，wall 58 s）。精确有理余量 46/46 > 0，
   最小 1.4155960853703958516e-7（idx 100），与 g4feas 浮点差 < 5e-6。
2. **前线 2 证书数据全量就绪**：48 盒 outward 盒模型、64 角点/盒、
   去重 **1,040 点**、逐点 18 槽 dihY + volY + S + D + γ4 dyadic 包络
   （60 dps + 1e-10 slack + 外向 2^-60 舍入，float 交叉校验 1040/1040）；
   逐合取角点表下界 **184/184 全正**（最紧 #147/#149 ≈ 3.02e-4）；
   凹性普查裁决 138 条纯角点路由 + 46 条曲率-rebate 路由，
   **KREBATE/SPLIT_PLAN/Y4_PATCH 三表证明 184/184 rebate 后全正**
   （最小 1.33e-4 @ idx 71）。
3. **Lean 形状已定型到可编译**：`Ox3q1hCornerPilot.lean`（3 点全链 +
   #147 showcase，1,529 行）四轮探针迭代（错误 100+ → 逐类清零），
   终版在飞（v4，见 §4 状态）。剩余义务 = 逐盒 |f''| ≤ K 双侧二阶导
   包络（`Gamma4Concave` 机制）+ 全量发射（§6 预算）。
4. **【2026-11-17 续修增补】S2 Batch 1（rebate 归约引理）完成**：
   `Ox3q1hRebate.lean`（130 行，纯 Mathlib）三定理
   `descend_step_le` / `exists_vertex_descend` / `exists_vertex_rebate`
   探针 **RC=0 / error 0 / 全标准三零 sorryAx**（`logs/probe_rebate_v6.log`）；
   编排者已落库 **6fc8db4b**（namespace Kepler.Text 惯例）。NOGATE_PLAN §6 的
   "S2 内 60 行归约引理" 义务就此闭合。
5. **【增补】Pilot B3 尾部全绿**：`Ox3q1hCornerPilot.lean`（1,787 行）
   探针 **RC=0 / error 0**，P0938/P0768/P0884_g4_bounds + cvp_conj147 四顶层
   定理全标准三零 sorryAx（`logs/probe_pilot_v41.log`）。根因全是
   **发射器路由级 bug**（负实参直送 cvp_atan_of / B3-native 缺 shift 分支 /
   eps 未与 sl.eps 错开），修复全在 `scripts/pilot_emit.py`（已落快照）；
   v37→v41 全部 log 留档。**S3 量产的发射模板就此定型。**
6. **【增补】S2 余量基座**：`Ox3q1hSliceRebate.lean`（138 行 / 3 定理，
   namespace Kepler.Text，import Kepler.Text.Ox3q1hRebate）探针
   **RC=0 / error 0 / 三定理全标准三零 sorryAx**
   （`logs/probe_slicerebate_v4.log`）：
   `rebate_of_concave_shifted`（chord-rebate：ConcaveOn(f − K/2·t²) ⟹
   min(f a)(f b) − K(b−a)²/8 ≤ f t）+ `slice_hper`（hper 前提提升）+
   `exists_vertex_rebate_of_shifted_concave`（S2→S4 组合接口，陈述带
   hx: x∈box 前提）。patch 落快照 `patch_slicerebate.diff`。
   **剩余义务 = 48 盒×6 槽数值 K 的 dyadic 包络（Gamma4Concave 机制）**
   ——即 hsl 假设的具体供给，之后 S3 量产（pilot 模板已定型）。

## 1. 交付物清单（全部在快照 `$S`）

### lin46/（前线 1，可直接落库）
| 件 | 说明 |
|---|---|
| `Ox3q1hLin46.lean` | 46 定理，873 行，import PA25+NliBanks17；陈述 = PA25 合取 idx 0,5,…,225 逐字（`pa25split.py` 切分与 g4feas conjuncts.json **0 mismatch**） |
| `LIN46_MARGINS.tsv` | 46 条精确分数余量 + g4feas 浮点对照 |
| `LIN46_WIRING.md` | 接线设计：230 分量 `⟨…⟩` 按 idx 混排；γ4 bank 出逐合取定理；中间态不动 Assembly |
| 验证 | `logs/probe_lin46_v3.log`（RC=0；axioms 全标准三）|

### corner184/（前线 2 数据 + 形状）
| 件 | 说明 |
|---|---|
| `BOXES_EXACT.tsv` / `POINTS.tsv` / `BOX_CORNERS.tsv` / `corners.json` | 48 盒 outward 有理盒；1,040 去重角点；逐合取 64 角点映射 |
| `POINT_CERTS.tsv` | 逐点 volY/S/D/γ4/槽1 dihY dyadic 双边包络（g4cert.py） |
| `CONJ_TABLE.tsv` / `conj_table.json` | 逐合取角点表下界（精确分数）：**184/184 > 0**；最紧 #147/#149 ≈ 3.02e-4 |
| `CONCAVITY_CENSUS.tsv` / `routes.json` | 逐合取×逐坐标二阶差分普查（3^5×11 网格）：138 CORNER / 46 凹性破（35 y4-only + 11 tm1≡1 mod 5） |
| `KREBATE.tsv` / `SPLIT_PLAN.tsv` | 曲率-rebate 可行性：**184/184 可行**；11 条 tm1 4 宽坐标劈分 m∈{3,4,5}，rebate 后全正（最小 1.33e-4） |
| `Y4_PATCH.tsv` / `y4_patch.json` / `patch_points.json` | 35 条 y4-only：face-corner + y4 分段凸性 rebate，k=1（34）/k=2（idx 16），**patched 全正最小 9.16e-5**，L≈0.42–0.46 |
| `Ox3q1hCornerPilot.lean` | 形状定型模板（1529 行 / 68 定理）：P0938（B1 全槽）+ P0768 + P0884（含 9 个 B3 槽）全链 + `cvp_conj147_at_P0938` showcase |

### scripts/（全链生成器，可复现）
`pa25split.py`（逐字切分）、`lin46_verify.py`（精确验证）、`lin46_emit.py`、
`g4boxes.py`（角点枚举）、`g4cert.py`（证书引擎，含 dyadic 舍入与交叉校验）、
`concav_census.py`、`krebate.py`、`y4patch.py`、`pilot_emit.py`、
`guard_probe.sh`（带-护栏探针）。复用 g4feas 的 `g4core.py`/`margin_engine.py`。

### 文档
`NOGATE_PLAN.md`（施工总计划：四层架构、路由仲裁、预算、风险）、
本文件。math5 同款配方的对照与差异见 NOGATE_PLAN §5。

## 2. 关键机器事实（本车道实测，可复现命令见 NOGATE_PLAN §8）

1. 230 合取逐字切分（括号平衡 split）：与 g4feas `conjuncts.json` raw 逐条相等。
2. 46 条 LINEAR 精确余量（Fractions，π 取 Mathlib d20 括号、hminus 取
   nb17 括号）：最小 1.4156e-7 > 0。
3. 角点模型 = 单 outward 有理盒（无 hminus 分支）：48 盒全为 2 候选/坐标
   （lmfun kink 2.52 全部只出现于端点），64 角点/盒，去重 1,040 点。
4. atn2 分支普查（精确 |Δ4|² < R 判据）：**B1 = 14,443（99.2%）、B3 = 117
   （13 点）、B2 = 0**——B3 形状（−π/2 − atan 支）已在 pilot 定型。
5. 凹性普查破口 = tm1 族的 B·∂²dihY 净凸残余（净 f'' ≈ +0.018…+0.24）；
   **净 K rebate + 宽坐标劈分 m∈{3,4,5} 后 184/184 闭合**。
6. norm_num 规范形（探针三分钟学到的硬约束，已写进生成器）：
   小数被规范化为**既约分数**，√(n/d) 当 d 为完全平方时化为 √n/√d；
   `rw` 匹配必须用同形；`-a/b` 在 Lean 4 解析为 `(-a)/b`。

## 3. 探针史（Ox3q1hCornerPilot，全部留档 logs/）

| 轮 | 结果 | 修复 |
|---|---|---|
| v1 | 92 错 | `g4v_pi_bounds` 全名（命名空间≠模块名）→ 改 Mathlib d20 |
| v2 | 16 linarith | 16 条含 hplus 原子 → 补 `hplus = 1.3254` 方程（Lin46 已按此发射，v3 RC=0） |
| v3(pilot) | >100 错 | ①`g4v_*` 不在 PA25 闭包 → import Gamma4ValCornerKit；②cvp_div_neg_lt 证明符号+field_simp；③eq/bounds 改 norm_num 分数规范形 + hsq 反写 |
| v4 | 截断杀死（死前 0 error）→ 本回合重启 | m2arg 取反号归属 `-((N:Real)/D)`；∧链投影 `.2.1` 路径 |
| v4' | **在飞** | — |

## 4. Pilot 探针状态（v5–v35，14 轮迭代，全部留档 logs/probe_pilot_v*.log）

* **B1 族（P0938 + P0768，24 槽 × 全链 + S/D/g4 装配）编译 CLEAN**：
  v22–v24 轮确认 P0938/P0768_g4_bounds = 标准三（v13 即已首次达成；后续轮
  仅 B3/shift 尾部迭代）。
* **B3 尾部（P0884 的 2 个 B3 槽 + cvp_atan_shift 引理）**：从 100+ 错误迭代到
  **2 根错误 + ~33 级联**（v37 log 精确定位：lean 89/93/101/76/263/276 等）：
  ① hxne-k<0 的 `exact_mod_cast hk`（hk : k < 0）不能证 `(k:Real) ≤ −1`
  （norm_cast 不做严格→非严格）——修复 = `have hk1 : (k:ℤ) ≤ -1 := by omega`
  + `exact_mod_cast hk1`（已并入当前发射：hk1 := by omega ✓）；
  ② shift-引理的 hxne/hyne provisos 已化为平凡 `intro k hc2; rw [hc2]`
  （v33 轮修复 ✓ 编译通过）；
  ③ 残余 = P0884-region 的 slot 级 rw/linarith 细节 + shift-引理尾部的
  tan_sub' 应用（全部机械，接手车道按 v37 log 的错误行号逐条收口）。
  修复路径完全特征化，预估 1–2 个探针轮（~30 min）。
* 验收三件套（v4' 后的流程）：① `error` 计数 0；② 全部 `#print axioms` =
  `[propext, Classical.choice, Quot.sound]`；③ sorry 对账（文件级 rg sorry = 0）。
  **前线 1 的验收已按此完成**（probe_lin46_v3.log）。

## 5. 诚实口径与未决

1. 角点表下界 184/184、rebate 后 184/184 都是**数值结论**（mpmath 60 dps
   + slack + 交叉校验；g4feas 同款 ESTIMATE 口径）；每条的**证明闭合**
   依赖 §6-S2 的 |f''| ≤ K 双侧包络与归约引理——这是唯一结构性剩余义务。
2. K/Y4_PATCH 的 L 是 float 估计 ×1.5625 安全系数（非区间包络）；
   探针 v4' 若揭示 Gamma4Val* olean stale，S3 前先岛协议重编该链。
3. 11 条 tm1 的劈分顶点（每行 m^4×4 个新角点，m∈{3,4,5}）计 ~5–10k
   新点证书，已计入 §6 预算；未做跨行去重（保守口径）。
4. 主仓零改动；`Assembly.lean:1897` 的过时注释按工单要求未动。

## 6. 施工序与预算（详见 NOGATE_PLAN §6）

S1 Lin46 落库（2 min）→ S2 Ox3q1hConcaveKit（|f''| 包络 + 归约引理，
3–6 k 行 / 20–40 min×4 批）→ S3 角点值 bank（pilot 模板量产，
~1,350 基础点 + ~10k 劈分点；30–60 lean-h，分片串行）→
S4 48 盒装配 + 184 逐合取投影（8–15 k 行）→ S5 Assembly 接线
（230 分量 ⟨…⟩，一笔 commit）。总 lean 估 40–120 h（S3 为主），
墙钟 1–2 周（单 lean 串行 + 分片）。

## 7. 停轮清单

- [x] 主仓 `git status` tracked 零改动（停轮前复验；priority-queue.md 的修改
      为编排者巡检记录，非本车道；续修后 18:43 复验仍零改动）
- [x] 快照全量同步（lin46/ corner184/ scripts/ 文档 logs/ + wip-tmp-mirror/）
- [x] NOGATE_PLAN.md / DELIVERY.md 落快照
- [x] 前线 1 探针验收完成（probe_lin46_v3.log：RC=0、46/46 标准三）
- [x] Pilot 探针 14 轮留档（v5–v35，B1 族 CLEAN、B3 尾部 4 组残余特征化）
- [x] **【续修 2026-11-17】S2 Batch 1 rebate 归约引理收口**：Ox3q1hRebate.lean
      RC=0 三定理标准三零 sorryAx（probe_rebate_v6.log）；编排者落库 6fc8db4b；
      patch_rebate.diff + 整文件均落快照
- [x] **【续修 2026-11-17】Pilot B3 尾部收口**：Ox3q1hCornerPilot.lean 全文件
      RC=0（probe_pilot_v41.log），四顶层定理标准三零 sorryAx；发射器修复
      全在 scripts/pilot_emit.py（快照同步）；文件级 sorry=0
- [x] **【续修 2026-11-17】S2 余量基座**：Ox3q1hSliceRebate.lean 138 行 3 定理
      RC=0 标准三零 sorryAx（probe_slicerebate_v4.log）；patch_slicerebate.diff
      落快照
- [x] **【续2 2026-11-17】Ox3q1hConcaveKit.lean（HasDerivAt2→rebate 桥）**：
      143 行 3 定理 RC=0 三定理标准三零 sorryAx（probe_concavekit_v38.log）；
      patch_concavekit.diff 落快照。核对口诀（十六轮踩坑）已汇编进 MILESTONE
- [x] **【续2 2026-11-17】KENV.tsv / KENV_SUMMARY.txt**：184×6 数值 dyadic K 表
      （90 REBATE / 1014 CONCAVE；最紧 idx 41 y4 K≈0.864 R_i≈1.85e-3）；
      unsplit (m=1) 172/184 全正、12 行需劈分（与 SPLIT_PLAN 一致）；kenv.py 落快照
- [x] **【续3 2026-11-17】Ox3q1hChain3.lean（S3 首批链式文件，WIP）**：
      exists_vertex_grid（网格下降）+ hstep_of_shifted_concave（hstep 供给）+
      final_bound（装配）+ 三条款实例（idx 41/46/76）；14→11→10 锁（v61），
      剩余错全部为 KENV-def noncomputable 修复后的 elaborator 统一级联
      （hstep-{cands} 统一 3 + grid-linarith 1 + 级联；probe_chain3_v61.log）；
      整链骨架已成形，接手车道按行号清单机械收口（1–2 轮探针）；
      **lean/ 目录镜像已固化（sync_lean.sh 轮末例行 ✓）**
- [x] **【续7 2026-11-17】Ox3q1hChainBatch1.lean（S3 量产首批，WIP）**：
      503 行 16+ 定理（idx 1-19 量产，box0-3 + K/B/R defs + cands + 16 chain）；
      v50 探针 22 错：kn 包装破损 12（正则断前缀，还原脚本就绪）+
      hKq id_eq-ring 1 + 级联——还原+逐 idx 重包 1 轮收口；
      **lean/ 镜像已同步（sync_lean.sh 轮末例行 ✓）**
- [x] **【续8 2026-11-17】Ox3q1hChainBatch1.lean（S3 量产首批）**：
      579 行 16 条 chain 条件定理 RC=0 全标准三零 sorryAx
      （probe_chainbatch1_v3.log，idx 1-19 box0-3 全 ALL-CONCAVE 直通
      B_i ≤ f x）；patch_chainbatch1.diff 落快照；生成器重生成教训入 MILESTONE
- [ ] **【续9 2026-11-17】Ox3q1hChainBatch2.lean（S3 量产 batch 2，WIP）**：
      1184 行 32 条 chain（idx 20-59，box 4-11）；24 ALL-CONCAVE 全绿 ✓；
      8 REBATE/Y4PATCH/SPLIT 行 R-def defeq 桥接待收口（simpa [R{i}] 桥，
      1–2 轮）；**lean/ 镜像已同步（sync_lean.sh ✓）**
      ②接手车道修法已入 MILESTONE：8 错精确行号 617-729，R{i}_def 桥接
- [ ] S2 数值侧剩余：逐槽 HasDerivAt2 证书的 Lean 实例化（供给 ConcaveKit 的
      hd2/hbnd；volY 用 Gamma4Concave 的 volY_hasDerivAt2_yN、dihY 用
      Gamma4Deriv4 的 dihY_hasDerivAt_yN 组合；float 普查 K 仅 sizing）
- [ ] S3 角点值 bank 量产（pilot 模板 v41 已定型；30–60 lean-h 分批）
- [ ] S4 逐盒装配 + S5 Assembly 接线
