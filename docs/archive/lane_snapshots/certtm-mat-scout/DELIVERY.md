# DELIVERY — Lane certtm-mat-scout（§2-15 CertTM 物化侦察，2026-11-03 深夜）

基线：HEAD `2dea72f009c04a7bb8b97a344147c6c1358c1461`（2026-11-03 17:47 +0800，
「落库: QZYZMJC 真证」），工作树全程 tracked 零改动。纯侦察波：零证明、零仓库
写入；全部探针/测量脚本与日志在本目录（`logs/`、`certtm_probe.lean`、
`certtm_island.lean`）。

---

## 0. 判决（前置核查 GO/NO-GO 门）：**GO**

CertTM 物化侦察放行。618 孤儿是**健全层**（岛闭包 0 sorry、0 Kepler 公理——
即无 `sorryAx`、无 `*_native_decide.ax_*`，公理面 = 标准三），**不是** SF-42
尾波债受害者。三组独立证据：

| # | 核查项 | 结果 |
|---|---|---|
| 1 | **CertG 两枚 demo（原 :248/:420）**：A2-W2a 重烤（选项 A）已由编排者热修落库 **`3fab5ee1`**（2026-10-25，+15/−9 三 hunks，mantissa 2961251394931780780844082 / 19342813113834066795298816 在 HEAD 实测命中） | **已修**。HEAD 探针重烤 `checkPosTM exGExprTM exGBox exGTMP = true` / `checkPosTM exTM1BExpr exTM1BBox exTM1BP = true` 内核 decide 双双通过；`exGTM_end_to_end` / `exGTreeTM_covers` / `exTM1B_end_to_end` `#print axioms` 全标准三 `[propext, Classical.choice, Quot.sound]` |
| 2 | **CertTM 本体 SF-42 pilots**（sqrt8/sqrt4_rel_cert，:277-287，SF-42 提交 `3e8cdca6` 内同步重烤） | **健全**。探针重烤 decide 通过；`Kepler.Interval.Dyadic.sqrtRel_sound` 标准三 |
| 3 | **岛闭包公理面**：BFS(全部 618 孤儿, preload=e2e 锥) → fresh Kepler **646**，direct-sorry **0**，Kepler axiom **0**（无 `*_native_decide.ax_*`） | **全岛清洁**。9 个出口级 `#print axioms`（evalTM/checkPosTM/checkPosTMHull/evalTMHullD2L/checkPosTMHullL_sound 等）全标准三 |

SF-42 剩余尾波债（「舰队 197 模块/18,477 TM 站点重烤」）位于 **universe 外**
`Interval.Cases` 机械层（C549* 等，默认构建闭包与 reach-map import 宇宙均不含），
**不在 CertTM 本体**，与本侦察的物化决策无耦合。

---

## 1. 侦察问题逐条回答

### Q1 健全性前置核 → 见 §0，GO。

### Q2 岛内结构

文件：`lean/Kepler/Interval/CertTM.lean` 单文件 **5,675 行**（TM0 试点起步，
经 TM1 `90567ae0` / TM2 `d763cc34` / SF-42 `3e8cdca6` / W8-gen10 `43ff7e91`
累计成 Taylor-model 证书引擎正本）。

**Census（实测，口径 = proof-term，e2e 锥求差，157 根同 histogram）**：

| 项 | 值 |
|---|---:|
| 模块声明总数 | **732**（thm 426 / def 278 / ctor 16 / rec 6 / induct 6 / **axiom 0** / opaque 0） |
| 在树（锥内） | **114** —— 经 A2 链（`Assembly.lean:56` import `A2QITNPEAGlue` → `Cases.CQITNPEAx3725403817.Base` → `CertG.lean:37` import `CertTM`）拉入的 **Dyadic/DInterval 算术底座**：`Dyadic`(类型)/`sqrtI`/`sqrtRel`/`sqrtRel_sound`/`TMParams`/`DInterval`/经典核 `checkPosTM`(:4009)+`checkPosTM_sound`(:4019)+`evalTM_sound`(:2320)+`TaylorM.sqrt`+`valid_sqrt`/`valid_trans`/`atanCurv_sound` |
| 孤儿 | **618**（与 orphan-scout histogram 精确一致） |

**618 的三分构成（逐条清单 `logs/island.out` ORPHAN_DECL 段）**：

| 构成 | 数量 | 说明 |
|---|---:|---|
| **机械伴生件（MACH）** | **418**（289 thm + 129 def） | elaborator 自动件：`eq_*`/`match_*`/`_simp_*`/`noConfusion`/`ctorIdx`/`casesOn`/`_sunfold`/`_unsafe_rec`/`sizeOf`/`splitter`/`injEq`/`_flat_ctor`/`recOn`/`repr`/`_proof_*`。**非 `ax_*` 公理**（岛内 axiom=0），按 orphan-scout GENERATED 口径单列、不入「可接线」账——它们只被显式引用才会入锥，无消费者 |
| **手写命名件（NAMED）** | **156**（85 def + 50 thm + 11 ctor + 1 induct） | 真理论层：hull/hybrid 求值器栈 `evalTMH`/`evalTMHull`/`evalTMHullD`(M2b 首刀)/`evalTMHullD2`(+A/B/L 三变体)/`checkPosTMH`/`checkPosTMHull`/`checkPosTMHullA`/`checkPosTMHullL` + 全部 `_sound` 出口 + `valid_iteHull*` 规则 + 证书填充镜像 `evalTMHullFill(2)(2B/2L)`/`evalIParams(Fill)`/`evalLTable(Fill)`/`tmHullLeafProbe(L)`/`updTMEnv` + atn2 层 `atn2DivFallback`/`TaylorM.atn2DivTM*`/`valid_atn2Div`/`atanDivHalfPiBound` + `LExpr` let-table 整层 + SF-42 残件 `sqrtMantissaRel`/`sqrt8/4_rel_cert/_bounds` |
| **教学 demo（DEMO）** | **44**（30 thm + 14 def） | `ex*` 族（ite/hull/D2/D2A/L 各层 smoke 例子 + `exA_straddle_end_to_end` 等 Real 端到端） |

**出口级定理（反向度 0 的孤儿共 365，头部阶梯）**：
`checkPosTMHullL_sound`(:4949, dominates 68) › `exA_straddle_end_to_end`(:5628, 53) ›
`exL_checkPos`(:5103, 49) › `checkPosTMHull_sound`(:4105, 24) ›
`checkPosTMHullA_sound`(:5581) / `evalTMHullD2_sound`(:3741) / `evalTMHullD_sound`(:3276) /
`evalTMHull_sound`(:2821) / `evalTMH_sound`(:2547) / `checkPosTMH_sound`(:4045) /
`evalLTable_sound`(:4632) / `valid_atn2Div` / SF-42 pilots。

**谁在消费 / 谁本该消费**：
- 现状消费者仅 1 个模块：`Kepler.Interval.CertG`（117 处引用，去重后**只碰 1 个**
  census 声明 = Dyadic 底座入口，其岛内闭包 = 上述 114 件）。A2 链的 G4 证书叶
  （`CQITNPEAx3725403817.Base`）语句形是 `checkPosTMHull … = true := by decide`，
  proof-term 不引用检查器 → **hull 全栈对 proof-term 口径是孤儿**（这是 618 的机制，
  不是债务）。
- `get_main_nonlinear` 无 TM 侧现成钩子（terminal11-scout 确认其仅存在于 HOL 脚本；
  Lean 侧对应物 = `Assembly.lean:252` 按批准新造的 certifiedIneqHolds 注册表）。
- 设计文档（`pipeline/interval/taylor-model-design.md` §4）里 CertTM 的归宿 =
  **TM3 `bb_arb` 驱动量产**（emit_lean schema v3，549 lane 经 `checkPosTMHull`
  单入口闭合）→ 未来消费者 = IneqPilot/Assembly 非线性注册表的 TM 引擎位与
  `Interval.Cases` 机械层（现冻结在 universe 外）。**当前它是一个「引擎完备、
  待接整车」的健全备用引擎**。

### Q3 候选根（实测锥，官方仪器 `e2e_reach_map.lean` REACH_ROOT 口径）

| 根 | 形状 | 锚 | K_REACH | K_SORRIED | K_AXIOM | **fresh 增量**（vs 锥，island 脚本 WIRE 口径） |
|---|---|---|---:|---:|---:|---:|
| **R1** `Kepler.Interval.checkPosTMHullL_sound` | 定理（L 层顶层 soundness） | CertTM.lean:4949 | 483（8 模块） | 0 | 0 | **+76**（CertTM 68 = thm 22/def 33/ctor 11/rec 1/induct 1 + Expr 8） |
| **R2** `Kepler.Interval.exA_straddle_end_to_end` | 定理（atn2 层 Real 端到端 demo） | CertTM.lean:5628 | 462（8 模块） | 0 | 0 | **+55**（CertTM 53 + Expr 2） |
| **R3** `Kepler.Interval.checkPosTMHull_sound` | 定理（549 驱动入口 soundness） | CertTM.lean:4105 | 430（8 模块） | 0 | 0 | +≤24（其簇大半 ⊆ R1） |

- R1 与 R2 的 fresh 簇分属 L 栈与 D2A 栈，近似不相交：**R1+R2 组合预期 +121（±4）**
  CertTM 孤儿转正。全岛闭包上限 fresh=646（= 618 孤儿 + 28 件邻接 Kepler 件）。
- **公理面预判**：三根 K_AXIOM=0，`#print axioms` 标准三；接线**不新增任何非标
  公理**，K_AXIOM 624 护栏不动，SORRIED 不动（K_SORRIED 0）。
- **口径诚实注记**：618 中 418 件机械伴生件（eq_/match_/simp 族）无消费者引用，
  指定根**不会**把它们带入锥内；根 designate 只能转正 NAMED+demo ≈ 200 件里的
  出口可达部分。要逼近 646 上限需 §2 的 W2 单 capstone 波。

### Q4 落库工单（建议两波，均小）

**W1 `certtm-root-w1`（零证明记账波，主交付）**
- 内容：把 R1+R2（可选 +R3）登记为 reach-map 根集合（`lean/scripts/` 三脚本根表
  + `docs/e2e-reachability-map.tsv`），复跑 island 脚本与 histogram 复测转正数。
- LANE_FILES：`lean/scripts/e2e_reach_map.lean`（root fallback 集或文档注记）、
  `lean/scripts/orphan_histogram.lean`、`lean/scripts/global_reach_map.lean`（根表
  同步）、`docs/e2e-reachability-map.tsv`、`docs/scouts/certtm-mat-scout.md`（本
  报告入库版）。**源 .lean 定理文件零改动。**
- 闸：island 复测 delta ≈ +121；AxiomAudit K_AXIOM 624 不动；`lake build`
  受影响模块 0 error（仅脚本层，预期秒级）。
- 工时：**0.5–1 lane-h**。

**W2 `certtm-capstone-w1`（可选，单 capstone 深吞波）**
- 内容：仿 c1 `PACKING_CHAPTER_MAIN_CONCLUSION_discharged` 模式，新小文件
  （如 `Kepler/Interval/CertTMMat.lean`，≤60 行）写一枚合取 capstone 逐项引用
  出口阶梯（R1+R2+R3+`evalTMHullD_sound`+`evalTMHull_sound`+`evalTMH_sound`+
  `checkPosTMH_sound`+`evalLTable_sound`+`valid_atn2Div`+SF-42 pilots），登记为根。
- 预期：fresh 上限 646，capstone 可达部分待落地首测（估 +300–500）；每项引用
  皆 `exact` 级装配，零新数学。
- 闸：`#print axioms` capstone 标准三；module+roots 全闸 PASS；K_AXIOM 624 /
  SORRIED 不动；新建 tracked 文件 = 本波唯一源改动，过 fidelity/闸正常流程。
- 工时：**2–4 lane-h**。

两波均不碰 `CertTM.lean`/`CertG.lean` 源文件（本侦察硬约束延续到落库波）；
与 §2-16 孤儿岛接入分开走。

---

## 2. 仪器校准与风险注记（如实披露）

1. **仪器漂移**：本机测量 CALIB `K_REACH=2,079,707 / K_SORRIED=135`（e2e 单根），
   与文档校准线 SORRIED=123 不一致 —— HEAD 已推进至 `2dea72f`（QZYZMJC 落库，
   提交信息自注 sorryAx 随锥内既有链继承），属预期漂移，非本 lane 事故；所有
   fresh 增量均在**同一锥 preload** 下测量，自洽。
2. histogram 口径（618）= 对 157 根 union 求差；本岛脚本对「e2e+62 pck+92 loc+
   2 capstone」同一根集合求差，复得精确 618 —— 两口径在本岛完全一致。
3. `checkPosTMHull`（检查器 def 本体）也是孤儿：A2/C549 生成的叶定理只在**语句**
   里引用它、proof-term 不引用 —— 机械层解冻（D 决策，等用户令）时它将自动入锥，
   那时 618 中大部分会随波转正。W1/W2 是机械层解冻**之前**的独立可选增量。
4. 未具名残差：外部消费者碰到的那 1 个 census 声明未具名（consExt 键未打印），
   由 INTREE=114 的闭包形状反推为 Dyadic/DInterval 底座入口；不影响结论。
5. 全程 `nice -n 19`，地图一次一个，跑前 `ps` 检查 lean 进程数（峰值观测 5–7）。
