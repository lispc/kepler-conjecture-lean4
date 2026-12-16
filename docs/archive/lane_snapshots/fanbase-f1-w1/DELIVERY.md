# DELIVERY — fanbase-f1-w1（F1 FAN-free 机械五件，FanBaseKit @ ScsV39 世界）

基线：任务书 HEAD；全程主仓 tracked 零改动（kit 为对 f0a 基线内容的叠层 diff，
编排者先落 f0a new-file kit 再叠本 kit，两步后仓库内文件与本 draft `cmp` 一致）。

## ① 五件状态表

模块 `Kepler/Text/FanBaseKit.lean`（namespace `Kepler.Text`；现 1152 行 = f0a 667 行
+ F1 增量 485 行；全文件直译 exit 0 **零警告**，见 `probes/compile_final.log` 0 字节）。
新 import：`Kepler.Text.LocalAuto3`（LA35 已同时 import LA1 与 LA3，无环）。

| 件名 | HOL 锚（YXIONXL2.hl） | P13 孪生（/tmp/LA13_f0b_aff_azn.lean） | exit | axiom 面 |
|---|---|---|---|---|
| `IVS_AZIM_CYCLE_SYM_0_fb` | :749-786 | :2169（孪生 LHS 误写 `eeP13 (-(x.2)) E` 缺负像边集，本件按 HOL 落槽） | 0 | `[propext, Classical.choice, Quot.sound]` |
| `SYM_AZIM_CYCLE_SYM_0_fb` | :1104-1142 | :2237（孪生把 `azim_cycle` 摊平成 3 参 `azim`，不完全应用不合型；本件按 HOL 落 azimCycle 4 参形） | 0 | 同上 |
| `ff_FUN_COMMUTATIVE_SYM_0_fb` | :787-822 | :2181 | 0 | 同上 |
| `ff_POWER_COMMUTATIVE_SYM_0_fb` | :823-845 | :2195 | 0 | 同上 |
| `FF_OF_HYP_ITER_VV_fb` | :1417-1452 | :2320 | 0 | 同上 |

六件 `#print axioms` 全文（含 f0a `EE_EXPAND_BB_VV_fb` 复验）=
`probes/p1_consume.log`。**零 sorryAx，无残留具名债**。f0a 七件签名逐字未动
（`EE_EXPAND_BB_VV_fb` 仅证体内核化抽取）。

证法（陈述逐槽同 HOL，证体零新数学）：
- IVS/SYM：k ≥ 4 ⇒ selfPairs 空 ⇒ dart 全为循环序对（`dartInvFb`+`dartOrientFb`，
  自环一侧因邻域非空排除）；`EE_EXPAND` 给二元邻域 ⇒ azimCycle/ivsAzimCycle 二元
  显式值 = 「另」元素（`azimCycleTwoFb`/`ivsTwoNeFb` 四条私有微件，纯 epsilon
  唯一性 `epsFixedFb`（fprime `epsFixed_p35` 孪生），**零 azim 计算**）⇒ 两朝向
  逐槽归零。替代 HOL 的 `IVS_AZIM_CYCLE_TWO_POINT_SET`/`AZIM_CYCLE_TWO_POINT_SET`
  （Lean 无正名，scout §1.2 判定沿用）。
- ff_FUN：dart 资格取负桥 `memNegEFb`（`{u,w} ∈ E ↔ {-u,-w} ∈ NEGE`）+ IVS 逐点
  代入（HOL 同款）；非 dart 情形两侧恒等。
- ff_POWER：`iterCommFb`（HOL `FUN_COMMUTATIVE` :833-843 同款 n 步归纳）。
- FF_ITER：`ffStepFb`（backward dart 一步闭式 `(vv (m+1), vv m) ↦ (vv m, vv (m+k-1))`）
  + 归纳 + 周期性，替代 HOL 的 ITER_CARD_MINUS1_EQ_IVS_RN1 σ-轨道。
- 负向系统的 EE_EXPAND 复用 = 证体内核 `eeExpandCoreFb`（只吃 hper/hge/hdist，
  绕开 `BBsV39` 第 4 合取支的 `ConvexLocalFan`——该合取的取反运输是 F0-b 领地，
  本族 FAN-free 口径成立）。

## ② 签名冻结清单（`#check` 输出逐字，全文见 `probes/p1_consume.log`）

- `IVS_AZIM_CYCLE_SYM_0_fb : ∀ (s : ScsV39) (vv : ℕ → V3) (k : ℕ) (V : Set V3)
  (E : Set (Set V3)) (FF : Set (V3 × V3)) (x : V3 × V3), s.k = k → vv '' univ = V →
  (fun i => {vv i, vv (i + 1)}) '' univ = E → (fun i => (vv i, vv (i + 1))) '' univ = FF →
  isScsV39 s → ¬k ≤ 3 → BBsV39 s vv → x ∈ dartsOfHyp_p3 E V →
  ivsAzimCycle_p3 (ee (-x.2) ((fun i => {-vv i, -vv (i + 1)}) '' univ)) 0 (-x.2) (-x.1)
  = -ivsAzimCycle_p3 (ee x.2 E) 0 x.2 x.1`
- `SYM_AZIM_CYCLE_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF) (x : V3 × V3), （同七槽）→
  x ∈ dartsOfHyp_p3 E V →
  azimCycle_p3 (ee (-x.1) ((fun i => {-vv i, -vv (i + 1)}) '' univ)) 0 (-x.1) (-x.2)
  = -azimCycle_p3 (ee x.1 E) 0 x.1 x.2`
- `ff_FUN_COMMUTATIVE_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF), （同七槽）→
  ∀ x, ffOfHyp_p3 0 ((fun i => -vv i) '' univ) ((fun i => {-vv i, -vv (i + 1)}) '' univ)
  ((fun p => (-p.1, -p.2)) x) = (fun p => (-p.1, -p.2)) (ffOfHyp_p3 0 V E x)`
- `ff_POWER_COMMUTATIVE_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF), （同七槽）→
  ∀ n x, (ffOfHyp_p3 0 ((fun i => -vv i) '' univ) ((fun i => {-vv i, -vv (i + 1)}) '' univ))^[n]
  ((fun p => (-p.1, -p.2)) x) = (fun p => (-p.1, -p.2)) ((ffOfHyp_p3 0 V E)^[n] x)`
- `FF_OF_HYP_ITER_VV_fb : ∀ (s) (vv) (k) (V) (E) (FF) (i : ℕ), （同七槽）→
  ∀ n, (ffOfHyp_p3 0 V E)^[n] (vv (i + 1), vv i)
  = (vv (n * (k - 1) + i + 1), vv (n * (k - 1) + i))`

## ③ 下一车道（F2 七件）接口建议 + LocalAuto13 判断

- F1 私有件全部同文件可复用：`fanbaseCtxFb`（八元语境：hge/hdist/hper/hEE/hEEN/
  三条模 k 不等）、`dartInvFb`/`dartOrientFb`/`memNegEFb`/`ordMemDartsFb`/
  `vvmemFb`/`edgeMemFb`/`negVmemFb`/`negEdgeMemFb`、二元微件、`iterCommFb`。
  F2 若需要对外暴露（S 链/映像件），由编排者决定提公（候选：`fanbaseCtxFb`、
  `memNegEFb`、二元微件——名称均已 `…Fb` 私有，提公零改名成本）。
- F2（FACE_SYM_0/FACE_ALL_SYM_0/NODE_MAP/EDGE_MAP/IMAGE_NODE/EDGE_POWER/
  NODE_POWER）依赖 = F0-b（`FAN_SYM_0_fb`/`OPP_FAN_SYM_0_fb`，落同一模块则**无需
  任何新 import**）+ F1 本五件（同文件直取）+ LA3 `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`
  (:1377)（已 import LocalAuto3 ✓）。
- **F2 不需要 `import LocalAuto13`**：LA13 的 F2 七件 `_p13` 孪生全 sorry（scout §1
  实测），import 只会引入 sorryAx 污染风险而无可证内容；`OPP_FAN_SYM_0_p13`
  的 ScsV39 世界对应件应由 F0-b 车道以 canonical def 另证（同 fanbase-f0a/f1
  口径），F2 直接消费其 `_fb` 件。唯一可能的新依赖：FAN 合取展开可能需要
  `import Kepler.Text.Fan`（FanBaseKit 现无此 import；若 FAN 十六合取需要
  hypermapOfFan/sum4_azim_fan 等刻画再行添加，LA13 的 import 面含 Fan，无环）。

## ④ kit 路径 + 闸命令 + commit 草案

- kit：`~/c17_backup/lane_snapshots/fanbase-f1-w1/kit-f1-fanbase.diff`
  （规范化 `diff --git a/lean/Kepler/Text/FanBaseKit.lean b/lean/Kepler/Text/FanBaseKit.lean`，
  4 hunk，仅此一文件；基线 = f0a 内容）。
  - 叠层验证：于含 f0a 基线文件的刮擦目录 `git apply --check` **PASS** 实测；
    `git apply` 后与 `drafts/FanBaseKit.lean` `cmp` **一致**（roundtrip）。
  - 编排次序：先 `git apply` f0a 的 `kit-f0a-fanbase.diff`（new-file），再叠本 kit。
- 闸命令（编排者入仓后）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean FF_OF_HYP_ITER_VV_fb
  ```
  注记：若 f0a kit 未先行入仓，本 kit 单独 apply 会因基线文件缺失而失败
  （本 kit 是 modified-file diff，非 new-file）；叠加后文件含删除行
  （EE_EXPAND 证体内核化 + 头注），auto_gate rule 5 的删除行 axiom 扫描对
  被改写的 `EE_EXPAND_BB_VV_fb` 行生效——其 axiom 证据以
  `probes/p1_consume.log`（六件 `#print axioms` = 标准三）补偿，并注明
  new-file rule 5 跳过情形（若编排者选择整体替换文件内容的方式入仓）同样
  以该日志补偿。
- commit message 草案：
  ```
  Kepler.Text.FanBaseKit: F1 fan-free mechanical five (ScsV39 world)

  Lane fanbase-f1-w1, stacked on F0-a. Ports the five FAN-free mechanical
  pieces of the YXIONXL2.hl fan-base block onto the LA1 ScsV39 record with
  the canonical LA3 defs (azimCycle_p3/ivsAzimCycle_p3/ffOfHyp_p3/
  dartsOfHyp_p3; new import LocalAuto3, cycle-free): IVS_AZIM_CYCLE_SYM_0
  (:749), ff_FUN_COMMUTATIVE_SYM_0 (:787), ff_POWER_COMMUTATIVE_SYM_0
  (:823), SYM_AZIM_CYCLE_SYM_0 (:1104), FF_OF_HYP_ITER_VV (:1417). Route:
  two-point explicit values of azimCycle/ivsAzimCycle via epsilon uniqueness
  (fprime azimCycle2_p35 content, private), negated-edge dart bridge, and
  the FUN_COMMUTATIVE iteration transfer; FF_OF_HYP_ITER_VV uses a one-step
  backward-dart closed form plus periodicity instead of the HOL sigma-orbit.
  EE_EXPAND_BB_VV's proof body is factored into a private core so the
  negated system reuses it without the ConvexLocalFan disjunct of BBsV39.
  All six public pieces (incl. F0-a's) print axioms
  [propext, Classical.choice, Quot.sound]; full-file compile exit 0, zero
  warnings. Discharges: the F1 row of the fanbase DAG; enables F2/F3.
  ```

## ⑤ 纪律披露

- 主仓 `git status --short` 原文（会话末实测）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  唯一允许 untracked，未删未动；tracked 零改动。无 worktree/symlink 入仓；
  本车道产物全部在快照 `drafts/`（源文件）、`probes/`（探针）、`kit-f1-fanbase.diff`、
  `PLAN.md`、`DELIVERY.md`；刮擦目录 /tmp/f1kit、/tmp/f1apply。
- 零 lake 子命令；未触 `lean/.lake/`、构建锁 `/tmp/kepler_build_lock.dir`、
  driver 85775/85789、watch 85776。lean 进程全程串行、`nice -n 19`。
- 探针命令原文：`probes/PROBE_COMMANDS.txt`。日志：`probes/compile_final.log`
  （exit 0 零警告零输出）、`probes/p1_consume.log`（六件 `#check` + `#print axioms`）、
  迭代史 `probes/compile_f1_r1-r5.log`、`probes/p0_prereq.lean`（前提核查）。
- 诚实口径：五件陈述逐槽对齐 HOL 正本；两处 P13 孪生转录缺陷（IVS 缺负像集、
  SYM 3 参 azim 不合型）已在件名 docstring 与 PLAN.md 逐条注明，本件按 HOL 落槽。
  私有 helper 全部 `…Fb` 新名。草稿零 sorry/admit/native_decide；无新数学。
- 工具调用数 / 墙钟：本车道约 40 次工具调用、墙钟 ≈ 1.6h（均在 ≤100 次 / ≤2h
  上限内）。
- token：见编排者计量。
