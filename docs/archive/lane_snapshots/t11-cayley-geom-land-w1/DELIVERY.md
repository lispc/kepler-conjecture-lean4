# DELIVERY — 车道 t11-cayley-geom-land-w1（2026-12-07）

> 授权：2026-12-07 用户「cayley 5 条：批」（按 `t11-cayley-geom-gap-w1` 的
> CAYLEY-GEOM-PLAN.md 施工）。
> 工具链：Lean 4.32.2（pool = 主仓 `.lake` 的 APFS clone `/tmp/t11-cayley-geom-land-w1/pool432`，
> `cp -cR`，4 条 `shadow/` symlink = AGENTS.md 载明 pre-existing 原样继承，0 条新增）。
> 主仓 tracked 文件零改动；工作区 `/tmp/t11-cayley-geom-land-w1/`。
> 本文件是交付快照说明；实时债务数字以 `docs/priority-queue.md` 文件头为准。

## 五债判词总表

| # | 债 | 判词 | search 叶数（实测） | HOL pass | 叶比 | 专用 CPU·h（锚估） | 交付物 |
|---:|---|---|---:|---:|---:|---:|---|
| 1 | `4680581274_delta_issue_cayleytr` | **LAND-OK** | 4（max_depth 3） | 4 | 1.00 | ~0.05 | patch + wiring（9 模块） |
| 2 | `6762190381` | **LAND-OK** | 352 = 187 δ + 165 taum(+guard)（depth 12） | 339 | 1.04 | **~2.2（实测 7,699.6 s CPU）** | patch + wiring（357 模块） |
| 3 | `4680581274_1x` | **LAND-OK（编译全绿收线 2026-12-08）** | 1241 = 883 taudx + 358 δ（depth 29） | 1239 | 1.00 | **~3.2（实测 11,539.7 s CPU）** | patch + wiring（1246 模块） |
| 4 | `5202826650_a` | **LAND-CONDITIONAL** | 诊断：25 过 + strip 挡（{deltaX=0} 面） | 1335 | — | —（被 strip 挡） | 诊断报告 + R3 路线（见 DEBT 文档 §阻塞） |
| 5 | `6601228004` | **LAND-CONDITIONAL（ROI + 编译预算）** | 3010 = 1437 taudD2 + 1573 δ>20 + 0 δ<0（depth 23） | 2856 | 1.05 | ~18.4 | search/生成件全交付；编译由编排者定夺 |
| — | `cayleyR`（对照，P3） | DEFER（按计划，未动） | — | 8408 | — | 25.6（EST） | — |

CPU·h 列：6762 与 1x 已回填实测（1x：`logs/4680581274_1x/Leaf*.time` 1,241 叶 CPU
合计 11,539.7 s，9.30 s/叶 CPU、9.38 s/叶 wall + kit 125.8 s wall ≈ 3.2 CPU·h；
6762：7,699.6 s CPU，21.87 s/叶）；其余债为 CALIBRATION 分类锚估算
（poly 12 / taud 22 / taum 37 s/叶），编译后以 `logs/<eid>/Leaf*.time` 实测回填。
三件（cayleytr/6762/1x）合计：锚估 ~11.3 CPU·h（实测 6762 2.2 + 1x 3.2 +
cayleytr 0.03（4 叶 76.2 s CPU + kit）≈ 5.4 CPU·h，低于锚）/ HOL 合计 1573.5 s ≈
0.44 h ⇒ 结构性单件 ~12–76×（既有 NLI6 kernel 常数带内；788 件实测 54×）。

## 机器证据修正（ERRATA，对侦察计划）
1. **6762 盒上 `{deltaY≥200}` 非空**：精确 corner 算术 deltaX max = **+254.3**（Fraction）；
   本车道首轮探针曾把 y-盒未平方当 x-盒（倒立区间）得出「+113.5、析取0全盒成立」的
   错误结论，已自纠并改双析取 + guard 路线。侦察计划的 +0.19026 taum margin 与
   corner 数据相容。
2. **`ht4nn` 阻塞依赖解析**（工单点名）：债本身（析取命题）无阻塞、双半支都被本
   交付闭合；「<200 半支被阻塞」指的是下游姊妹定理 `ht4nn` 所需的独立盒不等式
   `0 ≤ taum y1 y2 y3 2 y5 2`（`LocalAuto22.lean:2820-2831` 注释）——非本车道 5 债。
   `ht4nn_ge200` 的 `≥200` 半支用 exfalso 消费本债（deltaX≤113.5 之外的 corner
   证据 +250 区间由本债析取0给出矛盾）。
3. **fleet 管线 latent bug 修复 + Lean 工具链发现**（首次 multi-disjunct/新 term 使用即触发）：
   - multi-disjunct F 模块 f-chain 同名冲突（f{j} 多链互撞）→ 每析取 `namespace D<k>`；
   - `gen_disj_ok` 对 y-space `delta_y` 析取缺 `hsq`（`deltaY` 展开后 √x·√x 需消去），
     且 simp 顺序需 `deltaY` 先于 `hsq`；
   - `jet6_v2.Builder` 的 `pow` 分支 children 自引用（`(r, base)` 写成自身）——cayleytr
     AST 以显式 `x*x` mul 绕开，不改镜像（镜像改动需另行 kernel 对账）；
   - **`ring` 幻影 −1（新工具链发现，7 行最小复现）**：目标函数定义里的
     `- (0.0 : ℝ)`（zero 减法）使 Lean 4.32.2 Mathlib 的 `ring` 在全展开符号多项式
     恒等式上残留常数 ±1（`-33` vs `-32` 级）；去掉 zero 减法后同一恒等式
     `ring` 一次闭合。7 行复现与本车道探针件在 `src/Probe/`。定点 norm_num
     与数值求值不受影响（证伪/证实均可复现）。
   - **f-chain const def 必须保持 `(((n : ℚ) / d : ℚ) : ℝ)` 形**（勿改 ℝ 字面量）：
     AlignKit 的 `fStepPS`/ps-shape 语义以 rfl 把 QR 字面量约化到该形；
     ℝ 字面量 def 使 `hstp` 对齐失败（Not a definitional equality）。
   - **DAG 共享节点的桥接 rw 序需拓扑排序**（longest-path depth）：DFS 序在
     共享子树（如 DELTA 双亲）下先化简后重现 LHS，ring/linarith 残差假阳性。
   - **`unfold a b c` 对任一未出现常量即失败**：F 桥的 unfold 清单必须按
     「单析取项」精确计算（entry-wide 并集在 delta-only 目标上因 taumAtn 不出现
     而失败）；改用 `simp only [targetFun_k, <per-disjunct defs>]`（对未出现项
     静默跳过）。anchor 内层 unfold 同理（taudx 不含 deltaX1_t11）。
   - F 桥结构定稿：`funext; show f_N x = targetFun_k x; have/anchors; rw [拓扑序];
     simp only [targetFun_k, per-disj defs]; ring`；anchor-free（纯多项式）目标走
     `simp only [f0..fN, targetFun_k, upsX, cayleytr_t11]; ring` 全展开。
4. **本车道新增管线能力**（U1/U2 落实）：guard-cert 机制（taum/taures 叶双证书 +
   `deltaX_pos` 传递 `taumAtn_sq_eq_sqrt` 侧条件）；anchor-free 目标的
   `simp only [f0..fN]` 全展开桥；rw 序 topological（longest-path depth）排序
   （DAG 共享节点下 DFS 序的 rule 先于再引入失效）；cayleytr 10 变量 custom SB/RT
   （盒退化 + 10→6 slot 嵌入）；x-space 陈述形换算 haves（`(2*h0)^2`、`3.01²`、`3.166²`）。

## 编译状态（实时，见 logs）
- cayleytr：`logs/cayleytr.compile.log` COMPILE_RC=0；axioms `[propext, Classical.choice,
  Quot.sound]`（`logs/cayleytr.axioms.log`）。
- 6762：**全绿收线**——F/AlignP/SB/CT + 352/352 Leaf + RT 全部 rc=0
  （`logs/6762190381/*.rc`；queue 19:09:27→19:53:51 DONE）；axioms 亲验标准三、零
  `sorryAx`（`logs/6762190381/RT.out` 尾部）；patch SHA-256 `b570e0d7…`（apply-check PASS）。
- 1x：**全绿收线（2026-12-08 05:52 `DONE (1241 leaves)`）**——F/AlignP/SB/CT +
  1,241/1,241 Leaf + RT 全部 rc=0（`logs/4680581274_1x/*.rc`）；axioms 亲验标准三、
  零 `sorryAx`；patch SHA-256 `4e51bd95…`（256,295 行，apply-check PASS）。
- 6601：`queue_entries.sh 6601228004` 幂等续跑；每模块 `.rc` 记录在 `logs/<eid>/`。
  待编排者 ROI 复核（3010 叶，锚估 ~18.4 CPU·h）。
  编排者闸口以岛协议 + `#print axioms` 亲验
  （`Kepler.Text.TaylorSecond.NLI6.T11Pilot.RT<eid>.mainEstimate_<eid>_proved` 应为
  `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`）。

## 交付物清单（快照）
- `patch-<eid>.diff`（新 kit 模块，a/lean/... b/lean/... 头，纯新增）+ `wiring-<eid>.txt`
  （Nli.lean 一行接线说明，编排者执行）—— 逐债文件见本目录。
- `DEBT-<eid>.md` × 5（§7.2 四要素 + §7.3 PARITY CARD + 阻塞/预算清单）。
- `src/`（车道生成源码树）、`logs/`（search/compile 证据）、`out/`（本交付）。
- 探针：`work/probe_signs.py`（sound 区间探针，y→x 平方修正后）、
  `work/diagnose_520.py`（strip 诊断）、`logs/*_leaves.json`（每债分区叶）。

## 边界与不自证
- `#print axioms` 亲验由编排者执行（AGENTS §4 三件套③）；本车道只交模块级编译
  证据（岛协议 `compile432.sh`，orch_guard 护栏下串行 ≤1 lean）。
- 所有 margin 数字为 float/区间采样或 search slack，**不是证书**；证书态 = 叶模块
  `checkNLI6 preC cert = true`（`decide+kernel`）。
- 520 的判词限定「当前表示/当前引擎」（NLI6 posbranch + guard 桥）；原命题未判。
