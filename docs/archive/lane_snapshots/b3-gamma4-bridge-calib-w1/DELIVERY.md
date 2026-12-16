# DELIVERY — b3-gamma4-bridge-calib-w1

日期：2026-12-01。车道：`/tmp/b3-gamma4-bridge-calib-w1/`。
基线：主仓交付时 HEAD `fb01dc1de`（`git apply --check` PASS；patch 为纯新增
9 文件，与基线无关，gitshadow clone 起点 `c6c5a8a4`）。主仓 tracked 零改动
（`git status --porcelain` = 0 行）。
池：复制式 `pool432c`（rsync 自 kc-t0 池，`find -type l | wc -l = 0`）；
岛协议单文件 `lean -o pool432c/...`。纪律：本车道 ≤1 lean，
`orch_guard.sh guard_wait` 全局 3 槽（`GUARD_LEAN_MAX=3`，RSS<24 GB，
pressure<2）；无 `lake build`、无 certtm、零 `axiom`/`sorry`/`admit`/
`native_decide` 新增。

## 0. 结论

* **Goal 1（B3 共享桥）完成**：`B3Bridge.lean` 901 行，8 个 audit 定理全部
  `[propext, Classical.choice, Quot.sound]`；含 master bridge
  `b3_gamma4_eq : gamma4fgcy y1…y6 lmfun = b3G4G ![y1²,…,y6²] g`（18 处
  `dihY` 全塌缩、14 个旋转元组、共享 deltaX 设计）与 `b3_deltaX_ge_96`
  （立方体 `[4, 7.02674064]⁶` 64 角 decimal 下降，min corner **96.1095**）。
* **Goal 2（1 叶语法校准链）完成**：`Kepler/Nli/Gamma4B3/` 9 个新模块最终
  相干链全部 **rc=0、errors=0**（`logs/chain_final_summary.log` +
  `logs/final_*.out/.time`）；全部 audit 标准三（Certificate 两件
  `leafCheck/leafShape` 仅 `[propext]`），**零 sorryAx**；根件
  `RootCalib.e2e` 端到端标准三。单叶成本实测 **42.95 s wall / 10.30 GB RSS**
  （548 节点 NLI6 证书）。
* **Goal 3（GLFVCVK4y4crit 全量发射）= PAUSE_COST**：8 片 guarded B&B 搜索
  完成 **3027 叶**（2986.3 s，全部正 slack，volume-split 无重叠），按实测
  单叶成本摊 **3027 × 42.95 s = 36.1 CPU·h ≈ 31.4× HOL Azure 1.148 CPU·h**
  —— 超 §7.3 的 3× 带宽（OVER-BAND，只能用户明批，编排者不得自批）；
  单车道串行 36 h，RSS 约束下最多 2 并发（10.30×2=20.6 GB < 24 GB，
  3 并发 30.9 GB 超护栏）⇒ ~18 h 墙钟；patch 体积下限 ~120 MB（每叶
  ~40 KB）+ 每片 AlignP ~8.8 MB×8。**不在本车道发射**；
  `lean/Kepler/Nli/Assembly/Nli.lean:1477` 的
  `nliRestGLFVCVK4y4crit := sorry` 保持原样，本车道零 sorry 关闭（债务
  计数不变）。发射管线与生成器已就绪（`src/gen_g4.py`，命令见 §5）。

## 1. 交付物（patch.diff，纯新增 9 文件 / 7,491 行）

| 文件（patch 内 `lean/…`） | 行数 | 内容 |
|---|---|---|
| `Kepler/Nli/Gamma4B3/B3Bridge.lean` | 901 | B3 共享桥（namespace `Kepler.Text`）：`b3_atn2_eq_arctan`、`b3_quadMin2`、`b3_slot1..6`、64 个 `c00..c63` 角点事实、`b3_deltaX_ge_96`（min 96.1095）→`b3_deltaX_pos`；y=2.52 kink 双支 `b3_lmfun_div2_le/ge`、`b3Ly`、`b3_ly_sq_of_le`、`b3_zero_sq_of_ge`、`b3_sq_le/b3_le_sq`；`b3DihA`/`b3SolYA`/`b3VolY`/`b3Vol4fG`/`b3G4G`（共享 deltaX 的 x-空间 arctan 形目标）；23 条合流四面体旋转引理 `b3_rotg00..22`（真 24 元不变群）+ `b3_dihY_eq`（6 槽 atn2→arctan）+ **`b3_gamma4_eq`**（master bridge） |
| `Kepler/Nli/Gamma4B3/Common.lean` | 275 | pi/mm1/mm2 三命名常数（钉死 `g4v_mm1_bounds`/`g4v_mm2_bounds`/π 下界）+ `preC`/`certBox`/`mkCtx`/`sStepOf`/`hstepOf`/`leaf_pos_of`（T11Pilot.Common 镜像，tag-7：a=0 π、a=1 mm1、a=2 mm2） |
| `Kepler/Nli/Gamma4B3/AlignKit.lean` | 442 | 形状泛化位置折叠 kit（T11Pilot.AlignKit 镜像）：`nodeShape`/`PShape6`/`FoldPS`/`fStepS`/`fStepPS`/`sRoot_f_eq_shape`/`leaf_ff_pos` |
| `Kepler/Nli/Gamma4B3/FCalib.lean` | 1,052 | 校准件 F 链：548 节点 DAG 镜像 `f0..f547` + `gvecP` + `targetFun = b3G4G x (gvecP x) − (−0.00569)` + `Fcert` + `Fcert_eq_target`（锚 have + `show f547 x = targetFun x` + rw 链 + unfold + ring） |
| `Kepler/Nli/Gamma4B3/AlignPCalib.lean` | 3,892（8.8 MB） | 548 个 `ps` 程序形状 + `sp` 前缀列表（O(N²) 引用量，文件大之源）+ 平衡 `Eq.trans` 树 `hfoldPS` + `leaf_target_pos` |
| `Kepler/Nli/Gamma4B3/SBCalib.lean` | 198 | 根盒（x=y² 的精确有理端点：lo₁=(6068875825353123863031595240081/10³⁰)，hi=(61009/9999)[1],(40401/9999)[2..6]）+ `bank_bridge`（`b3_gamma4_eq` 消费端；`two_hminus_bounds_tight` 紧界桥） |
| `Kepler/Nli/Gamma4B3/CTCalib.lean` | 48 | 1 叶 `PosTree6` 覆盖树 `pieceTree_covers` |
| `Kepler/Nli/Gamma4B3/LeafCalib0.lean` | 622 | 校准叶证书：548 节点 `NNode`（10 字段）、`leafCheck`/`leafShape` 为 `decide +kernel`、`target_pos`；`maxRecDepth 4896`/`maxHeartbeats 4000000` |
| `Kepler/Nli/Gamma4B3/RootCalib.lean` | 61 | 装配：`cover_main` + **`e2e`**（银行盒假设 + 紧上界假设 ⟹ `−0.00569 < gamma4fgcy y1…y6 lmfun`，端到端） |

合计 7,491 行 / 9 文件 / patch 7,545 行 / 9,002,823 字节；9 个
`diff --git a/lean/… b/lean/…` 头、9 个 `@@ -0,0 +1,N @@` hunk（纯新增，
无删除、无陈述改动、无 import 环；G4B3 栈只依赖 AccKit/Gamma4Val/
SphereKit/HminusTight/Cover6/PackingAuto2/20，均不在 Nli.lean 下游）。

## 2. 验收（唯一语言 `#print axioms`；实测日志在 `logs/final_*.out`）

| 定理（FQN 简写） | axioms | 日志 |
|---|---|---|
| `G4B3.piMem / mm1Mem / mm2Mem / hstepOf / leaf_pos_of` | `[propext, Classical.choice, Quot.sound]` | `final_Common.out` |
| `Kepler.Text.b3_atn2_eq_arctan / b3_deltaX_ge_96 / b3_deltaX_pos / b3_lmfun_div2_le / b3_lmfun_div2_ge / b3_ly_sq_of_le / b3_dihY_eq / b3_gamma4_eq` | `[propext, Classical.choice, Quot.sound]`（8/8） | `final_B3Bridge.out` |
| `G4B3.sRoot_f_eq_shape / leaf_ff_pos` | 标准三 | `final_AlignKit.out` |
| `G4B3.FCalib.Fcert_eq_target` | 标准三 | `final_FCalib.out` |
| `G4B3.AlignPCalib.hfoldPS / leaf_target_pos` | 标准三 | `final_AlignPCalib.out` |
| `G4B3.SBCalib.bank_bridge` | 标准三 | `final_SBCalib.out` |
| `G4B3.CTCalib.pieceTree_covers` | 标准三 | `final_CTCalib.out` |
| `G4B3.LeafCalib0.leafCheck / leafShape` | **`[propext]`**（`decide +kernel`，无 choice/quot） | `final_LeafCalib0.out` |
| `G4B3.LeafCalib0.target_pos` | 标准三 | 同上 |
| `G4B3.RootCalib.cover_main / e2e` | 标准三 | `final_RootCalib.out` |

全部 9 个 `final_*.out` 中 `sorryAx` 出现次数 = **0**（grep 计数 0）。
编排者亲跑口径：对 `pool432c/Kepler/Nli/Gamma4B3/*.olean` 的任一 audit
目标复跑 `#print axioms` 即复验（源码尾部内嵌了全部 `#print axioms` 行）。

`RootCalib.e2e` 陈述（局部化校准子盒，非全盒 BIXPCGW）：

```
{y1…y6} (2*hminus ≤ yi ≤ 2*hplus ×6) (y1 ≤ 2.47) (y2..y6 ≤ 2.01)
  : (-0.00569 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun
```

## 3. 最终相干链编译实测（serial，island，guard 3 槽）

| 模块 | wall (s) | max RSS (GB) | 日志 |
|---|---:|---:|---|
| Common | 4.34 | 5.38 | `logs/final_Common.time` |
| B3Bridge | 5.07 | 5.51 | `logs/final_B3Bridge.time` |
| AlignKit | 4.57 | 5.40 | `logs/final_AlignKit.time` |
| FCalib | 5.99 | 5.48 | `logs/final_FCalib.time` |
| AlignPCalib | 101.80 | 10.67 | `logs/final_AlignPCalib.time` |
| SBCalib | 37.24 | 5.45 | `logs/final_SBCalib.time` |
| CTCalib | 3.84 | 5.33 | `logs/final_CTCalib.time` |
| LeafCalib0 | 42.95 | 10.30 | `logs/final_LeafCalib0.time` |
| RootCalib | 3.83 | 5.35 | `logs/final_RootCalib.time` |
| **合计（串行）** | **209.6** | — | 全部 rc=0 / errors=0 |

## 4. Goal 3 成本模型与 PAUSE_COST（实测，非外推）

8 片 guarded B&B 搜索（exact-rational，`logs/search_g4c.log`，总 2,986.3 s）：

| 片 (y1,y2,y4) | 叶数 | max 节点 | min slack | 搜索 (s) |
|---|---:|---:|---:|---:|
| LLL | 104 | 548 | 5.76e-4 | 105 |
| LLR | 225 | 512 | 1.37e-3 | 216 |
| LRL | 181 | 542 | 6.46e-4 | 188 |
| LRR | 397 | 506 | 1.74e-4 | 384 |
| RLL | 223 | 542 | 3.17e-4 | 238 |
| RLR | 572 | 506 | 6.78e-5 | 561 |
| RRL | 397 | 536 | 4.08e-4 | 403 |
| RRR | 928 | 500 | 8.20e-5 | 891 |
| **合计** | **3,027** | 548 | — | 2,986 |

* 单叶实测 = `LeafCalib0`（548 节点证书）：**42.95 s wall / 10.30 GB RSS**，
  扣除 import 底（`RootCalib` 3.83 s）后边际 ≈ **39.1 s**。
* 全舰队：3027 × 42.95 s = **36.1 CPU·h ≈ 31.4× HOL Azure 1.148 CPU·h**
  ⇒ §7.3 **OVER-BAND（>3×）**，只能用户明批（编排者不得自批），
  故 **PAUSE_COST**；本判定只限当前 NLI6/DAG 表示与当前预算（§7.2）。
* 并发墙钟：护栏 RSS ≤24 GB ⇒ 10.30 GB/叶最高 **2 并发**
  （20.6 GB；3 并发 30.9 GB 超限）⇒ **~18.1 h 墙钟**；patch 体积
  下限 3027×~40 KB ≈ **121 MB**（再加每片 AlignP ~8.8 MB×8 ≈ +70 MB）。
* 已覆盖：B3 桥（一次性，18 条 γ4 rest 债共享）、NLI6 迷你栈、发射管线
  （`src/gen_g4.py` 的 `g4c` 分支：按片生成 F/AlignP/SB/CT/Leaf/Root 全套 +
  `G4cGlue` 接线模块）、8 片叶盒与 volume-split 路径、根盒精确平方端点。
* 未覆盖：3027 叶的编译、8 片的 `RootG4c*` 与 `G4cGlue` 落库、`Nli.lean` 接线。
* 重启条件：编排者批编译窗口（≥2 并发槽）或 NLI6 提速/分段落地；发射命令
  `python3 -I src/gen_g4.py g4c`（生成到 work/ 下，不写主仓）。

## 5. 交接边界与接线点

* `RootCalib.e2e` 是**校准子盒**（BIXPCGW9455898160 低角片：
  y1∈[2.463508844180009, 2.47]，y2..y6∈[2,2.01]）上的 1 叶端到端，
  用于验证"B3 桥 → F 链 → 形状折叠 → 核证书 → 覆盖树"语法全通；
  **不是**全盒 BIXPCGW 债（134 子案，HOL 16.507 CPU·h）。
* g4c 接线点（陈述冻结，接线只改 1 行）：
  - 供体定理：`lean/Kepler/Nli/Kernels/Gamma4/Gamma4WideBanks.lean:162`
    `nliRestGLFVCVK4y4crit_of_main (h : ∀ y1…y6, g4wBcrit y1…y6 →
    0.0057 < gamma4fgcy y1…y6 lmfun / 3) : bank_GLFVCVK4y4crit`
    （即需证 `γ4 > 0.0171`；数值 8 片 min ≈ +0.048）。
  - 债位：`lean/Kepler/Nli/Assembly/Nli.lean:1477`
    `theorem nliRestGLFVCVK4y4crit : bank_GLFVCVK4y4crit := sorry`（保持原样）。
* 18 条 γ4 rest 债族共享本桥 + 本生成器；每债边际成本 = 叶舰队编译。

## 6. 主仓 / patch 校验

* 主仓 HEAD `fb01dc1de`，`git status --porcelain` = **0 行**（无 tracked 改动；
  主仓无 `Kepler/Nli/Gamma4B3/` 目录——全部为新文件）。
* `git apply --check /tmp/.../patch.diff.new` = **PASS**（在 `fb01dc1de` 上）；
  patch 与快照 `patch.diff` 逐字节相同（cmp），sha256
  `7d36776b67f58fc44da3173a34f51e6da76b863cb63ac0b8ea21307c3c360079`。
* 快照 `find -type l | wc -l` = **0**；文件清单与校验和见 `SHA256SUMS`。

## 7. ERRATA / 修正（历史不覆写，追加式）

1. **成本模型修正**：早期草稿的 100–150 CPU·h 是 T11Pilot 线性外推
   （125 s/叶，未计本族 548 节点与 import 结构）。实测单叶 42.95 s ⇒
   **36.1 CPU·h ≈ 31.4×**。结论不变（仍 OVER-BAND ⇒ PAUSE_COST），
   但一切引用须用本实测值。
2. **`div_gt_iff₀` 在 Lean 4.32 Mathlib 不存在**：g4c 结论分支改用
   `lt_div_iff₀ (by norm_num : (0:ℝ) < 3)`（等价变换，只影响尚未发射的
   g4c 模块；已修入 `src/gen_g4.py:1240`，交付的 9 模块不含此分支）。
3. **48 元 pair-preserving 群不是 deltaX 不变群**：真不变群 = 24 元四面体
   旋转群（保持 opposite-pair 且偶定向）；第一版 47 条旋转引理中 25 条为
   假命题，被 `ring` 正确拒绝；v15 重写为 23 条**合流**引理。
4. **NEG 节点语义**：NNode 中 `NEG(d4)` = `(3, 0, child)` = `f0 x − f_child x`，
   塌缩式产出 `(0 − atom4)·inv√`；用 `zero_sub` + `div_eq_mul_inv` 归一，
   dih-have 收口用 `ring_nf`。
5. **bash 3.2 陷阱**：`${m//./\/}` 产生字面反斜杠，必须 `tr '.' '/'`；
   输出 olean 必须落在 LEAN_PATH 首个含 `Kepler/` 的池 entry（§7.1-19）。
6. **namespace ≠ 路径（PR-73 增补）**：`B3Bridge.lean` 的 namespace 是
   `Kepler.Text`（FQN `Kepler.Text.b3_*`），不是 `G4B3.*`；其余 8 模块为
   `Kepler.Text.TaylorSecond.NLI6.G4B3.*`。消费时按 FQN 引用。

## 8. 禁造边自查

* patch 扫描：`axiom` 声明 **0**；`native_decide`/`sorry`/`admit` 仅出现在
  9 行注释的 "Trust: no …" 文案中，**0 处实际使用**；`set_option` 仅
  `autoImplicit false` / `maxRecDepth 4896` / `maxHeartbeats 4000000`
  （编译资源，不涉信任）。
* 零 `lake build`、零 certtm；本车道同一时刻 ≤1 lean，每次编译前
  `guard_wait`（日志含 `[guard]` 行）；PPID orphan 自检；无 `exec`。
* 主仓 tracked 零改动（§6）；快照 0 symlink。
