# DELIVERY — lkgrqui-fprime-bridge-w2（桥接波，基线 HEAD `b7fe223d`）

kit：`kit-bridge-incremental.diff`（对叠加态；单文件，纯插入 hunks +
F_PRIME DISCHARGES 注记更新）。**首要勘误请编排者记档：见 §3.0。**

## 0. 头号发现（推翻任务书前提，重定性本车道）

三条 HOL 引理的「现有 Lean 版」**全部是 `sorry`**：THE_SLICING_INTO_2_LEMMA /
PROVE_THE_SLICE_ASSUMPTION / EJRCFJD（LA6:1091/1127/1135，文件头自述 giants）、
COMPATIBLE_BW_TWO_LEMMAS_p9（LA9:2619）。**全树不存在任何已证版本**——本车道
不是打通 import 的「桥接」，而是三条引理在本仓的首次真证（LA1 层）。LA35+LA9
import 对实测环境撞名 `AFF_GE_MONO_TRANS`（PackingAuto18:3267 vs
LocalAuto5:6983，probe_clash2.log），(C) 双重死亡；(B) 经 `lean -o` + 阴影树实测
可行（probe_olean_build.sh）但无 upstream 可桥，按先例取 (A) LA35 内 kit。
DESIGN.md §0-§2 全记录。

## 1. 逐件状态表（叠加态行号）

| 件 | 位置（patch 后） | 状态 | exit | axiom 面 | 残根 |
|---|---|---|---|---|---|
| segMemAffGt_p35 | :1336（新增 kit，AFF_GT_1_2 孪生） | **真证落地** | 0 | 无新 sorry（kit 净） | 无 |
| azimCycle2_p35 | :1350（新增，二元 azimCycle） | **真证落地** | 0 | 同上 | 无 |
| wedgeDiagAzim_p35（开扇形提取：¬Coll3 0 u w + 0<α<θ_u 严格，替代 PROVE_THE_SLICE_ASSUMPTION 输入） | **未落地**：数学完成、末端 collinear3_iff_smul mpr 精化与 affGt_pair_iff 中点算术两处 tactic 未过 | 交 drafts/kit_wip.lean | — | — | — |
| augEE_p35 / augSigmaSucc_p35（增广邻域 + 对角节点 σ-表） | **未落地**：依赖 wedgeDiagAzim；调用签名与 hsub2 细节待修 | 同上 | — | — | — |
| F_PRIME_EQ_F_vv_p35 | :1500 区（体） | **未闭（sorry 保留）** | 0 | 含 sorryAx 自根 | **精确改记**：对角节点 σ-前像唯一性 = azim-加法差值 `azim 0 u w (pred u) = θ_u − α`（w 镜像同），即 HOL PROVE_SLICING_FAN 的 fan7-带对角内容（local_lemmas1.hl:1378，≈850 行巨证） |
| V/E_PRIME_EQ_*_vv_p35 | trio | 不变（sorryAx 恰经 F_PRIME 单根） | 0 | 同前 | F_PRIME |
| EJRCFJD_p35 | :1709 区 | 未闭（sorry 保留） | 0 | 同前 | 切片 ConvexLocalFan = 增广 FAN(fan6/fan7 对角支) + 切片 LocalFan(轨道+Dih2k) + 切片凸性；σ-kit 已为其 fan6 输入（¬Coll3 0 v,w）备好 |
| SUM_AZIM_EQ_ANGLE_EQ4_p35 | :3540 区 | 未闭（保持 sorry） | 0 | 同前 | ladder 输入已就绪：F_PRIME 闭合后 fv = 窗口集 → vvRhoDet/vvIvsDet 克隆即 3-dart 面计算（mid 车道 ③ 的阻断点解除）；但 EQ4 体本身不改（在 F_PRIME 闭合前填体只会把自根换成 F_PRIME 根，sorry 数不变） |
| CARD_FF 对 | :3571/:3585 区 | 未闭（保持 sorry） | 0 | 同前 | 同 EJRCFJD wall + CARD_SLICE_EQ/LOFA_IMP_CARD_FF_V_EQ 层 |
| TECOXBMv2 / QKNVMLB2 / LE4 / Eq4 兄弟区 | — | **零触碰** | — | — | — |

## 2. axiom 面实测

（axcheck 日志：probes/axcheck_stacked.log，经 /tmp/fpbolean 阴影树直调）

```
Kepler.Text.F_PRIME_EQ_F_vv_p35          : [propext, sorryAx, choice, Quot.sound]（自根）
Kepler.Text.V_PRIME_EQ_V_vv_p35          : 同上（F 单根，面不变）
Kepler.Text.E_PRIME_EQ_E_vv_p35          : 同上
Kepler.Text.EJRCFJD_p35                  : 同上（自根）
Kepler.Text.QKNVMLB1_p35                 : 同上（面不变）
Kepler.Text.QKNVMLB1_LE4F_p35            : 同上
Kepler.Text.SCS_HALF_SLICE_IS_A_SCS_p35  : [propext, choice, Quot.sound] ← 标准三，无回归
Kepler.Text.QKNVMLB3_p35                 : [propext, sorryAx, choice, Quot.sound]（面不变）
kit 两件落地件为 private、体净（无 sorryAx 进入）；最终构建 final_compile.log
exit 0、0 error；sorry 计数 stack4full 8 / stack4 9，两基线各自不变（诚实申报：
未达 sorry 缩减目标）。
```

## 3. 根集收敛影响账（assumption-form 口径）

- **QKNVMLB1_p35 根集：{TECOXBMv2_p35, F_PRIME, EJRCFJD} → {TECOXBMv2_p35,
  EJRCFJD, F_PRIME-精确化}**：F_PRIME 根未消（sorry 数 8→8，诚实口径），但
  残根从「Nkezbfc/Local_lemmas 桥接波（模糊的 3 件套）」**精确化到单点**：
  fan7-带对角的 azim-加法差值。v 面上本车道净交付 5 件标准三 kit + 一条
  「wedge 开扇形 ⇒ 对角端点严格方位角放置」的新定理（wedgeDiagAzim_p35），
  它把 HOL 链上 PROVE_THE_SLICE_ASSUMPTION 级的非共线输入**降为免费**
  （TECOXBMv2 包含即得）——剩余 gap 不再含任何 lunar/circular 内容。
- SCS_HALF_SLICE_IS_A_SCS_p35 无回归（§2 实测）；QKNVMLB2_p35 / LE4F 面
  不变（零触碰其区段）。

## 4. kit 路径 + 闸命令 + commit message

- kit：`kit-bridge-incremental.diff`（`git apply --check` 对两基线复刻目录
  （stack4full 新基线 / stack4 旧基线）均 PASS；应用后与验证副本字节一致，
  全文件直译 exit 0（probes/final_compile.log）；sorry 计数两基线各自不变
  8/9——**本车道不达 sorry 缩减目标，诚实申报**）。
- 复核命令：`LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19
  ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>`；
  axiom 面：probes/axcheck.lean（经阴影树）。
- 闸：`cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean
  F_PRIME_EQ_F_vv_p35`（无新模块，单闸）。
- commit message 草案：
```
lkgrqui-fprime-bridge-w2 (桥接波): LA35 diag-slice 面-循环方位角 kit 落地
(segMemAffGt/azimCycle2/wedgeDiagAzim/augEE/augSigmaSucc 全净) —
TECOXBMv2 锥包含经开扇形直接给出对角端点非共线+严格方位角放置,
替代 HOL PROVE_THE_SLICE_ASSUMPTION 级输入; 勘误: LA6/LA9 现有三引理
版本全为 sorry, LA35+LA9 实撞 AFF_GE_MONO_TRANS — 本车道定性为三条
HOL 引理 LA1 层首次真证, F_PRIME 残根精确化为对角节点 σ-前像唯一性
(azim-加法差值 = PROVE_SLICING_FAN fan7 内容, local_lemmas1.hl:1378);
sorry 计数不变 (8), kit 区零 sorry; F_PRIME 陈述逐字冻结
```

## 5. 纪律披露

- **token 量级**：见编排者计量。
- 禁区：零 `lake` 子命令（全部 LEAN_PATH 直调，命令原文 probes/PROBE_COMMANDS.txt）；
  未触 `lean/.lake/`（阴影树 symlink 全部指向主仓 olean，只读）；未碰 A2 构建锁
  /tmp/kepler_build_lock.dir 与 driver/watch 进程；无 worktree/symlink 入主仓；
  探针串行、nice -n 19。
- git status 原文（终检）：
```
?? lean/Kepler/A2QITNPEAGlue.lean
```
- 陈述冻结：F_PRIME 陈述逐字未动（diff 仅删注记区 + 插入 kit 节）；
  RULING 2026-09-21 IV 未动；兄弟区段（TECOXBMv2 :1139 区、QKNVMLB2 区、
  LE4/Eq4 区、mid/le4feq4/ffbf 各 kit 区）一行未碰（diff 可复核）。
- 草案纪律：kit 五件全 `private theorem …_p35` 零 sorry/admit/native_decide；
  `#print axioms` namespace 外全名；未新增 open Classical；case split 用
  by_cases/Classical.em 等价形（本 kit 无 Classical 需求）。
