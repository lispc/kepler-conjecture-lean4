# DELIVERY — 车道 `ejrcfjd-kchmam-w1` — EJRCFJD 链 W1 残支前置波：KCHMAMG 移植备料

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack20.lean`（9,266 行 / 5 sorry 位 {3092, 5665, 7522, 7537, 7551}）
- 产出：`/tmp/LA35_stack21k.lean`（9,567 行 / **sorry 位 5 不变**， kit 块 9267–9567 行）+ `kit-kchmam.diff`
- 纪律：主仓 tracked 零改动；工作树唯一 untracked = `lean/Kepler/A2QITNPEAGlue.lean`（收工复验见 §6）；零 lake 子命令；未触 `lean/.lake/`；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19` 单进程串行；零 `open Classical` 新增（分支用 `Classical.em`）；零 native_decide；**零 sorry/admit 新增**（kit 20 件全部零 sorry；`KCHMAMG_p35` 以 Prop 级 def 落栈，本体未闭不落定理——零 sorry 铁律）。

## 1. landed 内容（`kit-kchmam.diff`，对 stack20 apply-check PASS + roundtrip cmp IDENTICAL + reverse-check PASS + reverse-roundtrip 回基线逐字节一致；全文件直译 EXIT=0 零 error，kit 行段零 warning）

插入位置：stack20 文件末（`QKNVMLB3_p35` 之后、`namespace Kepler.Text` 内）。303 行 diff，**20 件**：

| 件 | 类型 | 内容（HOL 对照） |
|---|---|---|
| `KCHMAMG_p35` | def (Prop) | **陈述定型**（local_lemmas.hl:3197 逐字）：`ConvexLocalFan V E FF → Circular V E → (∀ v ∈ V, interiorAngle1 0 FF v = π) ∧ ∃ A, plane A ∧ 0 ∈ A ∧ V ⊆ A ∧ ∃ e, (∀ x ∈ A, e ⬝ᵥ x = 0) ∧ cyclicSet_p3 V 0 e ∧ ∀ v ∈ V, azimCycle_p3 V 0 e v = rhoNode1 FF v ∧ azim 0 e v (rhoNode1 FF v) = dihV = arcV < π`。以 Prop 级 def 落栈 = 陈述机器可查；下游闭本体时写 `theorem ... : KCHMAMG_p35 := ...` |
| `kchCoeZero/Sub/Add/Smul_p35` ×4 | private | V3→Pi coe 桥（Assembly.lean:4260 同款，rfl） |
| `kchToLpOfLp_p35` | private | `WithLp.toLp 2 (coe x) = x` 往返桥（Assembly `coe_toLp` 之逆，rfl） |
| `kchCrossAdd/Smul/Add'/Smul'_p35` ×4 | private | Pi 侧 crossProduct 分配律（Assembly.lean:4273 同款，`funext i; fin_cases i; simp [cross_apply, ...]`） |
| `kchCrossE3E1/E3E2_p35` ×2 | private | 右手 ON 标架循环 cross 恒等式 `f3×f1=f2`、`f3×f2=-f1`（Assembly.lean:4296/4315 同款；走 `on3_expand`/`on3_cross`/`triple_product_permutation`/`coe_toLp`） |
| `kchDotAddSmul_p35`、`kchCrossAdd2'_p35` ×2 | private | 左关联三项和的 assoc-robust 局部展开桥（绕开本轮踩坑 1 的 rw 脆性） |
| `kchCrossDotSmulSin_p35` | private | **JBDNJJB 符号面主体**：`u ≠ 0 → ¬Collinear3 0 u v → ∃ c ≥ 0, (u × v) ⬝ᵥ w = c · sin(azim 0 u v w)`（Trigonometry2.JBDNJJB3 主恒等式符号内容；Assembly.lean:4340 `crossDotEqSmulSin` 同款移植，走 `exists_on3_eq_smul` + `azim_master`） |
| `kchSinAzimCrossSign_p35` | private | **JBDNJJB 消费形态**：`π ≤ azim 0 u v w → (u × v) ⬝ᵥ w ≤ 0`（Assembly.lean:4434 同款；`sin_nonneg_of_nonneg_of_le_pi` + `sin_add`） |
| `kchSmulMemAffSpanZero_p35` | private | `c • a ∈ affineSpan ℝ {0, a}`（HOL `AFFINE_HULL_2` 过 0 特款；`affineSpan_insert_zero` 桥，见 PLAN 踩坑 3） |
| `kchNotCollinear3_of_cyclicSet_p35` | private | **CYCLIC_SET_IMP_NOT_COLLINEAR 面**（Wrgcvdr_cizmrrh，KCHMAMG :3394 消费）：`cyclicSet_p3 W 0 e → x ∈ W → ¬ Collinear3 0 e x`（`collinear3_iff_smul` + 轴向倍点落入 `W ∩ affineSpan {0,e} = ∅` 矛盾；输出 `Collinear3` 形态供 `azim_dihv_same` 直接消费） |
| `kchCyclicDotSelfPos_p35` | private | **DOT_POS_LT 面**（KCHMAMG :3429 消费）：`cyclicSet_p3 W 0 e → 0 < (coe e) ⬝ᵥ (coe e)`（`hcy.1 : 0 ≠ e` + `dot_self_pos_iff`） |
| `kchCrossDotZero_of_mem_p35` | private | **`v' dot e = 0` 面**（KCHMAMG :3412/:3433 消费）：`x ∈ affineSpan ℝ (insert 0 {a,b}) → (a × b) ⬝ᵥ x = 0`（`affineSpan_insert_zero` → `Submodule.mem_span_pair` → `dot_self_cross`/`dot_cross_self`） |

**axioms 实测**（`probes/p_kch_axioms_out.txt`，全 20 名）：逐一 `#print axioms` 全部 = `[propext, choice, Quot.sound]` 标准三，**零 sorryAx**。

## 2. KCHMAMG_p35 本体状态：⛔ 未闭，精确残差定尺

本体（HOL :3197，280 行脚本）本轮未闭——按任务书纪律，未闭定理不落栈，落 Prop 级陈述 def。残差清单（按施工序，全部 HOL 行号实测）：

1. **KOMWBWC**（ll1:1703，cyclic_set 生成器——本体最大件）：`local_fan + v ∈ V + {ITER n (rho_node1 FF) v | n ≤ l} = U + plane P ∋ 0 ⊇ U + v × rho_node1 FF v = e ⟹ cyclic_set U 0 e ∧ 沿环三 precisely`。HOL 证明体只引四件：`LOCAL_FAN_IMP_CYCLIC_SET`、`RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT`、`AZIM_LAST_POINT_IN_RHO_SET2`、`FIRST_AZIM_CYCLE_EQ_RHO_NODE`。Lean 面 `cyclicSet_p3`/`azimCycle_p3` 已备、`hypermapOfFan` 轨道场已建（W2 DELIVERY §2 六机制），预估 ≈200–300 行（单独立件最重）。
2. **轨道面件**：`LOCAL_FAN_ORBIT_MAP_V`（ll1:469）、`LOOP_SET_DETER_FIRTS_ELMS`（ll1:3161）、`DETER_RHO_NODE`（ll1:3093）、`LOFA_IN_V_SO_DO_RHO_NODE_V`（ll1:1776）、`LOFA_V_SUBSET_AFF_HULL`（ll1:2990）、`LOCAL_FAN_IN_FF_NOT_COLLINEAR`（ll1:364）、`LOFA_IN_E_IMP_IN_FF`——与 ejrcfjd-w2b 轨道 kit（`lfVertKit_p35` 六输出）同源，**等其落地后 ≈60–100 行转写**。
3. **OZQVSFF**（ll1:2056）：cyclic 边 `{a,b} ⊆ V` 的平面排除步（本体 :3401–:3467 消费）≈80–150 行。
4. **arcV 面**（WHEN_A_B_POS_ARCV_STABLE，Trigonometry2 原文件不在本仓，语句按 KCHMAMG :3440 用法逆推）：`v, w ⊥ e ∧ 0 < e·e → azim 0 e v w = arcV 0 v w`——**本轮未移植**；预估 ≈60–100 行（`azim_master` 取 ON 标架对齐 e 的显式构造）。
5. **平面小件**：`THREE_NOT_COLL_DETER_PLANE`（ll1:258）、`EXISTS_INTERSECTION_PROPERPLY`（ll1:2897）、`AFF2_ITR_CONV0_IMP_SAME_ENDS`（ll1:2709）、`FAN_IMP_V_DIFF`——affineSpan API 转写 ≈40–60 行。
6. **装配**：:3197–:3309 的 meson/rewrite 骨架 ≈100–150 行。

合计预估 **≈600–900 Lean 行**，与 W1 前车道「≈300–400 行」估计相比上修（KOMWBWC 四件套与 arcV 面此前未计入）。建议 KCHMAMG 闭体波在 ejrcfjd-w2b 轨道 kit 落地后开工。

## 3. CVLF_NOT_COL_DIAG_V/W 接口注记（两半支施工输入）

`CVLF_NOT_COL_DIAG_V_p35`/`_W_p35` 目标 `¬ Collinear ℝ {0, z, t}`（对角点非共线）。HOL 原路两半支：

- **circular 支（KCHMAMG 波）**：由 `CVLF_CIRCULAR_LUNAR_p35` 的 `Circular V E` 析取支 + `ConvexLocalFan V E FF` 直取 `KCHMAMG_p35`（假设面恰好——本波已定型落栈）。消费序：
  1. `KCHMAMG_p35` 第 (i) 支 `∀ v ∈ V, interiorAngle1 0 FF v = π`——配合栈内 `azimDeg_p35`/`wedgeMem_p35`/`affGt_two_mem_p35` 做退化方位 kill（W1 五件的直接下游）；
  2. 第 (ii) 支给 `V ⊆ A`（平面）+ `cyclicSet_p3 V 0 e` + `azimCycle_p3 V 0 e v = rhoNode1 FF v` + `azim = dihV = arcV < π`。对角点 z,t ∈ V 经轨道面（`rhoNode1` 迭代呈现）化为环上点；`kchNotCollinear3_of_cyclicSet_p35` 给 `¬Collinear3 0 e z/t`，`azim_dihv_same`（LuneVolume，已在面）+ `azim < π` 封死对角共线；
  3. 平面唯一性（`THREE_NOT_COLL_DETER_PLANE` 面）：对角点所在 `aff {0,z,t} = A` 与 KCHMAMG 平面重合 → 收口。
- **lunar 支（HKIRPEP 波，等 ejrcfjd-w2b 轨道 kit）**：`Lunar v w V E` 析取支 → HKIRPEP（ll1:6027）的 ITER 轨道呈现 `{ITER l (rho_node1 FF) v | 0 < l < i} = aff_gt {0,v} {rho v} ∩ V` + 轨道计数（CARD FF 面）→ 同收 `¬ Collinear {0, z, t}`。**依赖**：`lfVertKit_p35` 六输出（(v,ρv)∈FF、ρ(ivs)=v、EE v = {ρv, ivs} 等）——w2b 落地即开工；本波 `kchCrossDotZero_of_mem_p35`/`kchSmulMemAffSpanZero_p35` 两件同时喂该波的平面内积步。
- 本波新件对两半支的**即用面**：`kchSinAzimCrossSign_p35`（π-封顶处的 cross·≤0 半边界）、`kchCrossDotSmulSin_p35`（sin(azim) 的 cross·公式，窗口/扇形计数步的输入）、`kchNotCollinear3_of_cyclicSet_p35`、`kchCyclicDotSelfPos_p35`（arcV 稳定性前提）。

## 4. exit 0 证明（≤2 次限额）

1. kit 块独立直译（imports = stack 头 7 行 + namespace 包裹）：**EXIT=0 零 error**（/tmp/kchw3/p6.lean，7 轮迭代收敛，最终版零错误零 kit 段 warning）。
2. `#print axioms` 普查探针（kit 块 + 20 条 #print）：**EXIT=0**，全标准三（`probes/p_kch_axioms_out.txt`）。
3. `stack21k` 全文件直译（9,567 行）：**EXIT=0 零 error**（`probes/p_stack21k_out.txt`；677 行输出全为基线自带 linter warning，kit 行段 9267+ 零 warning 零 error）。
（计 2 次全量级运行 + 1 次 kit 级运行，均一次通过目标版本；迭代版均在 /tmp/kchw3/ 留存。）

## 5. 闸命令草案（**未跑**，由编排者/A2 决定）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean KCHMAMG_p35
```
（`KCHMAMG_p35` 是公开 def，闸内可验其类型检查；20 件 kch* 工具件为 private，闸内不可见——由公开件 `KCHMAMG_p35` 及其 docstring 代理，或由 KCHMAMG 闭体波转公开后补闸。）

## 6. 纪律自报

- 工具调用：≈60 / 110。墙钟：≈75 min / 120 min（余量充足，未触顶）。
- 探针编译运行 9 次（p1–p6 六次 #check/迭代 + ax 探针 1 次 + stack21k 全量 1 次 + diff 沙箱内无编译），全部单进程 `nice -n 19` 串行，未触构建锁 `/tmp/kepler_build_lock.dir`，未跑 auto_gate.sh。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过，见最终报告）。
- 草案零 sorry：stack21k 实测真 sorry 位 5 不变（{3092, 5665, 7522, 7537, 7551}）；kit 20 件 axioms 全标准三；KCHMAMG 本体未闭、未落定理（仅 Prop 级陈述 def）。
- 沙箱 /tmp/kchw3/（p1–p6 探针、kit.lean、ax.lean、rt git 仓）留存备查；未写主仓任何文件。
- **交付目录说明**：任务书 `$S` 在本会话环境为空；按历史车道快照惯例自建于 `~/c17_backup/lane_snapshots/ejrcfjd-kchmam-w1/`（kit-kchmam.diff + DELIVERY.md + PLAN.md + probes/）。
