# DELIVERY — scs5m2asm-w1（SCS_5M2_IMP_SCS_5T1_p29 本体，5M2 线最终 keystone）

车道：scs5m2asm-w1 ｜ 日期：2026-11-14 ｜ 基线 HEAD `734037ab`
（开工时 HEAD `ab9a1e2f`；施工期间上游前进 5 笔 `98d5c9db..734037ab`，
**均不触碰 LA29**——`git diff ab9a1e2f HEAD -- lean/Kepler/Text/LocalAuto29.lean`
为空，`git show HEAD:…LocalAuto29.lean` 与开工 b/ 副本逐字节同；patch 在
新 HEAD 上 `git apply --check` RC=0）
工作区：`/tmp/scs5m2asm-w1/` ｜ 产物：本目录 ｜ 改动文件：仅
`lean/Kepler/Text/LocalAuto29.lean`（`patch.diff`，+308/−15）

## 判词

- **目标件 `SCS_5M2_IMP_SCS_5T1_p29`（LA29:3909）：真证，标准三。**
  LA29 全文件最后 1 条 sorry 关闭，**LA29 实现 in-file-sorry-free**
  （`declaration uses 'sorry'` 计数 0→0 处、`^\s*sorry\b` 0 处、
  编译 RC=0 / error 0 / 29.9s）。
- **直接消费者连带清债**：`HIJ_STEP_1_p29`、`HIJQAHA_p29`（此前因消费
  目标件而带 `sorryAx` 搬债）同探针转**标准三**（原文见
  `logs/evidence-probes.log`）。
- 上游 `HIJ_STEP_1_p29`/`HIJQAHA_p29` 本体此前已由 la29-hijqaha-w1
  （2026-10-28）真证装配，本 lane 不动其文本。

## 1. 战场现态（探针实测，非文件头）

LA29 文件头「Remaining 5 sorries」已过时。开工实测全文件仅剩 1 条 sorry
（即目标件）；`JCYFMRP_V3_p29`（tfitskc-w1，2026-11-13）、
`JCYFMRP_V2_p29`（jv23-w1，2026-11-12）、`xrr_le_1553{,_BB}_p29`
（xrr1553-w1，2026-11-13，58765579）、slice kit / MM 转移
（la29-slice-w2 / la29-hijqaha-w1）全部已落地。k4c5m2-w1 判词里的两个
硬缺口（IUNBUIG_p18 `ab9a1e2f`、xrr 双件）均已清零——**主目标不再
BLOCKED**。

前置现态探针表（`logs/probe-prereq.log`，26 件全绿，全部
`[propext, choice, Quot.sound]`）：RRCWNSJ_p26、JCYFMRP_V3_p29、
JLXFDMJ_ge4_p27、XWNHLMD_MM_p26、NUXCOEAv2_p28、BB_RHO_NODE_IVS_p26、
PROPERTIES_GENERIC_p29、IUNBUIG_p18、coplanar_aff_gt_simple_p18、
AZIM_COND_FOR_COPLANAR、convex_local_fan_azim_le_pi、
BBS_IMP_CONVEX_LOCAL_FAN_p34、SCS_5M2_IS_SCS、SCS_5M2_BASIC、
SCS_5T1_IS_SCS_p29、SCS_5T1_BASIC_p29、SCS_M_5M2_p29、
h0_LT_B_SCS_5M2_p29、MMS_IMP_BBS_p28、BB_VV_FUN_EQ_p26、
PROPERTIES_GENERIC_LOCAL_FAN_p9、J_SCS_5M2_0_p29、
B_LE_CSTAB_5M2_p29、B_LE_CSTAB_5M2_A_LT_B_p29、two_lt_two_h0_p20。

## 2. 证明路线（HOL `local/HIJQAHA.hl:3579-3945`，逐段对照）

陈述零改动（含 `main_nonlinear_terminal_v11` 前置，SF 不动）。结构按
HOL 相位重组（HOL 把 `dist01=2` 子目标插在中间，Lean 侧先收口再复用）：

0. **共享数据**（HOL ABBREV_TAC V/E/FF）：`set V/E/FF`；
   `MMS_IMP_BBS_p28` → BBs；`hBB.2.2.2` 右支 → `ConvexLocalFan`
   （k=5>3，`K_SCS_5M2` 排左支）；`hclf.1` → `LocalFan`；
   周期性 `hper : Periodic v 5` 给出 `v 5 = v 0`、`v 6 = v 1`。
1. **genericity**（HOL MP_TAC RRCWNSJ）：`RRCWNSJ_p26` at scs5M2，
   `3<k` 走 `K_SCS_5M2` 重写；diag 两腿来自
   `h0_LT_B_SCS_5M2_p29`（4h0<b 与 a≤cstab）+ 假设 `hall`；
   边腿 `B_LE_CSTAB_5M2_p29.1`。
2. **紧边 + 全边转移**（HOL JCYFMRP_V3/JLXFDMJ）：`JCYFMRP_V3_p29`
   给紧边 `(i1, hbi1, hdi1)`；`JLXFDMJ_ge4_p27` at i1 +
   `SCS_M_5M2_p29 : scsM scs5M2 = {0}` →
   `hdistJ5 : ∀ j, j % 5 ≠ 0 → dist (v j) (v (j+1)) = 2`。
3. **三角 azimuth 分岔证 `dist (v 0) (v 1) = 2`**（HOL elements 2-16；
   ≤π 事实用模型级 `convex_local_fan_azim_le_pi`（LA38:2747），
   绕开 p2 层）：
   - `azim 0 (v 0)(v 1)(v 4) = π` 支：`AZIM_COND_FOR_COPLANAR` →
     `Coplanar {0,v4,v0,v1}`（period 重写 + 集置换）→
     `coplanar_aff_gt_simple_p18` at i=4（hcol4 由 PROPERTIES_GENERIC
     对 {v1,v4}）→ `haff0`；非共线 `hnc0` 同对；`a 4 0 = 2`、
     `b 4 0 = 2h0` 走 funlist 表值 simp；`NUXCOEAv2_p28` at (l,j)=(0,4)
     → `a 0 1 = dist (v 0)(v 1)`，配合 `a 0 1 = 2` 收口。
     not-lunar：`Generic → ¬Circular` 直接否定 `Lunar` 首合取
     （HOL 的 CIZMRRH 三叉在本树有 LA3 版但谓词层级不同，本 lane
     用更直接的 genericity 路线，效果等同 HOL 的「generic ⇒ 非 lunar」）。
   - `azim 0 (v 1)(v 2)(v 5) = π` 支（v 5 = v 0 重写）：同型，
     `coplanar_aff_gt_simple_p18` at i=0 + `NUXCOEAv2_p28` at (1,2)；
     结论第二合取 `a 1 5 = dist (v 1)(v 5)` 配合 `a 1 5 = 2` 与
     `v 5 = v 0`、`dist_comm` 收口。
   - 双 `<π` 支：`BB_RHO_NODE_IVS_p26` 定 `rhoNode1/ivsRhoNode1` →
     `interiorAngle1` 两角即两 azim；`xrr_le_1553_BB_p29` at 3 和 1
     （非共线来自 PROPERTIES_GENERIC 对 {v0,v3}、{v1,v3}；边长来自
     hdistJ5）→ `IUNBUIG_p18` 全部槽位直供 → `dist (v 0)(v 1) = 2`。
4. **mod-5 全边**（HOL SUBGOAL_THEN !j）：`j%5=0` 走周期重写归约到
   `dist01`，否则 `hdistJ5`。
5. **`BBsV39 scs5T1 v`**（HOL elements 20-23 的 BBs 核验）：
   `csAdj` 三分（split_ifs）：同余支 `v i = v j`（BB_VV_FUN_EQ）；
   邻接支边=2（halledges）；diag 支下界 `cstab ≤ dist` 走 `hall`
   （scsDiag 形状与 csAdj else 分支逐字对应），上界 `dist ≤ 6` 走
   annulus 直径（`‖v i‖ ≤ 2h0` ×2 + `norm_sub_le`，4h0=5.04<6）；
   CLF 支 `Or.inr hclf`。
6. **运输**（HOL MP_TAC XWNHLMD_MM + EXISTS v, scs_5M2）：
   `XWNHLMD_MM_p26 scs5M2 scs5T1 v … rfl hvM hvBB1 le_rfl`
   （k 双 5、d 双 0.616 全 defeq），其内部
   `TAUSTAR_LE_0_XWNHLMD_p26` 自同一 BBs 数据派生 taustar<0。

## 3. 编译与探针（机器证据）

- 岛编：`cd lean && lake env lean --root=/tmp/scs5m2asm-w1/src -o …
  /tmp/scs5m2asm-w1/src/Kepler/Text/LocalAuto29.olean …`（`--root` 模式
  同 k4c5m2-w1），RC=0，`grep -c error` = 0，`declaration uses 'sorry'`
  0 处，real 27.6s/29.9s（`logs/compile-final.log`）。主文件尾**零
  `#print`**（23c16896 型泄漏防护）；全部 `#print axioms` 只在 /tmp
  副本内跑（`logs/evidence-probes.log`，RC=0）。
- 关键：探针必须在**自包含副本**内跑——`--root` 探针文件曾解析回主池
  旧 olean（§7.1-9 首 entry 独占），一度给出「目标件带 sorryAx」的
  **假阳性**（同文件旧 olean 的目标件仍是 sorry 体）；把 `#print` 放进
  /tmp 构建本体后得到干净真值（同教训见 tfitskc-w1 档 2/3 的
  「幻影 sorryAx」流程勘误）。
- 探针原文（`logs/evidence-probes.log`，自包含副本 RC=0）：

```
'Kepler.Text.SCS_5M2_IMP_SCS_5T1_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.HIJ_STEP_1_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.HIJQAHA_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.xrr_le_1553_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.xrr_le_1553_BB_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.JCYFMRP_V3_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.JCYFMRP_V2_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.PROPERTIES_GENERIC_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SCS_5T1_IS_SCS_p29' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ARC_222_p29' depends on axioms: [propext, choice, Quot.sound]
```

## 4. 行数/删除面/预算

- +308/−15（净 +293）< 600 预算；零新增 axiom/sorry/admit/native_decide。
- 删除面 = 1 条目标 sorry + 其 3 行 DISCHARGES 注释；另更新文件头
  FILE MAP 两处（Section E 现态 + 新 fill-wave 注记，均事实陈述）。
- 新增 `import Kepler.Text.LocalAuto18` 一行：LA29 原先不在 LA18 闭包，
  目标件的 `IUNBUIG_p18`/`coplanar_aff_gt_simple_p18` 两件必需；
  **双向 BFS 无环**（LA18 闭包 110 文件不含 LA29；LA29 闭包 111 文件
  不含 LA18——加入后为 112）。

## 5. 雷区实录（本轮实烧）

1. **`PROPERTIES_GENERIC_p29` 显式参序 `(V E FF v w h1 h2 h3 h5)`**：
   把 `hlf` 填进 `v : V3` 位、`(by simp)` 填进 `u1 : V3` 位时，
   Lean 不报错而是把应用挂起，在**大上下文中**触发 whnf 失控
   （8M 心跳耗尽，报错点只在定理头）。逐个跳过 `u1` 后一切正常
   （T0a/T0b1 对照实验定位，Probe8 全上下文秒过）。教训： application
   型错优先查参序，别先怀疑上下文。
2. **表值 simp 模式**（`simp [scs5M2, mkUnadornedV39, funlistV39, psort,
   assocdV39]` 直求 `a 2 1 = 2` 等 5 个具体格）——`logs/probe-mechanics.log`
   先行验证，照抄私有件 `b_edge_5M2_p29` 的公开写法。
3. **xrr 的第三参是 `norm (v i - v (i+2))` 不是 `dist`**：
   `xrr_le_1553_BB_p29` 结论里写 `norm (v i - v (i+2))`，换目标形要过
   `dist_eq_norm` + `norm_sub_comm`（`rw [← neg_sub]; exact norm_neg _`），
   不能直接 `rw [dist_comm]`。
4. **`AZIM_COND_FOR_COPLANAR` 方向**：`(azim=0 ∨ azim=π) ↔ Coplanar`，
   由 azim 事实推共面用 `.mp`。
5. **NUXCOEAv2 的 `v (l + (k-1))` 形参槽**：l=1 时是 `v 5` 不是 `v 0`——
   周期事实要以 `v 5` 形供给（`rw [← hv5]` 方向别反），`haff1` 的陈述
   也写成 `{v 2, v 5}` 让 `exact` 吃 defeq。
6. **scsDiag 与 csAdj else 分支的形状对应**：
   `¬((i+1)%5=j%5)` 要用 `fun h => h2 (Or.inl h.symm)` 包一层
   Eq.symm，不能裸传。
7. 注释收尾用 `└──…` 式，禁字面「减斜杠」（本轮全程未触雷，例行核查
   comment-depth 通过）。

## 6. 交付物

- `patch.diff`（`git apply --check` RC=0，基线 `734037ab`）
- `logs/compile-final.log`（RC=0/err0/sorry0/real 29.87s）
- `logs/evidence-probes.log`（自包含副本 11 件探针原文）
- `logs/probe-prereq.log`（前置现态 26 件探针）
- `logs/probe-mechanics.log`（机制验证）
- `b/LocalAuto29.lean.start`（开工副本 `ab9a1e2f`）+
  `b/LocalAuto29.final.lean`（交付副本）+
  `b/HIJQAHA_SCS_5M2_IMP_SCS_5T1.hl.txt`（HOL 原段 3579-3950）

## 7. 给编排者的后续建议

1. 闸：`bash scripts/auto_gate.sh Kepler/Text/LocalAuto29.lean SCS_5M2_IMP_SCS_5T1_p29`；
   roots 全量步按 §4 豁免口径。落库后 LA29 in-file sorry 归零，
   Text 锥内余债应再 −1（以 pq §2.1d 闭包矩阵为准）。
2. 落库即 **HIJ_STEP_1_p29 / HIJQAHA_p29 两件面转净**（无需另行处理）。
3. LA33/LocalConcl 消费 LA29：LA29 仅增 import + 证明体，无陈述变更；
   LA32/33 的重编由闸/编排侧覆盖。
4. 仍-open 的 5M2 相关外部件（非本文件）：pq 账本的 5T1 链记账行
   （`SCS_5M2_IMP_SCS_5T1` 依赖面）可标记收口。
