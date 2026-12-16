# DELIVERY — lane wsewpch-w6b (部分交付:件4 闭合,件1/2/3/5 未闭合)

- 基线: `1043a77eac90f8fbe3b316420775b757cd294dcc` (BASE_COMMIT.txt)
- 唯一改动文件: `lean/Kepler/Text/LocalAuto5.lean` (8199 → 8246 行)
- MD5: `02fc4130de15b9ebbf152b634c5eba85`  Kepler/Text/LocalAuto5.lean
- 工作区: /tmp/wsewpch-w6b/repo (隔离 clone,主仓未动,零 git 操作)
- 终验: 锁构建 `lock_build nice -n 19 lake build Kepler.Text.LocalAuto5`
  → **Build completed successfully (8708 jobs), 0 error**;LA5 olean 重建
  (`[8708/8708] Built Kepler.Text.LocalAuto5 (119s)`);
  LocalAuto5 sorry 警告恰 4 条 = :4149/:4889/:4906/:5048(行号因 +31 行插入平移)。

## 1. 逐件闭合清单

### 件 4 — `WHEN_A_B_POS_ARCV_STABLE` (新定理,插入于 LA5:5017 前)
- HOL 对照: trig2.hl:2665 `!a b (x:real^N) y. &0 < a /\ &0 < b ==>
  arcV (vec 0) x y = arcV (vec 0) (a % x) (b % y)` — 陈述逐字对应
  (ℝⁿ → V3,`%` → `•`)。docstring 注明 trig2.hl:2665。
- 证明 (~20 行): la5_arcV_scale2 路线(LA5:7923 同型)——`arcV 0 _ _` 在任一
  参数正缩放下不变(dot_smul_l/r + norm_smul + abs_of_pos + field_simp)。
- axioms (原文):
  'Kepler.Text.WHEN_A_B_POS_ARCV_STABLE' depends on axioms: [propext, Classical.choice, Quot.sound]

### 件 1/2/3/5 — 未闭合(探针未收敛,诚实交付精确缺口)
探针遗留物已存快照 `DEV_PROBE_p_int_core.lean`(~700 行,骨架 + 私件副本 +
case 分析约 80% 完成,余 12 处 tactic 级错误,均为已定位的机械修)。
各件原位 NEEDS 注记(纯注释新增)记录了完整施工图:

- **件 1 `INTERSECTION_LEMMA` (LA5:4149, HOL hl:2261)**: crossing 数据
  d1•(v-x)+d2•(w-x) = s•(u-x) (0<d1,d2, s<0);z-x = β•(v-x)+γ•(w-x)。
  情形树: β,γ 同号 → {v,w} 对,t=(β/(β+γ))v+(γ/(β+γ))w;β=0 → {u,v},
  t=(s/(s-d1))u+(-d1/(s-d1))v;γ=0 → {u,w} 对称;异号 → {u,w} (tu=βs/d1,
  tw=γ-βd2/d1) / {u,v} (tu=γs/d2, tw=β-γd1/d2)。全部为线性恒等式。
  可复用 kit: la5_affGt_extract(:2879)/la5_affLt_extract(:2958)/
  la5_seg_member(:2812)/la5_lineMap_reparam(:2985) — 均在 :4149 前可用。
  对 EIP 的额外 a∉aff{x,z}: 每对首元都自动离线(hinde 论证:¬Collinear 下
  v-x 不是 w-x 的倍数,collinear_triple_iff LA5:123)。
- **件 2 `EXISTS_INTERSECTION_PROPERPLY` (LA5:4878)**: 与件 1 共用同一核
  (hypotheses + hcol),结论第三分量 a∉aff{x,z} 在全部情形成立 —— 建议下一轮
  把件1/件2 合并为一个私有核引理(含 hcol → 首元离线的函数式出口)一次闭合。
- **件 3 `LOFA_V_SUBSET_AFF_HULL` (LA5:4895)**: 轨道归纳,每步消费件 2 +
  OZQVSFF (LA5:3772, 已真) + AFF2_ITR_CONV0_IMP_SAME_ENDS (LA5:4452) +
  IN_AFF_HULL_3 (LA5:4671);plane_p2 由 hcol 直接给。件 2 落地即机械。
- **件 5 `KCHMAMG` (LA5:5018)**: 装配图已写入原位 NEEDS —— (1) 内角 π 由
  OZQVSFF;(2) 平面部分 = 件 3 的归纳;(3) e := v cross (rhoNode1 FF v);
  (4) azim_cycle 部分由 FIRST_AZIM_CYCLE_EQ_RHO_NODE (LA5:2509) + KOMWBWC
  (LA5:3054) + LOOP_SET_DETER_FIRTS_ELMS (LA5:4998) + WHEN_A_B_POS_ARCV_STABLE
  (本轮件 4)。前置 #print axioms 复核:四个前置 FIRST_AZIM_CYCLE /
  AZIM_LAST_POINT / KOMWBWC / V_AZIM_SMALLEST_ELMS 均在 LA5 内已真
  (无 sorryAx,见 DEV_PROBE 前的侦察)。

## 2. LA5 sorry 前后计数
- 前: 4 处 (:4156 IL / :4886 EIP / :4900 LOFA / :5026 KCHMAMG)
- 后: 4 处 (行号平移为 :4149 / :4889 / :4906 / :5048 — 内容未动,仅因 +31 行插入平移)
- 净变化: 0(件 1/2/3/5 未闭合;件 4 为全新定理无 sorry)

## 3. 行数
- 新增 47 行,删除 0 行,修改 0 行(8199 → 8246)。
  构成: 件 4 定理块 31 行 + 两段 NEEDS 注记 16 行(纯注释)。

## 4. 冻结自检
- `diff 主仓 vs 交付本`: 0 删除 / 0 修改,仅 +47 新增行 ✓
- 陈述冻结: 4 个既有 sorry 定理的陈述文本一字未动 ✓
- 新增行禁词 `sorry|admit|native_decide`: grep 0 命中 ✓
  (NEEDS 注记中不含禁词;sorry 一词仅出现在既有行)

## 5. import 申报
- 零变动。LA5 头部 import 仍为 LocalAuto2 / LocalAuto3 / TopologyFan / Mathlib;
  未 import LA6 / LA9 / AzimBridge / LA7。

## 6. SF 提案
- 无。WHEN_A_B_POS_ARCV_STABLE 陈述与 HOL 逐字同义;四个未闭合件陈述与 HOL
  逐字同义(逐行核对),阻塞均在证明侧。

## 7. 给 W6c circular 支装配的接口说明
- 本轮交付 `WHEN_A_B_POS_ARCV_STABLE`(LA5:5018-5046,公理三件套)——W6c 的
  KCHMAMG 装配可径直消费:azim = arcV 分量在 `0 < a ∧ 0 < b` 下的缩放不变性
  即 HOL MESON 的 `Trigonometry2.WHEN_A_B_POS_ARCV_STABLE` 一步。
- KCHMAMG 其余前置均已真(OZQVSFF :3772 / KOMWBWC :3054 /
  FIRST_AZIM_CYCLE_EQ_RHO_NODE :2509 / LOOP_SET_DETER_FIRTS_ELMS :4998 /
  LOCAL_FAN_IN_FF_NOT_COLLINEAR :868 / LOCAL_FAN_ORBIT_MAP_V :1038)。
- 件 1(INTERSECTION_LEMMA)是整条 circular 支的唯一上游阻塞:闭合它 →
  件 2(加 hcol 即得)→ 件 3(轨道归纳,全部前件已真)→ 件 5(装配)。
  施工图见 §1 与原位 NEEDS;DEV_PROBE_p_int_core.lean 含 ~80% 成稿。

## 8. 构建与审计记录
- 终验: 锁构建 exit 0,"Build completed successfully (8708 jobs)",
  LocalAuto5 olean 重建 119s;0 error;LA5 sorry 警告恰 4 条(见 §2)。
- 探针: /tmp/wsewpch-w6b/repo/lean/ProbeLane.lean (不交付),exit 0,
  输出见 AXIOMS_AUDIT.log:
  - WHEN_A_B_POS_ARCV_STABLE: [propext, Classical.choice, Quot.sound] ✓
  - INTERSECTION_LEMMA / EXISTS_INTERSECTION_PROPERPLY / LOFA_V_SUBSET_AFF_HULL /
    KCHMAMG: 各含 sorryAx(未闭合,与 §2 一致)
