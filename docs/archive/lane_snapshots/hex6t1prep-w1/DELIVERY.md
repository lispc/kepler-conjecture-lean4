# DELIVERY — hex6t1prep-w1（6T1 装配前置三件：side-case 两件真证 + 第四耳半件 + 精确缺箱判词）

车道：`hex6t1prep-w1`（lean 车道）。基线 HEAD：**`6f4d4492`**（2026-11-14；
LA22 末笔 `6f4d4492` hex51-w1 桥）。工单：Text 7 #2 的 6T1 装配前置——
`ht4nn` + side-case 两件（`DIH_IMP_EULER_A_POS_p22` / `EAR_SOL_NN_p22`）。

## 0. 判词

**PARTIAL-BIGWIN（两件 side-case 全绿 + 第四耳 δ≥200 半件落地 +
ht4nn 箱型缺箱判词精确化）**。

- **真证 4 件**（LA22，+359/−12 = 净 +347 行，预算 ≤350 内；零陈述改动、
  零新 sorry；删除面 = 恰 3 个被真证声明的 stub/sorry 体）：
  1. `euler_p_eulerA_x_p22`（LA22:213）——连带把两个 `:= sorry` 的
     **opaque stub 真身化**（`eulerP_p22`/`eulerAX_p22`，LA22:161/168，
     字面应用 `ea4_eulerP`/`ea1_eulerAX`，HOL sphere.hl:394/831 逐字）。
     这一步是 side-case 两件探针洁净的**前置**（陈述含 `eulerAX_p22`，
     不真身化则任何证明都带 sorryAx）。
  2. `DIH_IMP_EULER_A_POS_p22`（LA22:287，原 :213 sorry）
  3. `EAR_SOL_NN_p22`（LA22:2801，原 :2579 sorry）
  4. `ht4nn_ge200`（LA22:3142，新引理，第四耳 `200 ≤ delta_y` 半支）
- **BLOCKED（精确判词，非止损偷懒）**：桥接口要求的**箱型 `ht4nn`**
  （box-only `0 ≤ taum`，箱 `[2,2.52]³×{2}×[3.01,3.915]×{2}`）——
  数值上**为真**（全箱粗扫 10,648 点 min ≈ 1.072，局部细化 min ≈ 1.067，
  在 δ<0 角点取得），但 **registry 109 条无覆盖、HOL 引理套件也无**，
  缺的正是 HOL 由 REAL_ARITH alien 约定（realarith.ml:460-466）免费
  供应的那条。详见 §4 缺箱报告。
- LA22 sorry-decl **54 = 59 − 5**（删除面恰 = 本波真证的 3 条 sorry 定理 +
  2 个 `:= sorry` stub def；本波零新增 sorry；
  `COPLANAR_IMP_DIH_PI_p22` 等存量 sorry 未动）。

## 1. 本波改动

`lean/Kepler/Text/LocalAuto22.lean` 单文件：

| 声明 | 行 | 内容 |
|---|---|---|
| `import Kepler.Text.EulerAssembly` | :113 | 新进口（环检干净，见 §3） |
| `eulerP_p22` | :161 | stub `:= sorry` → `:= ea4_eulerP v0 v1 v2 v3`（真身化） |
| `eulerAX_p22` | :168 | stub `:= sorry` → `:= ea1_eulerAX x1..x6`（真身化） |
| `euler_p_eulerA_x_p22` | :213 | sorry → `exact ea4_euler_p_eulerAX v0 v1 v2 v3`（defeq 直通） |
| `hex6t1_deltaY_cycle` | :235 | 私件：deltaY 的 (1 2 3)(4 5 6) 顶点轮换（Cayley–Menger `ring` 恒等式，emptykit 家族同款） |
| `hex6t1_eulerAX_cycle` | :242 | 私件：eulerAX 同款轮换（sqrt 原子交换，`ring`） |
| `hex6t1_dihV_eq_pi` | :253 | 私件：`COPLANAR_IMP_DIH_PI` 的免共面特例——δ=0 ∧ δ4<0 ⇒ dihV=π（DIHV_EQ_DIH_Y_4PT + atn2 塌缩；**不需要共面假设**，解析式已决） |
| `DIH_IMP_EULER_A_POS_p22` | :287 | HOL OCBICBY.hl:113-190 双情形全译 |
| `hex6t1_dihY_eq_pi` | :2782 | 私件：`EAR_DIH1_DELTA_0` 的免 LP 特例——δ=0 ∧ δ4<0 ⇒ dihY=π |
| `EAR_SOL_NN_p22` | :2801 | HOL OCBICBY.hl:2719-2761 双情形全译 |
| `ht4nn_ge200` | :3142 | 第四耳 δ≥200 半支（registry 6762190381 假设级消费） |

## 2. 逐件路线

### 2.1 DIH_IMP_EULER_A_POS_p22（HOL :113-190；+~135 行）

- **δ>0 支**：`ea4_euler_triangle`（EULER_TRIANGLE，EulerAssembly:405）
  给 `α1+α2+α3−π = π − 2·atn2(√δ, 2·eulerP)`；hsum 推出
  `atn2(√δ, 2·eulerP) > 0`；`ea1_atn2_pos`（ATN2_POS，EulerAtn2Kit:162）
  杀出 `0 < 2·eulerP`；`euler_p_eulerA_x_p22` 换写成目标。
  `pow_two` 在 ascription 处做 ^2↔· 桥（ℝ 数词 defeq 雷区）。
- **δ=0 支**：`DELTA_Y_POS_4POINTS`（LA38:1390）+ `le_antisymm` 出 δ=0；
  `by_contra`（`push_neg`）设 `eulerA ≤ 0`；registry **7439076204** ×3
  （主槽 + (v0,v2,v3,v1) + (v0,v3,v1,v2) 两个轮换槽，盒由 hy1..hy6 +
  `dist_comm` 直给），每处析取第二支经 `hex6t1_eulerAX_cycle` 轮换
  回主槽与 `eulerA ≤ 0` 矛盾（`absurd h2 (not_lt.mpr hcon')`），
  第一支 `δ4<0` 喂 `hex6t1_dihV_eq_pi` 出三个 `dihV=π`，
  与 `hsum < 2π` 矛盾（`linarith [Real.pi_pos]`）。
  槽间 δ 传输：`hex6t1_deltaY_cycle`（+`dist_comm` 重写）。

### 2.2 EAR_SOL_NN_p22（HOL :2719-2761；+~115 行）

- **δ=0 支**（HOL 走 `EAR_DIH1_DELTA_0`——LA38 该件是 sorry 桩）：
  本车道私证 `hex6t1_dihY_eq_pi`：registry **8346775862**（同形槽位，
  δ>200 支被 δ=0 杀）给 `δ4<0`；`atn2` 第一参数塌缩为 0；
  `ea1_atn2_breakdown` 分支 2 求值 `atn2 0 (正) = π/2` ⇒ dih1=π；
  `solY = dih1+dih2+dih3−π = dih2+dih3`；dih2/dih3 非负走
  `DIH_Y_NN`（LA38:357），其 δ 副条件经 `hex6t1_deltaY_cycle` 轮换回
  δ=0。
- **δ>0 支**（HOL 走 `sol_x_nn`——LA38 该件 sorry，根因 `solXP38`
  桩）：改走 **EulerAssembly 的已证锚**：
  `solY y = solX (y²)`（`:rfl`，ICD:389 样板）+
  `ea4_sol_x_sol_euler_x`（EA:539，`sol_x_sol_euler_x` 六前提版）
  展开成 `2·atn2(2·eulerA, √δ)`；eulerA>0 由 registry **4821120729**
  （盒逐字匹配：y4∈[3.01,3.915], y5=y6=2）；`0<x1`/`δ>0` 直给；
  三处 `upsX>0` 用 Heron 因子化
  `4ab−(a+b−c)² = (…)(…)`（纯 `ring` 恒等式 + `mul_pos` + `linarith`）。
  ⚠️ 本支**不经过 LA38 的 `sol_x_nn`/`solXP38` 桩**，零 sorryAx。

### 2.3 ht4nn_ge200（新；+~45 行）

- 目标形与桥接口同槽序（对角在第 5 槽），附加 `hd2 : 200 ≤ deltaY …`。
- `taum_sym2.1`（(1 2)(4 5) 对换）把目标搬到 6762190381 的对角第 4 槽
  形；`emptykit_delta_swap12`（LA22 emptykit-3 已有私件，(1 2)(4 5)）
  把 hd2 同步搬过去；registry **6762190381** 假设级消费；
  析取第一支与 hd2 矛盾，第二支 `taum > 0` 收口。

## 3. 验证（原始输出见 logs/）

- 直编 `lake env lean /tmp/hex6t1prep-w1/work/LocalAuto22.lean`（主仓
  .lake 池）：**RC=0，error 0**（终审 logs/compile_final.out；87 s，
  peak RSS 133 MB。首轮 compile1.out 为 26-error 中间档，留档对照）。
- 拼接探针（probe.lean = 成品 + 尾 `open Kepler.Text` + 4 行
  `#print axioms`，主文件尾零 `#print`）：**RC=0**，原文
  （logs/probe_final.out）：
  ```
  'Kepler.Text.euler_p_eulerA_x_p22' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.DIH_IMP_EULER_A_POS_p22' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.EAR_SOL_NN_p22' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.ht4nn_ge200' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  四件均**恰标准三、零 sorryAx**（registry 假设级消费的 NEEDS-DB 是
  编排层债非证题障碍，hex51-w2 §5.5 先例）。存量 sorry-decl 54 = 59 − 5
  （删除面恰为本波真证的 3 定理 + 2 stub def，终审
  logs/compile_final.out 计数）。
- 环检：`EulerAssembly` 闭包（SphereKit/IneqClosureDefs/EulerAtn2Kit/
  EulerSimplexGeom/EulerDerivCore/Geom.LuneVolume +PA2/PA5）对
  LocalAuto22 及 9 个 LA22-importer 逐一 grep，零命中（HEAD 6f4d4492）。
- 雷区 1/5 注释深度：插区 `/-` 与 `-/` 逐块配平，注释体内零字面 `-/`。
- 主仓 tracked 零改动；不 commit/push。

## 4. ht4nn 箱型缺箱报告（BLOCKED 精确边界）

**缺的那条 DB 箱**（HOL 由 alien 约定免费、Lean 无对应物）：

```
∀ y1 y2 y3 y5 : ℝ,
  2 ≤ y1 ≤ 2.52 → 2 ≤ y2 ≤ 2.52 → 2 ≤ y3 ≤ 2.52 →
  3.01 ≤ y5 ≤ 3.915 →
  0 ≤ taum y1 y2 y3 2 y5 2
```

- **数值为真**：网格扫描（步长 ~0.023/0.041，10,648 点，Lean 语义
  √负数=0）全箱 min `taum ≈ 1.072`，局部细化 min ≈ 1.067，
  均在 δ<0 角点附近；δ≥0 子箱 min ≈ 1.267。证据 logs/taum_min2.out
  （含扫描脚本 taum_min2.py / taum_refine.py）。
- **registry 无覆盖**（109 条逐一核对）：槽形 orbit {(2,diag,2),
  (diag,2,2), (2,2,diag)} × S3（legs）下，同形 id 只有
  `6762190381`（析取）、`8346775862`（析取）、`8631418063`（deltaX4 正）、
  `5202826650 a`（tauResidualX 析取）、`6459846571`（析取）；
  **无任何 taum 下界 id 匹配**。`OMKYNLT 3336871894`（全 2 腿三角形
  非负）槽形为 {2}³，装不下对角。
- **HOL 引理套件无**：`OWZLKVY0` = δ≥200 版（= 本车道
  `ht4nn_ge200`）；`OWZLKVY1` 只给 `-sol0 ≤ taum`；`OWZLKVY2` 只管
  y1=2h0 边。HOL `empty_6T1` 主支（OCBICBY.hl:3091-3095）对该耳
  只有 `FIRST_X_ASSUM MP_TAC; REWRITE[DIST_SYM; taum_sym2]; REAL_ARITH`
  —— alien 原子 `t4 ≥ 0` 由约定供应，全 HOL 树无任何引理证明它。
- **不可硬凑的理由**：`nlinarith` 够不到 arctan 原子（dih_y 内含
  `atn2`）；`native_decide`/`sorry` 禁新增（§2）；证书农场挂起（§4）。
- **建议**：编排层 LP 补一条上列不等式（realizability-free 单箱，
  一次 LP 验证即可覆盖 δ<200 与 δ<0 全部角点），经 SF 通道登记为
  新 registry id 后，箱型 `ht4nn` = `by_cases 200 ≤ deltaY` 两半拼合
  （δ≥200 半支本车道已交付），`empty_6T1_p22` 主支即通。
  在此之前 6T1 装配主支阻塞于此一条。

## 5. 余量件账目（工单 item 4）

- `euler_p_eulerA_x_p22`（LA22:195 区）：**已真证**（§1 表）。
- hex51-w1 清单的「3×deltaY 严格正值性」（`Tame_lemmas.delta_y_pos`
  严格孪生）：**勘误——不需要新私件**。塔结论 side 析取形为
  `deltaY … < 0`（hex51-w1 §4.1 骨架原文「δ135<0 ∨ δ126<0 ∨
  δ234<0 ∨ eulerA<0」，严格小于），LA38 已证的非严格
  `DELTA_Y_POS_4POINTS`（`0 ≤ deltaY …`）经 `linarith` 即可杀灭三支；
  HOL 走严格版只是其 `delta_y_pos` 恰为严格形，非逻辑必需。

## 6. 雷区备忘（本车道实烧）

1. `have h : X ≤ 0` 不是函数：`h h2` 报 "Function expected"；用
   `absurd h2 (not_lt.mpr h)`。
2. 顶点轮换传输 δ 后槽位是 `dist v1 v3` 形，喂下游（registry 实例/
   私件）前按需 `rw [dist_comm (v1:V3) v3, …] at h` 对齐（两次循环
   的槽 5/6 是 d23/d13，别凭印象写 d32/d31）。
3. 轮换槽的 eulerA 传输：`hex6t1_eulerAX_cycle` 一次循环即可达主序
   的槽是 (v0,v3,v1,v2)（两次会过冲回非主序）；写完对一遍六槽。
4. `lt_of_le_of_ne hd (fun h => hd0 h.symm)`：`lt_of_le_of_ne` 的 ne
   参数是 `0 ≠ δ`（不是 `δ ≠ 0`）。
5. `simp [Set.insert_comm]` 对 `{a,b,c}={a,c,b}` 型集合等式只能归到
   Or 层，AC 收尾要 `or_comm/or_left_comm/or_assoc` 三件套。
6. 收口 `linarith` 需要 `π > 0` 事实：显式 `[Real.pi_pos]`。
7. DIH_Y_NN 的 `0 < y1` 前提在变量槽上是 `linarith`（norm_num 不吃
   上下文里的 `2 ≤ y1`）。
8. `2.52` vs `2 * h0`、`2.0` vs `2` 数词桥照旧显式
   （`norm_num [h0]` + rw，不赌 defeq）。

## 7. 产物清单

- `patch.diff`（LA22 +359/−12，净 +347；基线 `6f4d4492`；
  `git apply --check -p1` **PASS** @ 主仓根，logs/patch_check.out）
- `LocalAuto22.lean`（成品）、`probe.lean`（拼接探针）、
  `b/LocalAuto22.lean.orig`（起点副本）
- `logs/`（compile_final.out 终审 RC=0 档、compile1/2.out 中间档、
  probe_final.out 终审探针原文、probe1.out、taum_min2.out + 三个扫描
  脚本、patch_check.out）
- 工作区 `/tmp/hex6t1prep-w1/`
