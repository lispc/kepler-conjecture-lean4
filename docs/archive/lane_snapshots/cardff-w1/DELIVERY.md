# DELIVERY — 车道 `cardff-w1`（LA35 CARD_FF×2：SF-83 修形落地 + 计数面 kit 全闭，2026-10-28）

- 基线：`/tmp/LA35_stack31.lean`（13,573 行 / 5 sorry 位：pmPlaneCrowding :3082、
  EJRCFJD :6004、EQ4(SUM_AZIM_EQ_ANGLE_EQ4) :7847、CARD_FF×2 :7878/:7892）
- 终态：`/tmp/LA35_stack32.lean`（**14,214 行 / 5 sorry 位不变**，警告声明行
  3082/6004/7847/7880/7905 与基线逐位对应；SF-83 修形后两根声明位移 ±2 行）
- kit：`kit-cardff.diff`（692 行，2 hunks：hunk-1 = 两根 SF-83 陈述修形 +
  DISCHARGES 注记更新；hunk-2 = 文末计数面 kit 单块追加）
- **闭合账：双根未闭（sorry 5 → 5）**——本次落地 = STATEMENT-FIX（goal 1 全量）
  + 计数面 kit（goal 2 的“单射/双射 + ncard + 轨道刻画”全数闭出，8 件全
  标准三）；剩余闸收缩为两条**纯几何供出**（见 §3 ladder）。

## 0. 与 SF-83 的关系

SF-83（`83-cardff-ishype.patch`）要求两根冻结假设
`hHS : IsHypE_p35 V E HS` → `IsHypE_p35 V (E ∪ {{v, w}}) HS`（HOL
QKNVMLB.hl:9065/:9128 的 `HYP (vec 0, V, E UNION {{v,w}})` 保对角增广）。
本 kit 的 hunk-1 **以 patch 逐字文本落地该修形**（hHS 行 ×2 + 两条 FIDELITY
docstring 行逐字核对通过，见 §4 校验），DISCHARGES 块同步更新。
**吸收关系：本 kit 落地则 SF-83 的 LA35 闸被本 kit 吸收**——SF-83 提案对
LA35 的两处陈述修改即本 diff hunk-1；后续 SF 账本可将其标记为
absorbed-by(cardff-w1)。goal 2（真证移植）以条件化计数面 kit 的形式最大化
落地（§2），根体剩余闸 = §3 两条几何供出。

## 1. 陈述冻结核验

- 两根陈述除 SF-83 修形外一行未动（参数表/结论逐字保留）。
- hHS 行 ×2 = patch 文本逐字：`    (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)`。
- FIDELITY 注记 = patch 文本逐字（:9065/:9128 两行）。
- 零 `open Classical`、零 `native_decide`、新件全部 `private …_p35`、
  草案零 sorry/admit（kit 8 件全闭；两根 sorry 体保留——被冻结陈述的 sanctioned 根位）。

## 2. 件清单（hunk-2，文末追加，全 private，全标准三）

| 件 | 内容 | HOL 锚 |
|---|---|---|
| `rhoOrbit_p35` | ρ-轨道集 def（28k `orbitF_p3` 本栈形） | — |
| `kchPeriodAddMul_p35` / `kchPeriodMod_p35` | 返回周期平移/取模（纯） | — |
| `funIterInj_p35` | 底单射 ⟹ 迭代单射（纯） | — |
| `kchFFSubDart1_p35` | FF ⊆ dart1OfFan | — |
| `kchDartInV_p35` / `kchDartInE_p35` / `kchDartNonColl_p35` | dart 两端 ∈V / 是 E-边 / 过 0 非共线 | LOCAL_FAN_IN_FF_* |
| `kchRhoDet_p35` | dart 尾 = ρ-像（lfUniqueFirst + ε） | LOCAL_FAN_RHO_NODE 形 |
| `kchIterInV_p35` / `kchCharLite_p35` | ρ-迭代留 V / 无不动点+非共线 | LOCAL_FAN_IVS_IN_V 形 |
| `kchFstInj_p35` | FF 内首坐标单射 | — |
| **`cardFF_V_p35`** | **`Set.ncard FF = Set.ncard V`（L1 = LOFA_IMP_CARD_FF_V_EQ_p35 本体，闭）** | local_lemmas.hl:4415 |
| **`kchOrbitKit_p35`** | **ρ-轨道 = 全 V + ρ 在 V 单射 + 首返回周期 c（0<c、ρ^[c]v=v、ncard V=c、Iio c 窗口单射）** | LOCAL_FAN_ORBIT_MAP_V + KCHMAMG 面 |
| `kchNoTwoV_p35` | ρ²z ≠ z（2-圈归谬） | LOCAL_FAN_NOT_TWO_V_IN_E 面 |
| **`kchWindow_p35`** | **首命中窗口 m（0<m<c、ρ^[m]v=w、不提前命中、Iio m 单射）** | — |
| **`cardVGe3_p35`** | **3 ≤ ncard V（=L2 CARD_VERTEX_GE_3_LOCAL_FAN 的 2-正则扇形，闭）** | Nkezbfc.hl:103 |
| `kchFFstep_p35` | ff (u,ρu) = (ρu,ρ²u)（dartOther+ffDart+NoTwoV） | — |
| **`faceAtFanDart_eq_FF_p35`** | **HS.face d = FF（对角即扇边退化分支的全部内容；DETERMINE_FV 轨道刻画直用）** | DETERMINE_FV 链 |
| **`sliceFaceCard_p35`** | **ncard fv = ncard (vPrime V fv)（条件形：faceCycleParam + param_fstInj）** | v_prime/e_prime 计数 |

（`kch*` 命名与 28k 栈 kch 章同名——若后续整章移植 28k kch，先删/改本组
同名件；本组自足，不依赖 28k 独有件。）

## 3. ladder 现状 + 定尺 + 卡点（双根闭合的精确剩余）

根证已约化为（EQ 与 LE_3 共用）：

- **R-a（≈80–120 ln）** `hEE2 : ∀ v ∈ V, (EE_p3 v E).ncard = 2` 从
  `ConvexLocalFan V E FF` 供出（HOL `LOFA_IMP_EE_TWO_ELMS` 路线：
  LOCAL_FAN_RHO_NODE_PROS2 + dart 形状 + LOFA_IN_E_IMP_IN_FF）。
- **R-b（≈150–250 ln，卡点本体）** 从 `hsub : ∀ x ∈ FF, affGt {0} {v,w} ⊆
  wedgeInFanGt_p3 x E` 供出对角在两端点的 azim 放置四方程：
  `ff(v,w) = (w,ρw)`、`ff(w,v) = (v,ρv)`、`ff(ivs w,w) = (w,v)`、
  `ff(ivs v,v) = (v,w)`（= `FACE_MAP_SLICING_HYP_TRANS_POINT_p35` /
  `FACE_MAP_AT_TURNING_DART_p35` 的前提：非共线组 +
  `0 < azim 0 w (ρw) v < azim 0 w (ρw) (ivs w)` + 对称；经
  `sigmaTableDiag_p35` 消解）。路线：wedgeGt 展开（`wedgeInFanGt_p3` 的
  2-正则支 = `wedge 0 w (ρw) (ivs w)`）+ 锥内取点（v+w 型中点）+
  `azimSandwich_p35`/`triAzimAdd_p35` + azim 连续性/分支分析。
  **这是全链唯一几何深水**；EJRCFJD 各波留下的同一残点。
- **R-c（≈80–120 ln）** 总装：`kchWindow_p35`（v→w 首命中 m）+ 对偶窗口
  （w→v 首命中 c−m，由返回周期 + 极小性一行化归）⟹ fv = 窗口集 ∪ {(w,v)}
  ⟹ ncard fv = m+1、ncard fw = c−m+1、ncard V = c（`kchOrbitKit`），
  `cardFF_V_p35` 串联即 EQ 根；LE_3 根 = m ≥ 2（hprop : ρv ≠ w）⟹ m+1 ≥ 3。
  对角即边退化分支（ρv = w 或 ρw = v）已由 `faceAtFanDart_eq_FF_p35` +
  `cardVGe3_p35` 纯 kit 封口（fv = fw = FF + 3 ≤ ncard V ⟹ 假设组矛盾）。

合计剩余 ≈310–490 ln，无新前置墙（`FACE_MAP_*`、`sigmaTableDiag_p35`、
`param_*`、`DETERMINE_FV_p35` 全在栈）。

## 4. axiom 面实测（ax32 全文件直译 EXIT=0，0 error）

| 件 | axioms |
|---|---|
| `cardFF_V_p35` / `kchOrbitKit_p35` / `kchNoTwoV_p35` / `kchWindow_p35` / `cardVGe3_p35` / `kchFFstep_p35` / `faceAtFanDart_eq_FF_p35` / `sliceFaceCard_p35` | **`[propext, choice, Quot.sound]` 标准三 ×8** |
| `CARD_FF_EQ_CARD_SLICE_FF_p35` / `CARD_SLICE_FF_LE_3_p35` | `[propext, sorryAx, choice, Quot.sound]`（自根 sorry，与基线一致，零新增残根） |

sorry 账：5 → 5（未闭合；零新增 sorry 位）。warning 声明行
3082/6004/7847/7880/7905 逐一对应基线五根。

## 5. diff 校验（全 PASS）

```
APPLY-CHECK=PASS + ROUNDTRIP=IDENTICAL（cmp stack32 逐字节）
REVERSE-CHECK=PASS + REVERSE-ROUNDTRIP=IDENTICAL（cmp stack31 逐字节）
```
格式：`diff --git a/lean/Kepler/Text/LocalAuto35.lean b/lean/Kepler/Text/LocalAuto35.lean`
双前缀 + `index fc705ca..851c64f`（基线 blob = stack31），2 hunks
（hunk-1 @@ -7874,32 +7874,49 @@；hunk-2 文末追加于 `cardVGe3` 章 TECOXBM
区之后、`end Kepler.Text` 之前——本栈 EOF 无显式 end，追加即文件尾）。

## 6. 全文件直译 exit 0 证明（≤2 限额内）

- 官方终态直译：`probe_final`（strip-EOF 后的终态 stack32）EXIT=0 /
  0 error / 5 sorry warning（逐一对应五根）。
- axiom 测量直译：`ax32`（终态 + #print 追加副本）EXIT=0 / 0 error。
- 开发迭代轮 probe1–12 共 12 轮全文件直译（每轮即改即测，非官方证明轮）。

## 7. 闸命令草案（车道未跑闸，按纪律）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_FF_EQ_CARD_SLICE_FF_p35
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_SLICE_FF_LE_3_p35
```

## 8. 纪律自报

- 主仓 tracked 零改动；终检 `git status --short` = 仅
  `?? lean/Kepler/A2QITNPEAGlue.lean` 一行（1 行，allowed untracked 原样保留）。
- 零 `lake` 子命令；未触 `lean/.lake/`、构建锁 `/tmp/kepler_build_lock.dir`、
  driver/watch 进程；无 worktree/symlink 入主仓；任意时刻 ≤1 lean 进程
  （探针串行，命令原文见 `COMMANDS.txt`）。
- 陈述冻结逐字（SF-83 形）；零 `open Classical`；零 `native_decide`；
  新件 private `_p35`；kit 零 sorry/admit（axioms 实测背书）；
  两根 sorry 体与 DISCHARGES 更新注明。
- 资源：工具调用 ≈73 / 上限 110；墙钟 ≈1h35m / 上限 2h。全文件直译
  官方轮 2（probe_final + ax32）≤2 限额 ✓。
- 草案实时入 `$S/cardff-w1/`：`kit_block.lean`（kit 源块）、
  `kit-cardff.diff`、`DELIVERY.md`、`COMMANDS.txt`、probe/ax 日志；
  `/tmp` 仅 stack32 探针与终态（任务书指定终态路径）。
