# wsewpch-w5b DELIVERY — BGMIFTE（LA7，polar_fan 对偶巨件）部分填证

- 基线 db3ae79f（BASE_COMMIT.txt）；工作区 /tmp/wsewpch-w5b/repo
- 唯一改动文件：`lean/Kepler/Text/LocalAuto7.lean`
- **LA7 tactic-sorry：24 → 22**（闭合 2 枚；BGMIFTE 本体保留，缺口见下）
- **新增 253 行 / 删除 2 行**（删除 = 被替换的 2 条 sorry 行，其余零删改；
  陈述冻结自检：diff 中被删行仅 2 条 bare sorry，所有 theorem/def 陈述行一字未动）
- **import 变更：无**（关键侦察结论：LA2:1488 与 LA7:1063 同名
  `LOCAL_FAN_ORBIT_MAP_EXPLICIT`，Lean 4 拒绝跨模块同名重声明，故 LA7 不能
  import 任何传递到达 LA2 的模块——AzimBridge/LA5/LA9 全部出局；见 §5）
- 禁词自检：新增行 0 处 sorry/admit/native_decide（含注释）
- 终验：`lake build Kepler.Text.LocalAuto7`（锁构建，结果见文末 BUILD 一节）

## 1. 闭合清单

| # | 定理 | 位置（改后行号） | 证法 |
|---|---|---|---|
| 1 | `LOCAL_FAN_NOT_EMPTY_FF` | LA7:1214 附近 | FF = orbitMap faceMap x ∋ x（mem_orbitMap_self）；W6a 预支 |
| 2 | `LOCAL_FAN_NOT_CARD_FF_GE_2` | LA7:1221 附近 | CARD dart1 = 2·CARD FF（Dih2k）+ face 无不动点（f_fan_no_fix）排除单元素 face |

## 2. 新增私件（全真证，全部 `private`，供 W6c 同文件消费）

**face kit**（W5bFace 段，插在 rho orbit 节前）：
`p7w2_coe_darts`（hypermapOfFan darts = dart1OfFan coe 传输）、
`p7w2_apply_faceMap`（faceMap d = fFanPair，AzimBridge 同款 unfold 技术）、
`p7w2_mem_dart1`。

**arc kit**（W5bKit 段，插在 polar fan 定义节前）：
- `p7w2_hvihvec`：**HVIHVEC（Hvihvec.hl:34）0 心移植** ——
  `dihV 0 u v w = arcV 0 (u×v) (u×w)`（u ≠ 0；退化支两侧同为 arccos 0，
  Lean arcV 总定义的 junk 恰好吻合，无需分情况）。这是 arc↔角对偶两 half
  的共同引擎。证明 = Lagrange 恒等式（Mathlib `cross_dot_cross`）+ 范数核
  （`p7w2_norm_id`）+ 投影点积核（`p7w2_num_id`）+ 域等式。
- `p7w2_half_polar_arc`：**BGMIFTE 结论 4（第一 arc half）逐点闭合**：
  `arcV 0 (v×a) (a×b) = π − interiorAngle1 0 FF a ∧ >0 ∧ <π`，前提为
  逐点形：轨道点 a=ρv、b=ρa（ha/hb）、IVS_RHO_IDD（h3）、非共线×2（h4/h5，
  LOCAL_FAN_CHARACTER_OF_RHO_NODE 第三合取的逐点形/fan6 型）、内角界
  （hia=BGMIFTE 前提实例、hpos=INTERIOR_ANGLE1_POS[LA5:5442] 逐点形）。
  链：azim_dihv_same（LuneVolume）→ hvihvec → arcV 对称/负元（π−）。
- 支撑：p7w2_arcV_comm、p7w2_arcV_neg、p7w2_cross3_anticomm、
  p7w2_cross3_zero_collinear、p7w2_dot_cross_cross、p7w2_coe_lin、
  p7w2_sub_dotF/p7w2_dot_subF、p7w2_num_id、p7w2_norm_id、
  p7w2_collinear_swap01、p7w2_coe_neg。

## 3. BGMIFTE 本体：保留待证 + 原位 NEEDS 注记（三缺口）

1. **结论 4**：已闭合（p7w2_half_polar_arc；结论 5 = 第二 arc half 需
   EGHNAVX 型严格性引擎 `0 < azim 0 v (ρv) w`（w ∉ {v,ρv}），其 HOL 证明
   依赖 orbit 单调计数（local_lemmas.hl:7170），未移植——为下一步最短路径）。
2. **结论 1/3**（ConvexLocalFan V' E' FF' + CARD V'=CARD V）：HOL
   polar_fan.hl:1217-2050，FAN_AFF_GT_CONDITION（polar_fan.hl:812，~210 行）
   + affGt 交内容 + local_fan/dih2k 装配，~600 行，未移植。
3. **结论 2**（Generic V' E'）：**外部锚阻塞** —— HOL 用 CIZMRRH
   （LA3:1881，未证，W3b 275 行）三分 + KCHMAMG（LA5:5018，未证）排除
   circular/lunar；二者落地前不可能闭合。

## 4. axioms 审计（ProbeLane）

- `#print axioms Kepler.Text.BGMIFTE` → 含 `sorryAx`（BGMIFTE 本体待证，
  非上游传染；上游新增/闭合件全部干净）。
- 已闭合公开件：`#print axioms Kepler.Text.LOCAL_FAN_NOT_EMPTY_FF` /
  `Kepler.Text.LOCAL_FAN_NOT_CARD_FF_GE_2` = 恰 `[propext, Classical.choice, Quot.sound]`
  （实测输出见文末 BUILD 一节）。

## 5. SF 提案（两枚，均不在本 lane 可写范围内，交编排者/提案官）

**SF-1（LA1 `Generic` 移植误差，B 级）**
- HOL localization.hl:103 `generic V E <=> … aff_ge {vec 0} {v,w} ∩ aff_lt {vec 0} {u} = {}`
- LA1 LocalAuto1.lean:121 `Generic` 写成了 `affGt {0} {v,w} ∩ affLt {0} {u} = ∅`
- LA2 `generic_p2`（affGe）才是忠实移植。affGt ⊊ affGe ⇒ LA1 Generic 严格弱于
  HOL，消费 LA1 Generic 的一切定理前提偏弱。修复 = LA1:121 陈述 affGt→affGe
  （陈述变更，需闸门豁免）+ 消费点核查（LA1 Circular 用 affGt 与 HOL circular
  一致，勿连带改动）。
- **连带**：LA2 `circular_p2`（LocalAuto2.lean:273）用了 affGe，而 HOL circular
  （localization.hl:107）用 aff_gt ⇒ circular_p2 与 generic_p2 不再互为否定，
  LA2 侧疑似同病（镜像误差），一并核查。

**SF-2（LA1 `LocalFan` 弱编码 ⇒ foundation 桩疑似假，A 级待反例机器验证）**
- HOL local_fan 的 hypermap darts = darts_of_hyp（含孤立点 self-pairs），
  可证「每个顶点在边上」；LA1 `LocalFan` 用 `hypermapOfFan`（darts =
  dart1OfFan，只含真 dart），不排除 V \ ⋃₀E 的孤立顶点。
- 孤立顶点 v0 上 `rhoNode1 FF v0 = ε(junk)` 完全不受 fan 结构约束：
  在交换模型中可使两孤立点的 junk 相同 ⇒ **RHO_NODE1_INJECTIVE（LA7:1046）
  疑似假**；同理 IVS_RHO_NODE1_IN_V、LOCAL_FAN_ITER_IVS_RHO_NODE_IN_V、
  ITER_IVS_RHO_IDD、ITER_RHO_IVS_IDD、LOFA_IMP_ITER_IVS_RHO_NODE_ID、
  GENERIC_LOCAL_FAN_AZIM_POS、LOCAL_FAN_ORBIT_MAP_EXPLICIT(_IVS)（LA7
  :1046-1121 整块）以及 BGMIFTE 的 ConvexLocalFan V' 结论（junk 顶点使极扇
  fan6 失败）疑似假。
- 修复提案：给上述 foundation 桩与 BGMIFTE 追加前提
  `hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E`（无孤立顶点）；或先证
  「ConvexLocalFan + hia ⇒ 无孤立顶点」（V ⊆ 每个 wedgeInFanGe，闭扇环
  相交 = ∅ 的论证，~100 行独立几何件）。在 SF 裁决前，本 lane 不动这些冻结
  陈述，全部维持原状。
- 本 lane 交付的 p7w2_half_polar_arc 采用逐点前提，天然免疫此问题。

## 6. 给 W6c generic 支装配的接口说明

- **第一 arc half 现成**：`p7w2_half_polar_arc`（私件，W6c 在 LA7 同文件
  直接消费）。装配 = 对每个 v ∈ V 供 5 件逐点 foundation：
  (i) a := ρv、b := ρa 的轨道点与 (ii) IVS_RHO_IDD 逐点形
  `ivsRhoNode1 FF (rhoNode1 FF v) = v`（LA5 有 localFan_p2 版
  IVS_RHO_IDD；LA1 LocalFan 版待 SF-2 裁决后经无孤立前提桥接）；
  (iii) 非共线 = LOCAL_FAN_CHARACTER_OF_RHO_NODE 第三合取（fan6 型）；
  (iv) INTERIOR_ANGLE1_POS；(v) BGMIFTE 前提 hia。
- **第二 arc half**（结论 5）最短路径 = 先补 EGHNAVX 严格性引擎
  （IN_V_IMP_AZIM_LESS_PI[LA9:808 已真，convexLocalFan_p2 世界] + orbit
  单调计数 EGHNAVX[local_lemmas.hl:7170]），再复用本 kit：
  极扇 sin 正性 → t1·t2 > 0 符号分析 → hvihvec。
- **结论 1/3**：FAN_AFF_GT_CONDITION 移植波（独立工位，~300 行）+
  polar local_fan/dih2k 装配（需 LA5 式 orbit engine 在 LA1 世界的重写，
  或经 SF-2 裁决后以 `localFan_p2.of_LocalFan_noIso`（AzimBridge:953 已真）
  桥接消费 LA5 现成 foundation）。
- **结论 2**：等 CIZMRRH（W3b）+ KCHMAMG 落地，机械装配。

## 7. 构建与审计实录（BUILD）

- `lake env lean Kepler/Text/LocalAuto7.lean`：0 error（多轮）。
- 锁构建 `lake build Kepler.Text.LocalAuto7`：见文末（自然退出 0 error）。
- `#print axioms` 实测：见文末。

## 8. 给下一波的地图信息

- **LA7 import 死角**：LA7 不能 import 任何闭包含 LA2 的模块（同名
  LOCAL_FAN_ORBIT_MAP_EXPLICIT，:1063 冻结名）。此约束同时排除
  AzimBridge/LA3/LA4/LA5/LA9。除非 SF 改名 LA7:1063（任务明令不改），LA7
  的 LocalFan-world foundation 只能：同文件闭合（本波两枚即此路线）或经
  SF-2 裁决换编码。
- **arcV/dihV 工具箱现状**：LuneVolume 的 arcV/dihV/azim_dihv_same/compl
  已覆盖 Azim 工具；本波补齐 HVIHVEC 后，polar_fan.hl 前段（:1-560）的
  三角 kit 在 LA7 已齐。
- **W4 物料现状**：LA5 内 RHO_NODE1_MONO_WITH_AZIM（:6163）、
  ITER_CARD_MINUS1_EQ_IVS_RN1（:8026）、FIRST_EQ0_LAST_LT_PI（:8027）
  已真 —— W4 的 HALP_CIRCLE/HKIRPEP 与 EGHNAVX 的原料比侦察预估的更齐。
- **junk-ε 审计方法论**：凡「ε(junk) 进几何构造」的 Lean 移植，先问一句
  「HOL 同款引理是否从 local_fan 免费拿到 vertex-on-edge」——LA1 编码
  拿不到，这就是 SF-2 的全部内容。

---

## 实测记录（终验，2026-10-26）

**锁构建**（/tmp/wsewpch-w5b/repo/lean，kepler_build_lock 排队后执行，
对最终字节版；自然退出）：

```
Build completed successfully (8709 jobs).
BUILD_EXIT=0
```

（LocalAuto7.lean 自身 0 error；日志中 `declaration uses 'sorry'` 警告 24 条
= 22 条 LA7 存量 tactic sorry + 2 条依赖文件存量，均为正常待证警示。）

**#print axioms 实测**（ProbeLane.lean，lake env lean）：

```
'Kepler.Text.BGMIFTE' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.LOCAL_FAN_NOT_EMPTY_FF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LOCAL_FAN_NOT_CARD_FF_GE_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

BGMIFTE 的 sorryAx 来自**本体待证部分（本 lane NEEDS 注记的三缺口）**，
非上游传染——本 lane 全部新增/闭合件以两枚公开闭合件的标准三为证。

MD5SUMS（LocalAuto7.lean 最终版）见同目录 MD5SUMS。
