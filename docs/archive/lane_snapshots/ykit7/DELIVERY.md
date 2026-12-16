# Lane AG 交付 — y-kit checkpoint 2 残差专项（σ′ 一致 + LOCALIZE_PRESERVE_FACE）2026-10-23

## 0. 拆解（纸上定案，先于施工）

**残差重定性（本轮最重要产出）**：§9h.1 NEEDS 把 ②（σ′ 一致）归约为
|N′(w)| = 2 ⟸ 面圈顶点两两相异（simple_hypermap = SRPRNPL + fan_hypermaps_iso）。
实测勘误两条：

1. **simple_hypermap 路线不必走**。HOL 的 LOCALIZE_PRESERVE_FACE（LVDUCXU.hl:460）
   本身不消费 simple_hypermap；其前件 IN_FF_FACE_MAP_IDE（LVDUCXU.hl:191-459，~270 行）
   的核心是纯局部论证：d = (a,c) ∈ f 时 H.faceMap d = (c,t) ∈ f（轨道闭包）把
   t := σ_c⁻¹ a **压进受限邻集**（经 (c,t) ∈ f ⟹ {c,t} ∈ ePrime），随后两嵌套邻集上
   的 azim-极小性互夹 + 角唯一性直接给 σ′_c t = σ_c t。**零单圈性假设、零
   |N′(w)| = 2 假设、零面圈计数假设**。AD 施工图中的 ②③ 归约链在
   `yk2_orbit_ext_of_agree` 处衔接本块即可。
2. **SRPRNPL 已移植**（ConformingAuto1.lean:737，真证，且 TameLp 已 import 该模块、
   名字可见）——AD 勘察"SRPRNPL 全树未移植"有误。它对 checkpoint 3
   （DIH2K_IMP_SIMPLE_HYPERMAP 方向、2 < CARD FF 的 local_fan 合取）才是钥匙，
   本波未消费。

**LP 侧 kit 复用评估（任务书阶段 1 问题 2）**：lpSigmaOrbitCovers/lpSigmaCycleDistinct
等 11 件与checkpoint 2 属**同族但不同件**——LP kit 证的是"定点 v 处 σ-邻域圈的
单圈性"（azim 单调 + 首回极小 + θ-单射两案例矛盾），服务 hdecomp/NODE_HYPERMAP；
checkpoint 2 需要的是"嵌套邻集上两 σ 在一点取值一致"（SIGMA_FAN 极小性 + 角唯一性）。
- **证明结构同型**（都是 azim-序极小性论证），**编码载体不同**（LP 用
  hypermapOfFanTl pair-dart + Assembly list 层；TameLp 用 hypermapOfFan V3×V3），
  且 LP 件全公开名、以 LpSemantics 为载体——TameLp 不 import LpSemantics（方向相反，
  会环），**无代码级复用**，本波未从 LpSemantics 搬任何件。
- **无件需要下沉 Hypermap.lean**：本波 6 件全部落在 Fan 层扇理论（抽屉原理/invFun
  刻画/σ 一致）+ TameLp 本地装配，共享低层零改动（单 lane 单文件纪律满足；
  连 Hypermap.lean 的只读引用都不需要新增）。
- 应下沉注记：`yk7_finite_surjOf_inj` 是 Fan.lean private `finite_surjOf_inj` 的
  V3 泛型副本（Fan.lean 私有不可见所致）——**若未来 Fan.lean 把该件改公开/上提
  至共享层，yk7 首件可删**。除此之外无"应下沉"件。

## 1. checkpoint 2 闭环状态：**已闭环**

- `yk7_hagree`：LOCALIZE_PRESERVE_FACE 的 ②（σ′ 逐点一致）——真证。
- `yk7_FF_eq_faceOrbit`：FF = 受限扇超图 faceMap-轨道 = 全扇面轨道 f
  （HOL LOCALIZE_PRESERVE_FACE 第一合取）——真证，装配 = §9h.1 已有的
  `yk2_orbit_ext_of_agree`（hbf 定义性 + hb + hagree + hclosed 四槽全部落位）。
- AD 骨架件 `yk2_orbit_ext_of_agree`/`yk2_setOfEdge_ePrime_eq` 由本块激活。
- checkpoint 3（Dih2k）不在本波范围：card = 2·K 还需 f ∩ reverse f = ∅ 与
  HasOrders（依赖 2 < CARD FF 档的 simple_hypermap 内容，见 §5 笔记）。

## 2. 填证清单（6 件，全 private yk7_*，追加于 §9h.2，按文件内顺序）

| 件 | 证法摘要 |
|---|---|
| `yk7_finite_surjOf_inj` | 抽屉原理（Fan.lean private 同名件副本，V3 具体化）：InjOn + image⊆ + ncard 严格不等 + omega。 |
| `yk7_invFun_eq_of_apply` | invFun 刻画：f 映 S 入 S、S 上单射、S 外恒等，x,y ∈ S、f x = y ⟹ invFun f y = x（invFun_eq + S 外恒等排外 + 单射消去）。 |
| `yk7_sigma_agree` | **嵌套邻集 σ 一致**（核心新数学）：受限 w-邻集 ⊆ 全扇 w-邻集、u ∈ 受限集、σ_full(w) u ∈ 受限集 ⟹ 两 σ 在 u 处相等。单点情形按 sigmaFan 定义折叠；非单点用 SIGMA_FAN 极小性在嵌套集上互夹（le_antisymm）+ `unique_azim_point_fan`。（HOL IN_FF_FACE_MAP_IDE 尾段 IDENTIFY_AZIM_CYCLE 步的 Lean 化，比 HOL 短一个量级——不需要 cyclic_set 机制。） |
| `yk7_setOfEdge_rst_subset` | 受限 c-邻集 ⊆ 全扇 c-邻集（yk2_setOfEdge_ePrime_eq 特征化 + 面轨道 ⊆ dart1 + {c,u}={u,c}）。 |
| `yk7_hagree` | **残差主件**：H′.faceMap 与 H.faceMap 在面轨道 f 上逐点一致。链：d=(a,c) ∈ f ⟹ H.faceMap d = (c,t)（yk2_apply_faceMap）；(c,t) ∈ f（yk2_faceOrbit_closure）⟹ t ∈ 受限 c-邻集（yk2_setOfEdge_ePrime_eq）且 σ_full c t = a ∈ 受限集（抽屉给 invFun 存在性 + Function.invFun_eq）⟹ `yk7_sigma_agree` 给 σ_rst c t = a ⟹ 受限侧 `yk7_invFun_eq_of_apply` 给 invFun F′ a = t ⟹ 两侧 faceMap 值逐字相等。 |
| `yk7_FF_eq_faceOrbit` | **capstone**：`@yk2_orbit_ext_of_agree`（实例 @-钉定 instDecidableEqProd）四槽：hbf = 定义性（hf ▸ rfl）、hb = mem_orbitMap_self、hagree = `yk7_hagree`、hclosed = hagree + yk2_faceOrbit_closure。 |

## 3. 三分类统计

- 机械已填：6/6 全部自身完全证明（零 sorry、零 def 桩、零 native_decide；
  新增 255 行禁词机检 grep -ciE "sorry|admit|native_decide" = 0）。
- 卡桥或外部锚：0（checkpoint 2 无残余；checkpoint 3 不在本波目标）。
- 疑似假陈述：0。

## 4. 新增行数与纯追加验证

- 基准：W5 交付后状态 md5 `45c34180cf9ed8c522cd7dd4ba2c197c`（7423 行）。
- 交付副本：7679 行 = 原 1-7422 行逐字节保留 + 255 行 §9h.2 块 + `end` 行。
  **diff 对基准 +255/−0（纯追加；NEEDS 处置以 `--` 注释行追加，原注记零改动）**。
- 定理证明 sorry：4 → 4（perimeter + tau4/5/6 原位未动）。

## 5. 给最终装配波（W3/装配 + checkpoint 3）的笔记

1. **可直接复用**：`yk7_sigma_agree` 是一般"嵌套邻集 σ 一致"件——任何
   FAN x V E / FAN x V′ E′ + 邻集包含 + "全扇 σ 值落在受限集"前提下直接引用；
   `yk7_invFun_eq_of_apply` 是一般 extensionSigmaFan 型置换的 invFun 唯一前驱件
   （permutes_sigma_fan 三元组直接喂）。后续 azim 桥/局部量化族先查这两件。
2. **checkpoint 3（Dih2k）路线**：card FF = 2·K 需 ① f ∩ reverse f = ∅——HOL 走
   FF_DISJOINT_ITS_IMAGE_CARD_EQ（需 2 < ncard FF + H2.Simple）；**Simple 侧原料
   已在树内**：`ConformingAuto1.SRPRNPL`（:737，已证、TameLp 可见）给全扇超图
   Simple；受限超图的 Simple 走 DIH2K_IMP_SIMPLE_HYPERMAP（LocalAuto10:704 有
   转发壳、正本 import 可见性待核）。② HasOrders 三件由 2 元 σ′ + eFanPair 对合
   计算。③ 4 ≤ ncard vPrime（AE §9i 注记的下半）同依赖面圈顶点两两相异——
   本波的 σ′ 一致不覆盖它，仍待单圈性（LP lpSigmaCycleDistinct 结构可作模板）。
3. **并发施工实况（编排者须知）**：/tmp/p4pB 克隆在本波施工期间被 Lane AE 并发
   追加了 §9i 块（yk6_* 装配波子件，文件尾 7679-7974 行）。两块互不引用、命名
   不相交（yk7_* vs yk6_*），最终合流态 **lake build Kepler.Text.TameLp 0 error**。
   本交付副本 = 基准 + 本 lane 块（不含 §9i）；AE 交付副本 = 基准 + §9i（其
   ykit6 快照）。两快照按 LANE_FILES 串行 apply 即得合流态。
4. `#print axioms` 面：yk7_* 全 private 零公开消费者，外部审计不可见（规则⑤）——
   闸门审计目标用公开消费者（见 APPLY.md THM）；本块零新增 axiom 面（仅消费
   Fan.lean/Hypermap.lean/LocalAuto2.lean 既有公开件 + Mathlib）。

## 6. 验证状态

- 迭代自查：`lake env lean Kepler/Text/TameLp.lean`——r1 12 错 → r2 12 错 →
  r3 3 错（我块）→ r4/r5 **0 error**（/tmp/yk7_r*.log；r4 起我块零错，
  r3 的 22 个非我块错误系 Lane AE §9i 在飞件，其收敛后 r5 归零）。
- **隔离验证（并发施工下交付内容的独立构建）**：基准 + 本 lane 块做成未跟踪
  scratch 模块 TameLpAG.lean，`lake env lean` 0 error 后 `lake build
  Kepler.Text.TameLpAG` → **EXIT=0，0 error，"Build completed successfully
  (8747 jobs)"**（/tmp/yk7_agbuild.log）；scratch 及其构建产物已删除。
- **收笔终查（闸门同款，合流态）**：`source /tmp/kepler_build_lock.sh && cd
  /tmp/p4pB/lean && lock_build nice -n 19 lake build Kepler.Text.TameLp` →
  **EXIT=0，自然退出，0 error，"Build completed successfully (8747 jobs)"**
  （/tmp/yk7_finalbuild.log）。
- 禁词机检：新增 255 行 grep -ciE "sorry|admit|native_decide" = 0。
- md5：交付副本 `88c41a4ccf39229de443d2c522d31d61`（见 MD5SUMS）。
