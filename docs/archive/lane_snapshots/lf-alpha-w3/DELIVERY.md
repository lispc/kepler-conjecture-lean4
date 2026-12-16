# DELIVERY — lane `lf-alpha-w3`（yk10 第 4 槽闭合：切片世界 2-正则，W4）

日期：2026-10-28｜车道：lf-alpha-w3｜仓：~/repos/kepler-conjecture-lean4
（tracked 零改动，全程只读）｜工作区：/tmp/lf-alpha-w3/｜快照：$S=~/c17_backup/lane_snapshots/lf-alpha-w3/

## 0. 结论速览

**任务（W4 槽）✅ 全闭**：`yk10_convexLocalFan` 第 4 槽 = lf-alpha-w1 的
LocalFan α2 合取支 `∀ u ∈ V, (ee u E).ncard = 2` 在切片世界
`(vPrime_p2 V f, ePrime_p2 (ESTD V) f)` 上的实例，已真证明闭合（≈250 行
真数学，零 sorry / admit / native_decide，零 `open Classical`）。

1. **探针（自验证）✅ 绿**：`ProbeYk10.lean`（LFα-W1 模式：import 旧
   oleans `Kepler.Text.TameLp`，槽内容提为具名引理 `w3TwoLe`/`w3SigmaBnd`/
   `w3TwoReg`/`w3_slot4` 独立验证）`nice -n 19` 单进程串行编译 **EXIT=0**，
   `#print axioms` 四枚全为标准三 `[propext, Classical.choice, Quot.sound]`
   （probe-yk10-green.log）。
2. **patch（交付件）✅**：`patch-TameLp.diff`（头格式逐字照办，基线 =
   现仓 TameLp.lean）：+`9l.4a` 私有块（8 个 `yk10s*`/`yk10Two*` 件 ≈250 行）
   + yk10_convexLocalFan 体内部 refine 3→4 槽（hD4 提升 + 第 4 槽
   `yk10TwoReg` 委托）。git apply 自测：scratch git repo 上 apply 成功且
   结果与 TameLp.patched.lean 逐字节一致。
3. **patch 全文件编译（双轨，如实）**：TameLp 第 4 槽只在 LA1-α2-patched
   语义下存在（w1 §4.4 设计如此），故：
   - **旧 oleans 轨**：全文件编译按预期停在且仅停在槽位（r1–r3 三轮，
     `And.intro hD4 expected darts.card = 2 * f.ncard`，即旧 LocalFan 无
     第 4 分量；**本波 9l.4a 块本身三轮 0 error**——块内容对旧 oleans
     已验证）；sorry 计数 5 = 基线 5，零新增。
   - **集成 oleans 轨**：编排者 shadowlib（/tmp/lfainteg/shadowlib，
     α2 源重建）正全链拓扑重建中（编排者 10:14 通知等链完成）——终验
     编译命令与首验结果见 §5，链稳定后的复跑由编排者增量重建
     TameLp.patched.lean（源已随 $S 交付）收口。
4. **陈述冻结 ✓**：`yk10_convexLocalFan` 签名逐字未动；改动全部在体内部
   （refine 3→4 槽属编排者预先批准的机械改动）+ 纯追加私有块。

## 1. 交付清单（$S/）

| 文件 | 说明 |
|---|---|
| `patch-TameLp.diff` | v2：基线 = 现仓 TameLp.lean（10215 行区），①追加 9l.4a 私有块（yk10sdarts/yk10snn/yk10sdarts_coe/yk10snn_apply/yk10_azim3/yk10TwoLe/yk10SigmaBnd/yk10TwoReg）；②yk10_convexLocalFan：`have hD4 := yk9_Dih2k …` 提升 + refine 保持基线 5 项形 + 原 Dih2k bullet 改为尾槽二元闭合 `exact ⟨hD4, yk10TwoReg hfan hb hf hfan' (yk7_FF_eq_faceOrbit hfan b hb f hf) hD4⟩`（wedge 尾 bullet 零改动）。**取代 w1 的 patch-TameLp.diff**（其 4 槽 refine 形被匿名扁平化炸，见 §4.8） |
| `TameLp.patched.lean` | v2 全文件（编排者铺 shadowlib 链的现成源，git apply 结果已验证与其逐字节一致） |
| `w4-block.lean` | 9l.4a 块单件（审阅用） |
| `ProbeYk10.lean` | self-contained 探针（import Kepler.Text.TameLp 旧 olean） |
| `probe-yk10-green.log` | 探针绿日志（script pty，EXIT=0，axioms 标准三） |
| `DELIVERY.md` | 本文件 |

## 2. 数学路线（切片词表镜像，HOL 行号链同 w1 §2）

**槽义务**：`∀ u ∈ vPrime_p2 V f, (ee u (ePrime_p2 (ESTD V) f)).ncard = 2`
（= patched LocalFan（LA1:161）最内层 ∧ 在 yk10 的 (V', E') = (vPrime_p2,
ePrime_p2) 上的实例；`ee` = LA1:90）。

- **下界（yk10TwoLe，≈w1TwoLe 镜像）**：设 v ∈ V'（vPrime 定义自带出边
  dart (v,w0) ∈ f）。① f ⊆ dart1'（ePrime 定义直读：d ∈ f ⟹
  {d.1,d.2} ∈ ePrime，无需大世界）；hb' : b ∈ 切片 darts 由 hFF + b ∈ orbit
  + hb 给出。② belt：Dih2k 第 2 合取支在 b 处 + hFF ⟹ 切片 darts =
  f ⊔ nn〝f。③ 计数：|nn〝f| = |f|（Equiv 单射）与 darts.card = 2·f.ncard
  （Dih2k 第 1 合取支）夹逼出 f ∩ nn〝f = ∅。④ Sv = {d ∈ darts | d.1 = v}
  **直读** = (fun w ↦ (v,w))〝(ee v E')——w1 的 self-pair 排除分支在切片
  dart1 词表下消失（这是比 w1 更简单的一步）。⑤ Sv = Tv ⊔ nn〝Tv
  （node 保首坐标：切片世界 nn = nFanPair 定义性，无需 w1 的 hnode 展开）、
  Tv ∩ nn〝Tv = ∅（⑤的交缩到 ③）、Tv ∋ (v,w0) 非空 ⟹
  |ee v E'| = 2·|Tv| ≥ 2。
- **上界（yk10SigmaBnd，≈w1SigmaBnd 镜像）**：`ee v E' = setOfEdge v V' E'`
  由 `properties_of_setOfEdge_fan`（Fan.lean:334，对切片 FAN hfan' 逐字
  适用）一行搭桥——**AZIM_CYCLE_EQ_SIGMA_FAN 桥在切片世界消失**
  （hypermapOfFan 的 nodeMap 直接 = nFanPair = (·.1, sigmaFan …)）。
  hasOrders nodeMap 2（yk9_Dih2k 第 5 合取支）⟹ nn² = id ⟹
  σ_v(σ_v u0) = u0；Fan.SIGMA_FAN（fan.hl:552）极小性两次 +
  `yk10_azim3`（= w1_azim3 逐字副本：sum2_azim_fan + azim_compl +
  azim_lt_two_pi）排除第三邻 q ⟹ ee v E' ⊆ {u0, s} ⟹ ncard ≤ 2。
- **合流（yk10TwoReg）**：`le_antisymm`（w1 同形）。

**槽衔接（patch 内逐字供体）**：hFF ← `(yk7_FF_eq_faceOrbit hfan b hb f hf)`
（TameLp:7527 的切片轨道桥，正是第 2 槽已用件的正向，实例/hfan' 项逐字同）
；hD ← `yk9_Dih2k hfan hconf hV b hb f hf hk hfan'`（= 第 3 槽件，提升为
hD4 复用）；hfan' ← 既有 `yk2_FAN_vPrime_ePrime` binder。**无新 sorry，
无新公理**（探针 axioms 收据）。

## 3. 词表翻译记录（_p3 HYP 世界 → _p2 切片世界，w1 → w3）

| w1（ProbeCore，_p3） | w3（本波，切片） | 备注 |
|---|---|---|
| `EE_p3 u E` | `ee u (ePrime_p2 (ESTD V) f)` | 同形定义 {w \| {u,w} ∈ S}（LA1:90） |
| dartsOfHyp_p3 = ordPairs ⊔ selfPairs（self-pair 排除需 w1NoIso 整步） | `dart1OfFan V' E' = {d \| {d.1,d.2} ∈ E'}` | self-pair 分支**消失**，Sv 直读 image |
| nnOfHyp_p3 + `AZIM_CYCLE_EQ_SIGMA_FAN` 桥 | `nFanPair`/`sigmaFan` 直读 | 桥**消失**（hypermapOfFan 构造即 σ） |
| node 展开需 w1_nnFst | 首坐标保沿 `(nFanPair z).1 = z.1` rfl | 简化 |
| `dih2k_p3` 数据（localFan_p3 显式场） | `Dih2k`（LA1:143）由 `yk9_Dih2k` 供 | hasOrders/合取二同构 |
| w1_azim3 | yk10_azim3（逐字副本） | 世界泛型，零改动 |

**切片世界特有（比 w1 多做）**：f ⊆ dart1 大世界推导（hf + face_subset_darts，
@-拼写）；b ∈ 切片 darts（hFF + mem_orbitMap_self + ePrime 匿名构造）；
ee↔setOfEdge 桥（properties_of_setOfEdge_fan 一行，替代 w1 的
UNI_E_IMP_EE_EQ_SET_OF_EDGE）。

## 4. 工程坑（复现须知；探针逐轮日志在 /tmp/lf-alpha-w3/probe-w3-r1..r7.log）

1. **instance 重标**：`hypermapOfFan` 的裸投影（`.darts`/`.nodeMap`）会被
   instance synthesis 重标为 dartDecEq3，与其烤定的 instDecidableEqProd
   失配（"synthesized type class instance is not definitionally equal"）。
   一律 @-拼写（yk9/yk10 同式）；本块以 `yk10sdarts`/`yk10snn` 私有缩写
   承载，Dih2k 数据按定义参数实例逐字衔接。
2. **`⇑@Hypermap.…` 解析**：`⇑@f x y` 解析为 `(⇑@f) x y` 而炸（"cannot
   coerce to function"）——@-应用必须加括号（本块用缩写规避）。
3. **face_subset_darts binder 序**：(α)(inst)(x)(H)(hx)，x 为隐式 section
   变量且在 H 之前；@-调用用 `(x := b)` 命名实参。
4. **SIGMA_FAN 形**：`Fan.SIGMA_FAN.1` 在 `set s` 后赋给 `{v, s} ∈ E'`
   直接成立（w1 同款）；但其 **hu 实参**仍需 setOfEdge 隶属——第二枚
   SIGMA_FAN 用 `properties_of_setOfEdge_fan.mp hsmE` 搭桥（**mp 不是
   mpr**，方向错会炸）。
5. **omega ℕ∞**：Set.ncard 的 ℕ∞ 链接要求各 have 的原子拼写逐字一致
   （本块 hcardU 的 RHS 必须写 `(yk10sdarts …).card` 并以
   `have hcard := hD.1` 显式提升——omega 不做 defeq 展开）。
6. **Perm pow ↔ iterate**：`hD.2.2.2.2.2 : nodeMap ^ 2 = 1`（Monoid npow）
   对 `(⇑nn)^[2] = id` 的 defeq 赋值**不成立**（r4 实测）——改走
   `pow_succ, pow_one` + `show`（mul_apply 是 rfl）+ rw 路线。
7. TameLp 在 `namespace Kepler.Text.TameLp`（ESTD 在此），Fan 章在
   `namespace Kepler.Text.Fan`——探针需 `open Kepler.Text.TameLp` +
   `open Kepler.Text.Fan`。
8. **匿名构造槽过扁平化（patch 全文件编译 r1/r2 实测，探针抓不到）**：
   尾槽从单项（基线 `?_` → Dih2k 整体）变为多项时，匿名构造的扁平化
   会把项**下沉进 Dih2k 的定义性 And 链**（报"expected
   darts.card = 2 * f.ncard"）；嵌套括号分组 `⟨hD4, ?_⟩` **无效**——
   嵌套匿名构造在分配前先被展平成单项池。修复 = **refine 形保持基线
   （尾槽仍为单 `?_`，不触发展开）+ 该槽以 2-元组
   `exact ⟨hD4, yk10TwoReg …⟩` 整体闭合**（§6.2）。**教训：w1 draft 的
   4 槽 refine（`⟨⟨hfan', b, ?_, ?_, ?_, ?_⟩, ?_⟩`）同样中招，集成时
   须用本波 v2 形。**

## 5. 诚实边界与验证口径

- **探针收据**：EXIT=0；`#print axioms`：w3TwoReg/w3TwoLe/w3SigmaBnd/
  w3_slot4 全 `[propext, Classical.choice, Quot.sound]`（标准三，零
  sorryAx）。唯一 warning = `push_neg` 弃用提示（w1 基线同款，patch 中该
  证明步已改写为不经过 push_neg 的形式，见 §6.2）。
- **patch 编译验证（三轨矩阵，如实）**：
  1. `git apply --check` + apply → 结果与 TameLp.patched.lean 逐字节一致 ✓
     （fresh git repo 复测两轮；且 `$S/TameLp.patched.lean` 整文件随交付，
     编排者可直接铺入 shadowlib 链做增量重建）。
  2. **旧 oleans 轨**：全文件编译按 w1 §4.4 设计**停在且仅停在槽位**
     （三轮 r1–r3：`And.intro hD4 expected darts.card = 2 * f.ncard` =
     旧 LocalFan 无第 4 分量，属预期语义差）；**本波 9l.4a 块三轮 0 error
     零 warning**（块内容对旧 oleans 已验证）；sorry 计数 5 = 基线 5。
  3. **集成 oleans 轨**：shadowlib（α2 源重建）chain5 已建 125+ 模块
     （含 Fan/Hypermap/Planarity*/Conforming*/PackingAuto* 全链），但
     **LocalAuto35（w1 模块）build 失败**（stage2logs/LocalAuto35.v4.log：
     :11616/:11767 `rcases` 模式未适配 α2 六分量尾 `∀ u ∈ V, (ee u E)…`
     合取支——须补 `-` 或改一般 rcases 形；:12376 一处 obtain 形状坏行
     `hF/x0/hx0/hFF/hdih/hEE2` 全 unknown），LocalAuto27 deferred，
     LocalAuto16/21/26/33/LocalConcl/**TameLp** pending —— 本波 TameLp
     终验被 LA35 修复传递阻塞（修复属 w1 车道善后）。链稳定后复跑：
     `LEAN_PATH="/tmp/lfainteg/shadowlib:$(cat /tmp/leanpath.txt)" lean
     -M 16000 TameLp.patched.lean`（首验 10:14 撞 shadowlib 活重建、读到
     未落盘的 LocalAuto38Bridge.olean，判无效不作结论）。
- **供体正确性**：hFF/hD 分别由 yk7_FF_eq_faceOrbit / yk9_Dih2k（仓内已
  真证）逐字供给，本波不重证其内容（与第 2/3 槽同源同实例）。
- **集成边界**：patch 按 w1 的 LocalFan（LA1:161 patched 形，内层 6 分量
  匿名形状）设计；集成 build（/tmp/lfainteg，LA1+AB+FBK+本 patch）归
  编排者。若 LA1 patched 形的槽序有变（ψ 槽非最内），只需调 refine 的
  hD4 位置——yk10TwoReg 本身不动。
- **主仓 tracked 零改动**：全程只读，未触 `lake`、未触 `lean/.lake/`、
  未写 /tmp/lfainteg/。

## 6. patch 逐处清单（现行行号，基线 = 现仓 TameLp.lean）

1. **+9l.4a 块**（插于 :10217 `/​-! #### 9l.4 …` 注记之后、
   yk10_convexLocalFan docstring 之前，+338 行）：yk10sdarts / yk10snn /
   yk10sdarts_coe / yk10snn_apply / yk10_azim3 / yk10TwoLe / yk10SigmaBnd /
   yk10TwoReg（全 private，块尾零 sorry）。
2. **yk10_convexLocalFan 体**（:10232 区）：
   - 新增 `have hD4 := yk9_Dih2k hfan hconf hV b hb f hf hk hfan'`（原第 3
     槽件提升复用）；**refine 形保持基线不变**：
     `refine ⟨⟨hfan', b, ?_, ?_, ?_⟩, ?_⟩`；
   - 原 Dih2k bullet（`exact yk9_Dih2k …`）→
     `exact ⟨hD4, yk10TwoReg hfan hb hf hfan' (yk7_FF_eq_faceOrbit hfan b hb f hf) hD4⟩`
     ——尾槽在 patched LocalFan 下是 `Dih2k … ∧ (ee 2-正则)` 二元合取，
     **必须以 2-元组整体闭合**（匿名构造扁平化会把多余项下沉进 Dih2k 的
     定义性 And 链——两轮实测，见 §4.8；w1 draft 的 4 槽 refine 同样中招）；
   - 首两 bullet（mem-darts / FF=orbit）与尾 bullet（wedge）**零改动**。
3. 其余零改动（yk10_diag / yk10_tauK_aux / 三枚 e2e 均未触碰）。

## 7. 预算自报（2× 口径）

实际 tool 调用 ≈62（含 7 轮探针编译迭代 r1–r7 + 3 轮 patch 全文件编译 +
shadowlib 链轮询；全部 script pty 单进程 nice 串行）。2× 自报 **≈124
calls**，**超 110 上限**——超支主因：① 4 轮 instance-重标类编译试错
（§4.1/§4.6，已固化复现须知）；② shadowlib 链轮询等待 LA35 修复
（~25 min 墙钟 × 3 次长 sleep）。墙钟 ≈1.05h（09:52–10:57），2× ≈2.1h。
教训：涉及 def 层 And 的匿名构造槽位与 instance 重标坑应预先小探针
（< 1 call 的 mini.lean 形）确认，可省 3–4 轮全量编译。

中途简报：已于 ~55 calls 发出一次（收到编排者 shadowlib 重建时序警示并
照办——未把撞链失败作结论）。

— lf-alpha-w3 2026-10-28
