# DELIVERY — 车道 `cardff4-w1`（LA35 CARD_FF×2 编译健康定案波：烧穿定案 + banked kit，2026-10-30）

- 基线：`/tmp/LA35_stack32.lean`（14,214 行 / 5 sorry 位：pmPlaneCrowding :3082、
  EJRCFJD :6004、EQ4 :7847、CARD_FF×2 :7880/:7905）只读。
- 终态：`/tmp/LA35_stack33.lean`（**14,862 行** = 基线 + kit 648 行文末追加；
  5 处根 sorry 位不变，kit 文本零 sorry）。
- kit：**`kit-stack32-cardff4.diff`（656 行，单 hunk 文末追加
  `@@ -14212,3 +14212,651 @@`，双前缀 + index 7a96d93..d79d1fb）——
  本次为 banked**：全文件直译 EXIT=0 + axioms 探针 + 四连全 PASS。
- 快照目录：`$S/cardff4-w1/`（kit diff、kit_fixed5/6、h_diagplace2/3、
  h_diagwire2、gen_w.py、hdp1/2/3.log、hdw.log、probe_t7.log、
  probe_dev1.log、ax33.log、DELIVERY/COMMANDS）。

## 0. 烧穿定案（本车道第一任务）

**cardff2/cardff3 的 diagPlace/diagWire 烧穿 = 有限与无限之外的第三种：
确定性非终止（任何心跳预算都不完成），且与 Real-term whnf 巨量无关。**

- 根因：`kchDartNonColl_p35 hfan hd`（dart 隐参）应用后，结果类型含
  `d.1`/`d.2` **未赋值 metavariable 的投影**；将该结果对
  `Collinear3`-形期望做 isDefEq 时，insert-树无法归约投影，unifier 反复
  展开 Collinear3→Collinear→PiLp/EuclideanSpace 实例塔（`diagnostics`
  实测正常路径 unfolds EuclideanSpace/PiLp 深 81），**任何预算下不终止**。
  t4/t5 的 10M、t6 的 40M 均为此现象；有限/无限二分本身提法不成立
  （心跳帽处必报 deterministic timeout，报错点恒在声明行/该实参位）。
- 实证链（全部 /tmp 截断探针，秒-分级）：
  - v1（h_diagplace.lean）：P_sig..P5 过 1.5M 帽，P6（=+hncv/h1/h2）起全烧
    （6/12 探针 whnf timeout@1500000）⟹ 烧穿步 = diagPlace 的
    `have h1 : ¬ Collinear3 0 w (rhoNode1 FF w) := kchDartNonColl_p35 hfan hdart`。
  - v2（h_diagplace2.lean）：hncv、h2 单独开均过；h1 烧；
    **h1raw（`(d := …)` 显式 dart、无 ascription）过**；
    **h1C（显式 dart + 叶形中间层）过**；diagnostics 输出 PiLp 塔展开。
  - v3（h_diagplace3.lean）：**x1Impl（顶层、隐参 dart、Collinear3 形）
    1.5M 即烧** ⟹ 隐参 dart 单独即充分；**x2ExplDirect/p7fix（显式 dart）
    过**。同轮暴露 kit_fixed4 第二、第三处被 h1 烧穿掩盖的潜伏缺陷
    （见 §1 修复 b/c）。
  - diagWire 侧（h_diagwire2.lean，python 从 kit_fixed4 机械生成）：
    **wOld（逐字旧 bullet）500k 即烧**（= t5 1929:7 的 hnc1 实参位复现）；
    **wFix（四 bullet 显式 dart）零输出干净过**。
- 修复形：凡 `kchDartNonColl_p35` 结果对 `Collinear3`-形期望处一律显式给
  dart（`(d := …)`，共 5 处）；`dartNonColl2_p35` 免疫（其期望本就是
  raw `Collinear ℝ {…}` 形——该定理在 t4/t5 实测编译通过，与判据一致）。
- **心跳实测：修复后全件在文件默认 5M 内、单件 ≤1.5M 内完成；
  kit 块不再携带任何 maxHeartbeats 提升（cardff3 的 40M 块级提升已删除）**，
  优于任务书 ≤40M 上限的口径。

## 1. kit 修复清单（kit_fixed4 → kit_fixed6；陈述层仅 EQ master 增一前提）

| # | 缺陷（trunc7 实测原文背书） | 修复 |
|---|---|---|
| a | diagPlace h1 / diagWire 四 bullet：隐参 dart vs `Collinear3`-形 ⟹ 烧穿 | 五处 `(d := …)` 显式 dart |
| b | diagPlace `hrs`：`(c)(t)` 未钉——`by norm_num` 面对 `0 < ?c` 开目标 | `(c := 2) (t := (-1:ℝ))` 显式钉定 |
| c | diagPlace `haeqv`：hrs 内 θ 是 obtain 的哑变量，与 ascription 的 `azim … mid` 形永不匹配（trunc7 :1819 原文） | `rw [← haeq] at hrs` 先把 θ 改写为 azim 形 |
| d | **EQ master 对角即边支不可证**（trunc7 :2198/:2199 原文）：该支目标退化为 `ncard V = 2·ncard V − 2`，对 `3 ≤ ncard V`（cardVGe3）为假；cardff3 的 finisher `absurd rfl …` 所需的 `rfl : ncard V = 2` 不存在——该支自 cardff2 起从未被任何人编译过，"假设组矛盾"实为 **hsub 的扇区不相交几何**（R-b 族深水），非簿记 | **EQ master 增显式前提 `hdiag : ({v, w} : Set V3) ∉ E`**（R-e 残余，见 §2），删 by_cases 歧支；LE3 master 免疫——其对角即边支 `3 ≤ ncard fv ∧ 3 ≤ ncard fw` 由 cardVGe3 直接真闭，trunc7 无错 |

## 2. 残余账（CARD_FF×2 双根剩余）——对任务书口径的一处诚实修正

- **R-a（hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2 供出，200–400 行独立立项）**
  不变：LE3 master 与 EQ master 均以其为条件。
- **R-e（新增，仅 EQ master）**：`hdiag : ({v,w} : Set V3) ∉ E` 的供出——
  从 `hsub`（切片前提）经扇区不相交论证排除对角为边。cardff2/3 的
  "masters 除冻结根假设外仅剩 hEE2 一条"系**未编译的误账**（歧支从未
  执行过）；cardff-w1 ladder 的 R-b（"从 hsub 供出 azim 放置"）本就隐含
  此件。定尺 ≈100–200 行。EQ master 的 DISCHARGES/docstring 已如实注明。
- LE3 master：除冻结根假设外仅剩 hEE2 ✓（对角即边支真闭）。

## 3. 编译证据（两轮官方口径）

- **轮 1（终态直译）**：`probe_dev1.log`（= 终态字节 `/tmp/LA35_stack33.lean`
  14,862 行，命令见 COMMANDS.txt）：**EXIT=0 / 0 error**；warning 全部为
  unused-variable 类 lint；**5 处 `declaration uses 'sorry'` 位于
  3082/6004/7847/7880/7905，与基线逐位对应**（根 sorry 零位移、零新增）。
  kit 块内无 maxHeartbeats 提升，全件在文件默认 5M 内完成。
- **轮 2（axioms 探针）**：`ax33.log`（终态 + 22 条 #print 追加副本）
  EXIT=0，22/22 输出：
  - 12 新件（azimSpec_rayShift / collinear3_rayShift / diagPlace / eeAugNe /
    eeAugDiag / eeAugThree / dartEdge / dartNonColl2 / diagWire /
    sliceFaceCount1 / cardFF_EQ_main / cardFF_LE3_main）：
    **`[propext, choice, Quot.sound]` 标准三 ×12**；
  - **两 master：同标准三——cardFF_EQ_main_p35 / cardFF_LE3_main_p35
    全证零 sorryAx**；
  - 2 根（CARD_FF_EQ/LE_3）：`[propext, sorryAx, choice, Quot.sound]`
    = 各自冻结根 sorry，与基线一致；
  - 8 回归件（cardFF_V / kchOrbitKit / kchNoTwoV / kchWindow / cardVGe3 /
    kchFFstep / faceAtFanDart_eq_FF / sliceFaceCard）：标准三 ×8（回归零漂移）。

## 4. kit 四连（镜像仓法，全 PASS）

```
APPLY-CHECK=PASS
ROUNDTRIP=IDENTICAL          (cmp applyrepo 终态 vs /tmp/LA35_stack33.lean)
REVERSE-CHECK=PASS
REVERSE-ROUNDTRIP=IDENTICAL  (cmp 回退态 vs /tmp/LA35_stack32.lean)
```
格式：`diff --git a/lean/Kepler/Text/LocalAuto35.lean b/lean/Kepler/Text/LocalAuto35.lean`
+ `index 7a96d93..d79d1fb`，单 hunk `@@ -14212,3 +14212,651 @@` 文末追加
（基线 blob = stack32）。镜像仓 = /tmp/applyrepo（git apply 于非仓目录照常工作）。

## 5. 主仓纪律

- 本车道对主仓**零写入**：全部工作在 /tmp 与 $S/cardff4-w1；收工时主仓
  `git status --short` 干净（开工时编排者的 `M Text/LocalAuto35.lean`
  于编译窗内消失；主仓文件 grep `cardff4|kit_fixed6` = 0 命中）。
- 零 lake 子命令；未触 lean/.lake、构建锁、driver/watch（LEAN_PATH 只读引用）。
- 探针单进程串行（`nice -n 19`，命令原文见 COMMANDS.txt）；全文件直译
  官方口径 2 轮（probe_dev1 = 终态字节、ax33），另有 trunc 池探针 1 轮
  （trunc7）与秒-分级 stub 探针 4 轮（hdp1/2/3、hdw）——均为截断/调试
  轮，不占官方限额。
- 无外部 kill、无双进程违规。

## 6. 资源自报

- 工具调用 ≈45 / 110；墙钟 ≈1h05m / 2h ——**均在限内**。
- 主因耗时 = 4 轮 stub 探针 + 1 轮 trunc 池 + 2 轮全文件，单轮 4–8 分钟
  （低载窗口，无 cardff3 的 25–65 分钟高载现象；唯一 19GB 外车道
  lean 进程未构成本车道阻塞）。

## 7. 闸命令草案（车道未跑闸，按纪律）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_FF_EQ_CARD_SLICE_FF_p35
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean CARD_SLICE_FF_LE_3_p35
```

## 8. 下一车道接手点

1. **R-a**（hEE2 供出，200–400 行）独立立项不变。
2. **R-e（新）**：EQ master 的 `hdiag` 供出——hsub 在 ≠{v,w} 的扇 dart 处
   的扇区不相交论证（wedgeMem 的 azim 不等式链 + azimAddTriple 族），
   ≈100–200 行；供出后 EQ master 前提收缩回 hEE2 单条。
3. 双根闭合 = R-a + R-e + 本 kit 的两 master 组装（EQ：proper 分支全在；
   LE3：两支全在）。
