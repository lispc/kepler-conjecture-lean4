# DELIVERY — fanbase-f3-w1（F3 巨证层：FACE_DUAL 闭 + LOCAL_FAN_DUAL/CONVEX_LOCAL_FAN 支撑层，FanBaseKit @ ScsV39 世界）

基线 = /tmp/FanBaseKit_f2.lean（f0a + f1 + f2，1,417 行 0 sorry）；
入仓窗序 = f0a → f1 → f2 → 本 kit（叠层 modified-file diff）。
草案终态 = 2,472 行（+1,056 行 / 内容删除 0），全文件直译 **exit 0 零警告**
（`probes_compile_final.log` = 0 字节），代码区零 sorry/admit/native_decide
（唯一 "sorry" 命中 = 头注第 14 行对 LA13 `_p13` 状态的描述，基线原文）。
import 面不变 = {LocalAuto1, LocalAuto3, Geom.AzimLemmas, Mathlib}；
**未加 LocalAuto13**（沿 f2 裁定，理由见 PLAN.md §0）。

## ① 三件状态表

| 件名 `_fb` | HOL 锚（YXIONXL2.hl） | 状态 | 结论槽（以 HOL 为准） |
|---|---|---|---|
| `FACE_DUAL_SYM_0_fb` | :1505-1556 | **CLOSED**（标准三实测） | `image (fun i => (vv (i+1), vv i)) univ = hypFaceFb 0 V E (x.2, x.1)`，`x ∈ FF`。**转录缺陷注记**：P13 草案孪生（LA13_f0b :2332）face 槽写 `hypFaceP13 0 V E x`，而 HOL 取 `face … v1`、`v1 = (SND x, FST x)`——forward dart 的 ff-轨道含 forward dart 本身（n=0），backward 像集不含它，孪生形 k ≥ 4 下不成立，本件按 HOL 取 `(x.2, x.1)` |
| `LOCAL_FAN_DUAL_SYM_0_fb` | :1558-1882 | **未闭**（装配 DAG 见 ③；支撑层全闭） | 目标谓词 = LA3 canonical `localFan_p3`（LA13 草案 `localFanP13` 是 `True` 占位，不可沿袭） |
| `CONVEX_LOCAL_FAN_SYM_0_fb` | :2029-2182 | **未闭**（依赖 LOCAL_FAN_DUAL + azim 内容） | 目标谓词 = LA3 canonical `convexLocalFan_p3` |

已闭支撑层（全部 private `…Fb` 新名，grep 无撞名；非家族件但为 LOCAL_FAN_DUAL
的直用件）：取反传输 A 层（`negInjFb`/`imageVSymFb`/`unionsImageFanFb`/
`graphSymFb`/`element2SymFb`/`collinearSymFb`/`vec0NotCollinearSymFb`/
`interSymFb`/`affGeNegPtFb`/`affGeNegFb`/`affGeNeg2Fb`/`fanNegCoreFb` 等，
f0b §3 同证移植）；重指标桥 B 层（`oppImageVEqFb`/`oppImageEEqFb`/
`oppImageFEq2Fb`/`imageNegCompUnivFb`/`oppImageVEqNegFb`/`oppImageEEqNegFb`/
`oppImageFEq2NegFb`，**缺陷注记**：f0b 草案 `OPP_IMAGE_F_EQ2_NEG_p13` RHS 槽
写 forward-取负像，按其自链应映射到 **backward-取负像** `(vv (i+1), vv i)`，
本移植已纠正）；dart 层 C1（`fdffValBFb`/`fdffValFFb`/`fdnnValBFb`/
`fdnnValFFb`/`fdffIterBFb`/`fdffIterFFb`/`fdselfPairsEmptyFb`/`fdordPairsFb`/
`fddartsEqFb`/`fddartCasesFb`/`fdimageShiftFb`）；轨道/卡片区 C2
（`foimgFiniteFb`/`fdbwdCardFb`/`fddisjFb`/`fdimageShiftK1Fb`/`fdnnImageBFb`/
`fdnnImageFFb`/`fdorbitBFb`/`fdorbitFFb`）。

## ② `#print axioms` 实测（`probes_p_axioms.log`，全名、namespace 外）

- `FACE_DUAL_SYM_0_fb` = `[propext, Classical.choice, Quot.sound]`（标准三，零 sorryAx）
- 抽查 f0a/f1/f2 件签名逐字未动 + axiom 面同标准三：`FACE_SYM_0_fb` /
  `FACE_ALL_SYM_0_fb` / `FF_OF_HYP_ITER_VV_fb` / `hypFaceFb`（def）/
  `IVS_AZIM_CYCLE_SYM_0_fb` / `SYM_AZIM_CYCLE_SYM_0_fb` / `EE_EXPAND_BB_VV_fb`
  全 = `[propext, Classical.choice, Quot.sound]`
- `#check @` 输出（七槽形 s.k=k → imageVV=V → imageEE=E → imageFF=FF →
  isScsV39 → ¬k≤3 → BBsV39）与 f1/f2 DELIVERY ② 冻结口径一致

## ③ 剩余 DAG（LOCAL_FAN_DUAL → CONVEX_LOCAL_FAN，含 S 链接口）

**已闭输入**（本车道 + f2）：`FF_OF_HYP_ITER_VV_fb`、`fanbaseCtxFb`（ee 展开
正/负向 + 三个不退化）、`fanNegCoreFb`（FAN 取反传输全链）、
`oppImageV/E/FEq2NegFb`（重指标三槽桥）、C1/C2 全部 dart 层闭式与轨道集、
`FACE_DUAL_SYM_0_fb` 同构内核 `faceBackwardFb`/`fdorbitBFb`。

**装配剩余（估算 ≈400-500 行 Lean）**，逐块无 sorry 依赖、无未知数学：
1. **FAN 提取**（≈15 行）：`hbb.2.2.2` 的 `ConvexLocalFan (Set.range vv) …`
   分支 → `LocalFan` ∃hfan 解出 `FAN 0 (range vv) (range pairs)` →
   `Set.range_eq_image` 改写成七槽像形（hk3 消去 k ≤ 3 分支）。
2. **Hypermap 证人**（≈120 行）：`H := Hypermap.mk`，darts :=
   `(dartsOfHyp_p3 E V).toFinset`（DecidableEq 用 LA3 `dartDecEq3`，Finite 由
   `fddartsEqFb` + 两像 ⊆ Fin k 像）；三张 `Equiv.Perm`：ee/nn 为全局对合
   （fwd↔bwd 翻转 + off-dart 恒等，`∀ x, f (f x) = x` 后 `Equiv.mk` 手写，
   coe = 原函数 rfl），ff 用 `invFun := ff^[k-1]`（`ff^[k] = id` 先证）；
   `PermutesOn` 仅 identity-off（对 Perm 免费）；`comp_eq_one` = `Equiv.ext`
   逐点 ee∘nn∘ff = id（fwd/bwd 两分支，微件已备）。
3. **dih2k_p3 五合取**（≈150 行）：card = 2k（`fdbwdCardFb`/`fdfwdCardFb`/
   `fdbwdNcardFb` + `fddisjFb` + `Set.ncard_union_eq`）；face ∪ nn''face
   （`fdorbitBFb`/`fdorbitFFb` + `fdnnImageBFb`/`fdnnImageFFb` +
   `fddartsEqFb`）；hasOrders ff-k（fdffIterB/F + 周期改写 +
   off-dart 迭代恒等私件）、ee/nn-2（对合 + ¬id 用 `(vv 0, vv 1)` 点）。
4. **master + 陈述层**（≈110 行）：`localFan_p3 V'' E'' FF''` 装配（FF'' :=
   backward 像、FF''.ncard = k）；`LOCAL_FAN_DUAL_SYM_0_fb` = 对取反族
   （`fun i => -(vv i)`）套 master + 目标三槽 `oppImageV/E/FEq2NegFb` 改写 +
   `fanNegCoreFb`（FAN）+ `fanbaseCtxFb` 第 4 字段（负向 ee 展开）。
5. **CONVEX_LOCAL_FAN**（≈150-250 行）：`convexLocalFan_p3` = master ∧
   `∀ x ∈ FF'', azimInFan_p3 x E'' ≤ π ∧ V'' ⊆ wedgeInFanGe_p3 x E''`
   （EE'' 恒二元 → ncard = 2 > 1 分支；azim ≤ π 与 wedge 覆盖是本族最深
   azim 内容，HOL 证体消费 LOFA_DETERMINE_AZIM_IN_FA 等，需逐条评估）。

**S 链接口**（scout §4）：F3 闭后 S 链从 `SCS_OPP_REFL`（新小件，全库缺失）
起，消费 `LOCAL_FAN_DUAL_fb`（`localFan_p3` 形）与 `CONVEX_LOCAL_FAN_fb`
（`convexLocalFan_p3` 形）；PEROPP_IN_BB 走 `fanNegCoreFb` 路线；
`fanNegCoreFb`/`oppImage*NegFb` 若 S 链复用，提公零改名成本（现 private）。

## ④ kit + 校验 + 闸命令 + commit 草案

- kit：`~/c17_backup/lane_snapshots/fanbase-f3-w1/kit-f3-fanbase.diff`
  （规范化 `--- a/lean/Kepler/Text/FanBaseKit.lean` / `+++ b/…`，纯新增
  +1,056 行；`-1` 为 diff 尾部计数伪影，内容删除 0）。
  - 刮擦目录 /tmp/f3w1/applycheck（git init + 基线落位 lean/Kepler/Text/
    FanBaseKit.lean + commit）：`git apply --check` **PASS**；`git apply` 后
    `cmp` 与草案 **IDENTICAL**（roundtrip 实测）。
- 闸命令（编排者入仓后）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean FACE_DUAL_SYM_0_fb
  ```
- commit 草案：
  ```
  Kepler.Text.FanBaseKit: F3-1 FACE_DUAL_SYM_0_fb closed + LOCAL_FAN_DUAL support layers (ScsV39 world)

  Lane fanbase-f3-w1, stacked on F0-a + F1 + F2. Closes FACE_DUAL_SYM_0_fb
  (YXIONXL2.hl:1505; conclusion at the backward dart (SND x, FST x) per HOL —
  the P13-draft twin's face slot is a transcription defect, false for k >= 4).
  Route: FF_OF_HYP_ITER_VV_fb closed form + orbit extensionality with
  iteration count n = i*(k-1)+m (subtraction-free mod cancellation).
  Ports the full FAN-negation transport chain (fanNegCoreFb: FAN conjuncts
  under point negation incl. the aff_ge transport; OPP_IMAGE reindex bridges
  with F_EQ2_NEG's RHS slot corrected to the negated BACKWARD image — second
  P13-draft defect found), the canonical-family dart layer (ff/nn/ee one-step
  and n-step closed forms on forward/backward darts, darts = forward ∪
  backward, orbit-set characterizations, per-family ncard = k), all private
  `…Fb`. FACE_DUAL prints axioms [propext, Classical.choice, Quot.sound];
  full-file compile exit 0 zero warnings; pure-addition diff (+1056 lines).
  LOCAL_FAN_DUAL / CONVEX_LOCAL_FAN remain open; the remaining assembly DAG
  (Hypermap witness + dih2k_p3 + master, ~400-500 lines, no sorry deps) is
  documented in the lane DELIVERY ③.
  ```

## ⑤ 纪律

- 主仓 `git status --short` 原文（收工实测）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  唯一允许 untracked，未删未动；tracked 零改动；无 worktree/symlink 入仓。
  车道产物全部在快照 `fanbase-f3-w1/`（PLAN.md、kit-f3-fanbase.diff、
  DELIVERY.md、PROBE_COMMANDS.txt、probes_compile_final.log、
  probes_p_axioms.log）与 /tmp/f3w1（草案 + 86 轮编译日志 + applycheck）。
- 零 lake 子命令；未触 lean/.lake/、构建锁 /tmp/kepler_build_lock.dir、
  driver 85775/85789、watch 85776。lean 进程单进程串行 `nice -n 19`。
- 草案零 sorry/admit/native_decide（grep 实测，唯一命中为头注描述行）；
  禁 `open Classical`（case split 用 by_cases/Classical.em）。
- 诚实口径：FACE_DUAL 「已证」= 标准三实测；LOCAL_FAN_DUAL/CONVEX_LOCAL_FAN
  如实报未闭（已闭支撑层为 private 直用件，非家族件）；两处 P13 草案转录
  缺陷（FACE_DUAL face 槽、F_EQ2_NEG RHS 槽）已具名并按 HOL 落槽。
- 工具调用数 / 墙钟：本车道约 106 次调用、墙钟 ≈ 2.1h（上限 130 / 2.5h）。
  token：见编排者计量。
