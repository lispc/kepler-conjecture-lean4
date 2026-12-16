# DELIVERY — 车道 `ejrcfjd-w3b2-w1` — EJRCFJD 链 W3b2 波（HAFL 残差 a + b：azim-cycle 展开件 + 面局部化 + 切片 card/orders）

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack24.lean`（10,443 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack25.lean`（**11,222 行 / 5 sorry 位不变**：3082/6004/7847/7878/7892，全为基线位）+ `kit-w3b2-ejrcfjd.diff`（789 行，单 hunk `@@ -10441,3 +10441,782 @@`，末尾追加 779 行 / **public 10 件 + private 12 件**）
- 自报预算：**工具调用 ≈72/110（未触顶）；墙钟 ≈1h50m/2h（未触顶）**；全文件直译探针 14 轮（每轮 ≈2 分钟，含修复迭代）
- 纪律：主仓 tracked 零改动（`git diff --stat` 空）；收工 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（未删未动）；零 lake 子命令；未触 `lean/.lake/`（只读 grep Mathlib 源码核名）；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 …/lean` 单进程串行；零 `open Classical` 新增；零 native_decide；**新增件全部零 sorry 零 admit**（axioms 实测背书，见 §2）；草案/探针全部在 `/tmp/e3b2w3/`。

## 0. 形态裁定（重要）

W3b 交接的两残差在本波的**可闭部分**全部以纯簿记闭出，几何深水（HOL 章 2 半圈轨道本体）按任务书"闭不下则交工具箱 + 精确残差定尺"降格为**一个显式接口 def**（`faceCycleParam_p35`）——其语义 = 每个面 dart 的前驱/后继两元邻点形 + 载体 ff 步长值，输入形状恰为 W3a `FACE_MAP_*_p35` 的 sector-placement 前提（`hEE` 三元邻点 + `hpos`/`hlt` + `hnca`）。关键发现：**残差 a 的面局部化（LOCALIZE_PRESERVE_FACE 本体）不需要章 2 的轨道枚举**——接口的 EE 两元形 + swap-free 排除经 `sliceEE_char_p35` 即可逐点统一两载体的 ff 步长，轨道迁移纯归纳闭出。

## 1. landed 内容（`kit-w3b2-ejrcfjd.diff`，插在 stack24 末尾）

| 件 | 类型 | 内容 |
|---|---|---|
| `azimCycle_singleton_p35` | public | **1-元展开**：`azimCycle_p3 {p} v w p = p`（`W ⊆ {p}` 退化支） |
| `azimCycle_pairEE_p35` | public | **2-元展开件（EE 形）**：`EE_p3 u E = {p, q}`、`p ≠ q` ⇒ `azimCycle_p3/ivsAzimCycle_p3` 全部为对换 `p ↔ q`（4 判定；每条单候选 epsilon pick，纯集代数零几何——内点情形的 W3b2 供给） |
| `sigmaTable3_p35` | public | **3-元展开件**：对角节点 `{pr, s, a}` 循环表 `s ↦ a ↦ pr ↦ s` + ivs 前像全 6 条——私有根 `sigmaTableDiag_p35` 的 public 重导出（w2-w3 登记卡点兑付，下游文件可直接引用） |
| `sliceEE_char_p35` | public | 切片邻点集刻画：`EE_p3 x (ePrime_p3 E' fv) = {y \| (x,y) ∈ fv ∨ (y,x) ∈ fv}`（self_pairs 支死、纯集代数） |
| `faceCycleParam_p35` | **public def** | **残差 a 接口**：4 合取（非退化 dart / swap-free / 每 dart 前进步 + 切片 EE 两元形 / 载体 ff 步长值）——HOL 章 2 几何内容的精确定尺容器 |
| `LOCALIZE_PRESERVE_FACE_p35` | **public（残差 a 本体）** | **HOL `LOCALIZE_PRESERVE_FACE`（LVDUCXU.hl:460）载体形**：`faceCycleParam` + 切片载体 `HS'` ⇒ `HS.face d = HS'.face d`。证明 = 逐点 ff 一致（`param_carrierFF_p35`：双 successor 证词经 sliceEE+swf 合一，**无需 in-dart 存在性**）+ 轨道逐项归纳迁移 |
| `SLICE_DARTS_EQ_p35` | public | 切片载体 darts = `fv ⊎ swap '' fv`（ord 支经 sliceEE、self 支死于非退化 + 节点非空 EE） |
| `SLICE_DARTS_CARD_p35` | public | **切片 darts card = 2 * fv.ncard**（swap 对合单射 + 不相交 + `ncard_union_eq`） |
| `SLICE_EE_ORD2_p35` | public | 切片 edge map `hasOrders_p3 ee 2`（对换；非平凡性取自面 dart 一阶差） |
| `SLICE_NN_ORD2_p35` | public | 切片 node map `hasOrders_p3 nn 2`（每节点 EE 两元形 + 2-元 kit 的对换自反） |

private 12 件（下游按需 public 化）：`param_dart_slice_p35`、`param_revDart_slice_p35`、`param_carrierFF_p35`（双载体 ff 一致）、`param_outUniq_p35`（out-dart 唯一，EE-form + swf + sliceEE 纯簿记）、`param_nodeEE_p35`（**每节点 in/out-dart 存在 + EE 两元形**——fst/snd 像卡数论证 + `InjOn.ncard_image` + `eq_of_subset_of_ncard_le`）、`param_ff_rev_p35`、`param_nnForm_p35`、`param_ff_fwd_p35`、`param_fswap_p35`（共轭步长）、`param_injOn_p35`、`period_of_cycle_p35`（**抽象周期引理**：单轨覆盖 + 有限 + injOn ⇒ `f^[S.ncard] x = x` 且更早迭代不回位——纯鸽笼/最小周期论证）、`param_ff_fwd_p35`/`param_fswap_p35` 步长值。

## 2. axioms 实测（/tmp/e3b2w3/ax25_out.txt，stack25 + 10 条 `#print axioms`）

十件**全部 = [propext, choice, Quot.sound]**（标准三期望，零 sorryAx）：
`azimCycle_singleton_p35`、`azimCycle_pairEE_p35`、`sigmaTable3_p35`、`sliceEE_char_p35`、`faceCycleParam_p35`、`LOCALIZE_PRESERVE_FACE_p35`、`SLICE_DARTS_EQ_p35`、`SLICE_DARTS_CARD_p35`、`SLICE_EE_ORD2_p35`、`SLICE_NN_ORD2_p35`。

终态 `/tmp/LA35_stack25.lean` 无 #print，全文件直译 **EXIT=0 零 error**（/tmp/e3b2w3/probeB27_out.txt）；5 个 sorry 警告位置与基线逐位一致。

## 3. diff 校验（全 PASS）

```
APPLY-CHECK=PASS（git apply --check，沙盒路径 lean/Kepler/Text/LocalAuto35.lean，沙盒基线=stack24 拷贝）
APPLY=OK + ROUNDTRIP=IDENTICAL（实际 apply 后 cmp stack25 逐字节）
REVERSE=OK + REVERSE-ROUNDTRIP=IDENTICAL（反 apply 后 cmp stack24 逐字节）
```
格式：`--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/lean/Kepler/Text/LocalAuto35.lean` 双前缀，单 hunk 末尾追加（与 w3b 规范一致）。

## 4. W4 交接注记（残差定尺）

**已闭**：残差 a 本体（LOCALIZE，条件化于 `faceCycleParam_p35`）；残差 b 的 darts card（= 2k）+ edge/node orders（`hasOrders … 2` 双件）。

**W4 剩余（全部为已交付件之上的纯簿记，估算合计 ≈250-330 行 Lean）**：
1. `SLICE_FF_ORD_p35`（face map `hasOrders_p3 f (fv.ncard)`，≈150-200 行）：正向/反向两个 k-循环 + `ee∘nn` 后退步共轭。供给已齐：`period_of_cycle_p35`（fv = ff_carrier-轨覆盖经 `hstep` 一致 + `DETERMINE_FV_p35`）、`param_fswap_p35`（共轭步 `f (swap r) = swap (g r)`，`g := ee∘nn`）、`hgf`/`hfg`（`g∘f = f∘g = id` 全域，本波已验其纯性）。唯一注意点：`set f/g` 缩写会阻断 rw 匹配（本波教训），须全程用全项 `ffOfHyp_p3 0 …` 形态。
2. `dih2k` 合取 2（`↑H.darts = H.face x ∪ nodeMap '' H.face x`，≈50-60 行）：F-情形 face = fv、R-情形 face = swap fv，nn '' fv = swap fv 等，全部为 2-元 kit + 节点 EE 形的逐点计算。
3. 切片载体 `HS'` 的 `HS_EXISTS_p35` 式构造（≈50 行）：BijOn ff/nn on D（F/R 分裂单射 + F∩R=∅ 经 swf）+ `comp_eq_one` 三步（本波已验 fwd/rev 两支均为 `ee∘nn∘f d = d`）+ `permOfBijOn_p35`。
4. **合装** `HAFL_CIRCLE_FORM_LOCAL_FAN_p35`（≈20 行）：`HAFL_RED_p35 HS hHS hfan hd HS' hHS' hd' (LOCALIZE_PRESERVE_FACE_p35 …) (DIH2K_SLICE …)`——即 HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`（local_lemmas1.hl:3077）条件闭，唯一外部前提 = `faceCycleParam_p35`。
5. **几何深水（独立子波/W4+）**：`faceCycleParam_p35` 的 discharge——半圈轨道参数化（HOL `LOOP_SET_DETER_FIRTS_ELMS` 邻域，local_lemmas.hl:3100-3160）+ 3-元表在两对角 dart 的接线（W3a `FACE_MAP_*_p35` 前提提取）。`COVEX_OF_LOFA_HALF_CIRCLE_p35` 依赖 HAFL 全件，维持记账。

**接口要点**：
1. 装配序：`PROVE_SLICING_FAN_p35 → FAN_V_PRIME_E_PRIME_p35 → (param discharge) → LOCALIZE_PRESERVE_FACE_p35 + DIH2K_SLICE → HAFL_RED_p35`。
2. `faceCycleParam_p35 V E' fv` 的四合取在切片处均可从 W3a 件+2-元 kit 供出：非退化/swap-free 由 Graph+fv ⊆ darts 供；EE 两元形在两对角 dart 由 `sigmaTable3_p35`+sector-placement 供，内点 dart 由 2-正则+2-元 kit 供。
3. 名字空间陷阱照旧：`FAN/fan7/Graph` 一律 `Kepler.Text.Fan.*` 限定；`rw [def名]` 对 `set`-缩写局部失效（本波教训：缩写体内 rw 需全项形态）。
4. `iterate_succ_apply'`（外层）与 `iterate_succ_apply`（内层）在本 Mathlib 语义互换，引理选择已按实测校准；`Set.ncard_Iio_nat`/`Nat.mod_add_div`/`Set.ncard_image_le`/`Set.eq_of_subset_of_ncard_le`/`InjOn.ncard_image` 已核名可用。

## 5. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean azimCycle_singleton_p35 azimCycle_pairEE_p35 sigmaTable3_p35 sliceEE_char_p35 faceCycleParam_p35 LOCALIZE_PRESERVE_FACE_p35 SLICE_DARTS_EQ_p35 SLICE_DARTS_CARD_p35 SLICE_EE_ORD2_p35 SLICE_NN_ORD2_p35
```

## 6. 纪律自报 + 迭代账

- 工具调用 ≈72/110；墙钟 ≈1h50m/2h。全文件直译 14 轮（probeA1–A4、B1–B27 系列，10.4k–11.2k 行 + Mathlib import，单轮 ≈2 分钟）+ axioms 轮 1 次。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；`git diff --stat` 空；未触 `lean/.lake/`（只读核名）、构建锁；未跑闸。
- 新增件全部零 sorry 零 admit；stack25 sorry 位 5 与基线逐位一致。
- 沙箱 `/tmp/e3b2w3/`（blockA/blockB 草案、probeA1–B27 系列、ax25、raw.diff、rt 三检沙盒）留存备查；本目录留 `kit-w3b2-ejrcfjd.diff` + 本 DELIVERY.md。
- 迭代账（要点）：rw 对 `set`-缩写局部失效 → 弃缩写改全项形态；`iterate_succ_apply'`/`iterate_succ_apply` 内外层语义与记忆相反（实测校准）；`Prod.mk.injEq` 对变量 RHS 不匹配 → `congrArg Prod.fst/snd`；pair-comm 一律 `pairSwap_p35`；`iterate_succ_apply'` 反向 rw 需显式 (n x) 或改正向；omega 不吃变量乘法 → `Nat.succ_mul`/`Nat.mul_succ`；`hmod` 用 `Nat.mod_add_div.symm` + `nth_rewrite 1`。
- **未做件（记账，见 §4）**：`SLICE_FF_ORD_p35`、dih2k 合取 2、切片 `HS'` 构造、`HAFL_CIRCLE_FORM_LOCAL_FAN_p35` 合装、`faceCycleParam_p35` 的几何 discharge、`COVEX_OF_LOFA_HALF_CIRCLE_p35`。
