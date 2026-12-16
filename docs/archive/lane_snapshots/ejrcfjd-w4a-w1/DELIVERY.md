# DELIVERY — 车道 `ejrcfjd-w4a-w1` — EJRCFJD 链 W4a 波（HAFL 簿记收尾 + `HAFL_CIRCLE_FORM_LOCAL_FAN_p35` 合装）

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack25.lean`（11,222 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack26.lean`（**12,162 行 / 5 sorry 位不变**：3092/6014/7871/7886/7900，逐位 = 基线；前 11,221 行与 stack25 逐字节一致）+ `kit-w4a-ejrcfjd.diff`（940 行净新增，单 hunk `@@ -11219,4 +11219,944 @@` 末尾追加于 `end Kepler.Text` 之前，**public 6 件 + private 22 件**）
- 自报预算：**工具调用 ≈34/110（未触顶）；墙钟 ≈55m/2h（未触顶）**；全文件直译编译 6 轮（63→30→14→4→2→0 errors），其中**官方 exit-0 证明 2 轮**（probe6 全文件直译 + ax26 全文件直译+#print，均 EXIT=0）+ axioms 轮 1 次
- 纪律：主仓 tracked 零改动（`git diff --stat` 空）；收工 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（未删未动）；零 lake 子命令；未触 `lean/.lake/`（只读 grep Mathlib/仓库源码核名）；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>` 单进程串行；零 `open Classical` 新增（em 全程 `Classical.em` 形，实为本波无 em）；零 native_decide；**新增件全部零 sorry 零 admit**（axioms 实测背书见 §2）；草案/探针实时入 `$S`（block-w4a.lean 各修轮快照）+ `/tmp/w4a/`（探针刮擦）

## 0. 形态裁定

W4a 四目标全部以纯簿记闭出，无一触及章 2 几何深水。核心结构裁定：切片面 `fv` 在切片载体 `ff` 下是**单一 k-循环**（周期在载体 dart `d` 处经 `period_of_cycle_p35` 闭出，覆盖性 = 载体轨道的 `DETERMINE_FV_p35` + `param_carrierFF_p35` 逐项轨道一致——即 W3b2 `LOCALIZE_PRESERVE_FACE_p35` 的内层归纳）；反向 dart 集 = 共轭反向 k-循环，载体为**全域total 映射** `t = swap ∘ f ∘ swap`（`sliceBack_p35`），其迭代共轭恒等式使 `f^[k] (swap q) = swap q` 无需第二次周期机器。由此 `f^[k] = id` 在两循环 ∪ 循环外恒等三类逐点闭出，即 face-map 的 order-k 合取。node-map 在两循环间恰好换位（`nn ∘ swap = f` / `nn '' fv = swap '' fv` / `nn '' swap''fv = fv`），给出 dih2k 合取 2 的双情形覆盖。切片 `Hypermap` 见证按 W2c `HS_EXISTS_p35` 逐字段镜像（三 `PermutesOn` = 循环外恒等支；`comp_eq_one` = 逐 dart 三步 `ee∘nn∘f = id`，fv/swap 两支）。合装 = `HAFL_RED_p35` + `LOCALIZE_PRESERVE_FACE_p35` + `SLICE_DIH2K_p35` 的纯项级拼装。

## 1. landed 内容（`kit-w4a-ejrcfjd.diff`，插在 stack25 末尾）

**public 6 件**：

| 件 | 内容 |
|---|---|
| `SLICE_FF_ORD_p35` | **目标 1**：切片 face map `hasOrders_p3 (ffOfHyp_p3 0 (vPrime V fv) (ePrime E' fv)) (fv.ncard)`——早迭代不回位（`param_periodD_p35` 第二合取）+ `f^[k] = id` 全域（fv 支 `param_fpowFix_p35` / swap 支 `param_fSwapFix_p35` / 循环外 `param_fOffIter_p35` 三类） |
| `SLICE_DARTS_COVER_p35` | **目标 2（dih2k 合取 2 的 set-级形态）**：`D = {z ∃ n, f^[n] x = z} ∪ nn '' {…}` 对每个切片 dart `x`——x ∈ fv 支（面轨道 = fv 经 `param_faceFv_p35` 窗口-模-k 覆盖 + `nn '' fv = swap '' fv`）与 x ∈ swap 支（轨道 = swap 像 经 `param_faceSwap_p35` 二面体关系 `f^[j] (swap q) = swap (f^[k-j] q)` + `nn '' swap''fv = fv`） |
| `SLICE_HYP_EXISTS_p35` | **目标 3**：切片载体 `Hypermap` 见证（`IsHypE_p35 (vPrime V fv) (ePrime E' fv) HS'`）——`BijOn nn`（全局对合 `SLICE_NN_ORD2.2` + `param_nnSwap_p35` 保集）/`BijOn ff`（三情形单射：fv-fv snd-单射、swap-swap fst-单射、混合支 swap-free 矛盾；满射：fv-dart 前像 = 节点 in-dart（nodeEE + pairEE ivs 表），swap-dart 前像 = swap (ff q)）+ 三 `PermutesOn` + `comp_eq_one` 三步 |
| `SLICE_DIH2K_p35` | **目标 2 全量**：`dih2k_p3 HS' (HS.face d).ncard` 五合取——card（`SLICE_DARTS_CARD` + `Set.ncard_coe_finset`）、cover（`SLICE_DARTS_COVER_p35` + `faceIter_ff_p35` 轨道换算 + `Hypermap.face`/`orbitMap` 展开）、face order k（`SLICE_FF_ORD_p35`）、ee/nn order 2（`SLICE_EE_ORD2`/`SLICE_NN_ORD2`）——全经 `hHS'` 分量换算到 Hypermap 级 |
| `HAFL_CIRCLE_FORM_LOCAL_FAN_p35` | **目标 4（本波主件，public）**：HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`（local_lemmas1.hl:3077）条件闭——`HAFL_RED_p35 HS hHS hfan hd HS' hHS' hd' (LOCALIZE_PRESERVE_FACE_p35 …) (SLICE_DIH2K_p35 …)`，唯一外部前提 = `faceCycleParam_p35`（章 2 接口） |
| `HAFL2_CIRCLE_FORM_LOCAL_FAN_p35` | **目标 5（量力件，落地）**：HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`（local_lemmas1.hl:3742）双半面 localFan 合取——两次 `HAFL_CIRCLE_FORM_LOCAL_FAN_p35` 装配 |

**private 22 件**（同名空间 `_p35`，下游可按需 public 化）：`sliceBack_p35`（total 后退循环 def）、`sliceBack_iter_p35`（迭代共轭恒等）、`param_fmod_p35`（周期 mod-规则）、`param_fOffIter_p35`（不动点迭代）、`param_fstInj_p35`（面 dart 首坐标单射——出边唯一性）、`param_nnSwap_p35`（`nn (swap q) = f q`）、`param_tFwd_p35`/`param_tMem_p35`（`t∘f = id` 于 fv / t 保 fv）、`param_fpowMem_p35`/`param_tpowMem_p35`（双循环保集）、`param_orbitAgree_p35`/`param_orbitCover_p35`/`param_orbitInj_p35`/`param_periodD_p35`（载体轨道一致 + 覆盖 + 单射 + 周期——LOCALIZE 内层的复用件）、`param_fpowFix_p35`（`f^[k] q = q` 于 fv）、`param_tCancel_p35`/`param_tpowEq_p35`/`param_tpowFix_p35`/`param_ftMem_p35`（`t^[m](f^[m] q) = q` / `t^[m] q = f^[k-m] q` / `t^[k] q = q` / `f∘t = id`）、`param_fSwapIter_p35`/`param_fSwapFix_p35`（`f^[j] (swap q) = swap (t^[j] q)` / `f^[k] (swap q) = swap q`）、`param_faceFv_p35`/`param_faceSwap_p35`（两类轨道集刻画——窗口-模-k 覆盖算术）、`param_nnImageFv_p35`/`param_nnImageSwap_p35`（node-map 像换位两件）。

## 2. axioms 实测（/tmp/w4a/ax26_out.txt，已存 `$S/ax26_out.txt`）

六件 public **全部 = [propext, Classical.choice, Quot.sound]**（标准三期望，零 sorryAx）：
`SLICE_FF_ORD_p35`、`SLICE_DARTS_COVER_p35`、`SLICE_HYP_EXISTS_p35`、`SLICE_DIH2K_p35`、`HAFL_CIRCLE_FORM_LOCAL_FAN_p35`、`HAFL2_CIRCLE_FORM_LOCAL_FAN_p35`。

终态 `/tmp/LA35_stack26.lean` 无 #print，全文件直译 **EXIT=0 零 error**（/tmp/w4a/probe6_out.txt，含基线既有 linter warnings，已存 `$S/probe6_out.txt`）；5 个 sorry 警告位与基线逐位一致。

## 3. diff 校验（全 PASS）

```
APPLY-CHECK=PASS（git apply --check，沙盒 /tmp/w4a/rt，沙盒基线 = stack25 拷贝为 lean/Kepler/Text/LocalAuto35.lean）
APPLY=OK + ROUNDTRIP=IDENTICAL（实际 apply 后 cmp stack26 逐字节）
REVERSE-CHECK=PASS + REVERSE=OK + REVERSE-ROUNDTRIP=IDENTICAL（反 apply 后 cmp stack25 逐字节）
```
格式：`--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/lean/Kepler/Text/LocalAuto35.lean` 双前缀，单 hunk 末尾追加（与 w3b2 规范一致）。

## 4. W4b / W4 终装交接注记（残差定尺）

**已闭（本波）**：W4 全部簿记目标——face-map order k、dih2k 合取 2、切片 HS' 构造、`HAFL_CIRCLE_FORM_LOCAL_FAN_p35` 条件合装（主件）+ `HAFL2_CIRCLE_FORM_LOCAL_FAN_p35` 双面件。

**剩余（几何深水，独立子波）**：
1. **`faceCycleParam_p35` 的 discharge（W4b 主目标）**——半圈轨道参数化本体（HOL `LOOP_SET_DETER_FIRTS_ELMS` 邻域，local_lemmas.hl:3100–3160）：四合取中 1/2/3 由 `PROVE_SLICING_FAN_p35` + `FAN_V_PRIME_E_PRIME_p35` + 2-元 kit 供出（非退化/swap-free 由 Graph+fv ⊆ darts；EE 两元形由 `param_nodeEE_p35` 式 fst/snd 像卡数论证）；合取 4（载体 ff 步长值）在两对角 dart 需 W3a `FACE_MAP_*_p35` 的 sector-placement 前提（`sigmaTable3_p35` 接线：`hEE` 三元邻点 + `hpos`/`hlt` + `hnca`），内点 dart 由 2-元 kit 供。装配序：`PROVE_SLICING_FAN_p35 → FAN_V_PRIME_E_PRIME_p35 → (param discharge) → HAFL_CIRCLE_FORM_LOCAL_FAN_p35`（本波件即其终点）。
2. **`COVEX_OF_LOFA_HALF_CIRCLE_p35`**——依赖 HAFL 全件（本波已备）+ 凸性章，维持记账。
3. **接口要点（本波实测新教训）**：a) 本 Mathlib 语义 `iterate_succ_apply` = 剥入参（`f^[n+1] a = f^[n] (f a)`）、`iterate_succ_apply'` = 外层施用（`f^[n+1] a = f (f^[n] a)`）——与标准 Mathlib 相反，引理选择已按实测校准并在块首注释登记；b) `Prod.swap q` 与 `(q.2, q.1)` 仅 delta-defeq：`rw` 不匹配，须 `show`-归一或先经 `simp [Prod.swap]`（`rfl` 亦不可靠）；c) 对显式 pair 实例化的 `param_fswap/nnFwd` 等返回值，先做 beta-clean 重申（`have h' : … (c, r.2) = … := h`）再 rw；d) `rcases ⟨…, rfl⟩` 消费假设后其名不可再用——需保留时改用显式命名 + `rw` 消元；e) `param_nodeEE/nnFwd` 返回多余合取支，析构须 `-` 吸收；f) image-成员 `rintro ⟨x, hx, rfl⟩` 会把目标 z 换成 lambda-redex——终步用 `show`-beta 或 `congrArg`-exact 而非 `rw`；g) `Set.ncard_eq_zero (hfin)` 作 rw-at 用后其类型变为 `s = ∅`，配套 `Set.notMem_empty` 收尾。

## 5. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean SLICE_FF_ORD_p35 SLICE_DARTS_COVER_p35 SLICE_HYP_EXISTS_p35 SLICE_DIH2K_p35 HAFL_CIRCLE_FORM_LOCAL_FAN_p35 HAFL2_CIRCLE_FORM_LOCAL_FAN_p35
```

## 6. 纪律自报 + 迭代账

- 工具调用 ≈34/110；墙钟 ≈55m/2h。全文件直译 6 轮（probe1–6，12.1k 行 + Mathlib import，单轮 ≈2 分钟）+ axioms 轮 1 次（ax26，EXIT=0）；官方 exit-0 证明 = probe6 + ax26 共 2 轮（≤2 限额 ✓）。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；`git diff --stat` 空；未触 `lean/.lake/`（只读核名）、构建锁；未跑闸。
- 新增件全部零 sorry 零 admit；stack26 sorry 位 5（3092/6014/7871/7886/7900）与基线逐位一致，前 11,221 行逐字节一致。
- 沙箱 `/tmp/w4a/`（probe1–6 系列、ax26、rt 三检沙盒）留存备查；本目录留 `kit-w4a-ejrcfjd.diff` + `block-w4a.lean`（块终态）+ `ax26_out.txt` + `probe6_out.txt` + 本 DELIVERY.md。
- 迭代账（要点）：63→30→14→4→2→0 errors 六轮；主因依次为 ① iterate 语义互换（见 §4f-a）、② `param_nodeEE/nnFwd` 多支析构、③ `Prod.swap` rw-不匹配（show-归一修）、④ 显式 pair 实例化的 beta-不匹配（beta-clean 重申修）、⑤ `Prod.mk.injEq.mp` 非项级常量（改 `congrArg Prod.fst/snd`）、⑥ `rcases rfl` 消费假设（改 `hmemD/hmemDsw` 显式供证）、⑦ image-rfl 目标 lambda-redex（show-beta 修）、⑧ faceIter 方向（goal 侧 `← ` / hyp 侧正向）。
- **未做件（记账）**：`faceCycleParam_p35` 几何 discharge（W4b 主目标，§4.1）、`COVEX_OF_LOFA_HALF_CIRCLE_p35`（§4.2）、`HAFL_RED/LOCALIZE` 等 W3 系件之 public 化整理（无下游需求，未动）。
