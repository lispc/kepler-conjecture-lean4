# DELIVERY — 车道 `ejrcfjd-w3b-w3` — EJRCFJD 链 W3b（切片扇 II：切片 FAN 章 + HAFL 条件合装 + 残差定尺）

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack23.lean`（10,221 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack24.lean`（10,443 行 / **5 sorry 位不变**）+ `kit-w3b-ejrcfjd.diff`（230 行，单 hunk `@@ -10219,3 +10219,225 @@`，末尾追加 222 行 / **9 件**）
- 自报预算：**工具调用 ≈48/110（未触顶）；墙钟 ≈1h/2h（未触顶）**
- 纪律：主仓 tracked 零改动；收工 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（未删未动）；零 lake 子命令；未触 `lean/.lake/`；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19` 单进程串行（全文件直译 6 轮 + axioms 轮，每轮 ≈1.5–2 分钟）；零 `open Classical` 新增；零 native_decide；**9 件全部零 sorry 零 admit**（axioms 实测背书，见 §2）。

## 0. 形态裁定（重要）

W3a 交接 §4.2 指明：忠实全扇世界（对角两端 3 邻点、`hEE2` 不成立）才是本波的主战场。本波全部 **9 件均在全扇层闭出、零 2-正则前提**：核心件 `FAN_V_PRIME_E_PRIME_p35` 的唯一天体学供给是面轨道的 `ff` 步进（W3a 已落的 `fvStep_p35`，它不吃 `hEE2`）——即 w3a 记账的"忠实全扇形态"在 FAN 章已兑付。`ff` 面 kit（两个 `FACE_MAP_*`）的 sector-placement 前提仍由半圈分析（W3b2 深水）供给，见 §4。

## 1. landed 内容（`kit-w3b-ejrcfjd.diff`，插入 stack23 文件末尾）

| 件 | 类型 | 内容 |
|---|---|---|
| `dartsOfHyp_ends_V_p35` | public | 载体 dart 两端入 `V`（`ord_pairs` 支走 `⋃₀ E ⊆ V`，`self_pairs` 支自代；HOL `ELMS_OF_HYPERMAP_HYP` 尾段载体化） |
| `dartsOfHyp_ne_mono_p35` | public | 两端相异的 dart 对边集单调（`self_pairs` 支被 `a ≠ b` 杀掉，`ord_pairs` 支直迁）——对角 dart 上 E→E' 的升级件 |
| `FAN_V_PRIME_E_PRIME_p35` | **public（本波主件）** | **HOL `IMP_FAN_V_PRIME_E_PRIME`（WRGCVDR.hl:2780）= HAFL 章 1**：`IsHypE_p35 V E' HS` + `FAN 0 V E'` + `d ∈ dartsOfHyp_p3 E' V` ⇒ `FAN 0 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d))`。六分量全从老 FAN 限制迁移：`⋃₀ ⊆ v_prime` 的第二端供给 = `fvStep_p35`（面 dart `(a,b)` 的 `ff` 步给出 `(b,c)`，**无 2-正则、无几何**）；`Graph/fan6` 经 `ePrime` 定义回退到 `E'`；`fan7` 是 `fan7 0 V E'` 在小指标集上的逐字实例（`E'' ⊆ E'`、单点集来自 `v_prime ⊆ V`）——**切片 fan7 零新几何** |
| `FV_NCARD_GE2_p35` | public | HAFL 的 `1 < CARD fv` 步：面含 dart 与其 `ff` 后继、首分量相异 ⇒ `2 ≤ ncard`（`fvStep` + `ncard_insert_of_notMem` + `ncard_le_ncard`） |
| `HAFL_RED_p35` | **public（条件合装）** | **HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`（local_lemmas1.hl:3077）的条件合装**：给切片载体 `HS'`（`IsHypE_p35 v_prime e_prime`）+ 面 localization `HS.face d = HS'.face d`（残差 a）+ `dih2k_p3 HS'`（残差 b）⇒ `localFan_p3 (v_prime) (e_prime) (HS.face d)`。W3b2 闭掉两残差后即为全件 |
| `HAFL2_RED_p35` | **public（对称件）** | **HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`（:3742，26 行）的双面 FAN 形**：两个面 dart 各得一侧切片 FAN（HOL 的 `INSERT_COMM` 对称步载体化）；完整双 `local_fan` 结论 = 两次 `HAFL_RED_p35` 合装 |
| `HAFL_EDGE_ORD2_p35` | public | **章 3 砖块**：`hasOrders_p3 (eeOfHyp_p3 0 V E) 2`（非退化 dart 存在时）——对合性 `eeOfHyp_involution_p35`（W0）+ 换位 dart 供非平凡性；经 `IsHypE_p35` 的 edgeMap 分量即切片载体 `dih2k` 的 edge-order 合取支 |
| `vPrime_subset_p35` | public | `vPrime_p3 V fv ⊆ V`（下游 fan7 指标等处直用） |
| `ePrime_subset_p35` | public | `ePrime_p3 E fv ⊆ E` |

public 9 / private 0（全部可被下游文件直接引用——W3b2/W4 在独立文件工作，见 §4）。

## 2. axioms 实测（probes/final_ax_out.txt，stack24 + 9 条 `#print axioms`）

九件**全部 = [propext, choice, Quot.sound]**（标准三期望，零 sorryAx）：
`dartsOfHyp_ends_V_p35`、`dartsOfHyp_ne_mono_p35`、`FAN_V_PRIME_E_PRIME_p35`、`FV_NCARD_GE2_p35`、`HAFL_RED_p35`、`HAFL2_RED_p35`、`HAFL_EDGE_ORD2_p35`、`vPrime_subset_p35`、`ePrime_subset_p35`。

终态 `/tmp/LA35_stack24.lean` 无 #print，全文件直译 **EXIT=0 零 error**（probes/final_out.txt）；5 个 sorry 警告位置与基线逐位一致（3082/6004/7847/7878/7892）。

## 3. diff 校验（全 PASS）

```
APPLY-CHECK=PASS（git apply --check，沙盒路径 lean/Kepler/Text/LocalAuto35.lean）
APPLY=OK + ROUNDTRIP-CMP=IDENTICAL（实际 apply 后 cmp stack24 逐字节）
REVERSE=OK + REVERSE-ROUNDTRIP=IDENTICAL（stack24 副本反 apply 后 cmp stack23 逐字节）
```
格式：`--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/lean/Kepler/Text/LocalAuto35.lean` 双前缀，单 hunk 末尾追加（与 w3a 规范一致）。

## 4. W3b2/W4 接口交接注记（残差定尺）

**目标 1 `HAFL_CIRCLE_FORM_LOCAL_FAN_p35`（HOL 665 行）按任务书"闭不下则交工具箱 + 精确残差定尺"执行**——FAN 章 + 基数步 + 条件合装已闭，余下正是两块可独立定尺的深水：

- **残差 a（章 2，半圈轨道参数化——本链最深水）**：把切片面写成 `fv = {(w,v)} ∪ {(ITER n (rho_node1 FF) v, ITER (n+1) (rho_node1 FF) v) | ∀ m < n+1, ITER m (rho_node1 FF) v ≠ w}`（HOL :3161 `LOOP_SET_DETER_FIRTS_ELMS` 及邻域，~150 行 HOL），其定位输入即两个 `FACE_MAP_*_p35` 的 sector-placement 前提（`hEE` 三元邻点集 + `hpos/hlt` + `hnca`——w3a 交接 §4.2(b)，半圈分析从 `aff_gt ⊆ wedge_in_fan_gt` 切片前提提取）。产出后 `HAFL_RED_p35` 的 `hface` 得供。定尺：**≈300–450 行 Lean**（含 3 元 azim_cycle kit 参数化桥）。
- **残差 b（章 3，dih2k 迁移）**：`LOCALIZE_PRESERVE_FACE`（LVDUCXU.hl:460）+ `darts.card = 2*k` + 面恒等式 + face/node orders。edge order 已由 `HAFL_EDGE_ORD2_p35` 闭；`1 < CARD fv` 已由 `FV_NCARD_GE2_p35` 闭。定尺：**≈200–300 行 Lean**。
- 合计 HAFL 全件 ≈ **500–750 行 → 恰一个 W3b2 子波**（scout 原判"可拆两子波"的上半）。
- **目标 3 `COVEX_OF_LOFA_HALF_CIRCLE_p35`（HOL :3973，677 行）**：依赖 HAFL 全件 + 半圆形态 LocalFan，**须独立第二子波（W3b2 之后 / 或与 W4 并行车道）**，本波未动（记账）。

**接口要点**：
1. `FAN_V_PRIME_E_PRIME_p35` 的 `FAN 0 V E'` 前提即 `PROVE_SLICING_FAN_p35` 的结论（其 `hfan7new` 仍由切片前提供给）——W3b2 装配序：`PROVE_SLICING_FAN_p35 → FAN_V_PRIME_E_PRIME_p35 → HAFL_RED_p35`。
2. 装配载体：`HS'` 需 `IsHypE_p35 (vPrime_p3 V fv) (ePrime_p3 E' fv) HS'` 与 `d ∈ dartsOfHyp_p3 (ePrime…) (vPrime…)`——W2 的 `permOfBijOn` 机器在切片层复用（注意它原以 2-正则为前提，切片层的 nn/ff PermutesOn 需要残差 a 的轨道刻画重供）。
3. `dih2k_p3` 的 `k` 取 `(HS.face d).ncard`（`Set.ncard` 进 ℕ 经局部实例自动收缩，与 `localFan_p3` 定义逐字同构）。
4. 名字空间陷阱照旧：`FAN/fan7/Graph/fan1/fan2/fan6` 一律 `Kepler.Text.Fan.*` 限定（本波九件已全限定）。
5. W3a 的 private 轨道 kit（`fvStep_p35` 等）本波文件内复用；下游独立文件若需，请随 W3b2 的 public 化一并处理（本波新增件全 public，无此问题）。

## 5. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean FAN_V_PRIME_E_PRIME_p35 HAFL_RED_p35 HAFL2_RED_p35 FV_NCARD_GE2_p35 HAFL_EDGE_ORD2_p35 dartsOfHyp_ends_V_p35 dartsOfHyp_ne_mono_p35 vPrime_subset_p35 ePrime_subset_p35
```

## 6. 纪律自报 + 迭代账

- 工具调用 ≈48/110；墙钟 ≈1h/2h。探针 7 轮全文件直译（10.2k–10.4k 行 + Mathlib import，单轮 1.5–2 分钟）：probe1–3 迭代 + probe4 首次全净 + probe5–6（增补件）+ final_ax axioms 轮。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；未触 `lean/.lake/`、构建锁；未跑闸。
- 新增 9 件全部零 sorry 零 admit；stack24 sorry 位 5 与基线逐位一致。
- 沙箱 `/tmp/e3bw3/`（w3b_block.lean、probe1–6、ax_out、stack24_ax、rt 三检沙盒）留存备查；快照留档 `probes/`（probe1_out / final_out / final_ax_out / w3b_block.lean）+ `stack24-copy.lean`。
- 迭代账：probe1（8 err：`Set.subset` 隐参 binder 使 `hVE _` 多传参、FAN 六分量槽序 ⋃₀/Graph 在前、insert 字面量序 vs rw 模式序、`Set.ne_empty_of_mem` 本版无名、`fvFinite_p35` 隐参 V/E、`obtain ⟨u,b⟩ := d` 消失 d 后悬引用）→ probe2（ne_empty 换 `intro hcon; absurd` 栈内既有模式；htwo 改先取 `h1` 再 rw）→ probe3（余 fvFinite 隐参 + obtain 悬引用，均在 w3a 备忘录内）→ **probe4 EXIT=0 全净** → probe5（增补三件：`|>.2` 管道绑定序、ePrime obtain 需 `rfl` 代 `-`）→ **probe6 EXIT=0 终净** + final_ax（9 件 axioms）。
- **未做件（记账）**：`HAFL_CIRCLE_FORM_LOCAL_FAN_p35` 本体（残差 a+b，见 §4）；`COVEX_OF_LOFA_HALF_CIRCLE_p35`（+`…_2_p35` 合装，独立子波）；`IMP_FAN_V_PRIME_E_PRIME` 的"任意面 FF"无载体形（本波以 `fv := HS.face d` 定义实例化覆盖其链上用点）。
