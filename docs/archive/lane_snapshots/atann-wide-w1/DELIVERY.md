# DELIVERY — lane `atann-wide-w1` (2026-11-30 → 2026-12-01 收线)

**任务**：Lean 侧 checker `AtanN` 补 |t|>1 倒数分支（用户 2026-11-30 明批「AtanN |t|>1
倒数分支：发」）。工具链 Lean 4.32.2；主仓 tracked 零改动（patch 外）；产物在本目录。

## 0. 一句话

`AtanN` 宽节点 + `Sound` tag-11 通道 + NLI6 发射器 wide 选择全部落通：**4.32 岛
rc=0、全部新审计标准三、parity 17/17 逐位 diff=0、真实条目（T11 B-farm
`4887115291` 角 cell，atan arg ∈ (1.6,1.9)）端到端叶 kernel PASS
（`wideCheck` = decide+kernel [propext]，pass 定理 std-3）、T11Pilot Leaf69 与
C549CornerLeaf 双回归 rc=0 标准三**。patch apply-check 全绿（9 hunk，`@@` 头，
双侧 `a/… b/…`；AtanN/Sound 0-deletion 纯新增 +708；AlignKit 3 行强制重写见 §4）。

## 1. 落库内容（patch.diff，相对 HEAD `bc253fe1`）

| 文件 | 变化 | 内容 |
|---|---|---|
| `lean/Kepler/Text/TaylorSecond/NLI6/AtanN.lean` | **+640/−0 纯新增** | 宽节点全家：有理 π/2 包络 `qHalfPiLoR/qHalfPiHiR` + `halfPi_memR`（`Real.pi_gt_d20/pi_lt_d20`，kit `half_pi_mem` 同款本地重证）；奇延拓 `atanNLo_neg/atanNHi_neg` + 负半轴窗 `atanNHi_le_arctan_of_nonpos`/`arctan_le_atanNLo_of_nonpos`；`toQ_le_false` + cast 助手；四分支点包络 `atanPtLoQR/atanPtHiQR`（kit `atnPtLo/atnPtHi` 镜像）及全数线 soundness；宽值括号 `atanValueWide` + **无侧条件** `atanValueWide_mem`；second 通道通用帽 `atan_second_sq_le20/atan_second_abs_le_rat20`（13/20 ≥ 3√3/8）、`atan_second_abs_le_inv20`（2|t|/(1+t²) ≤ 1 无 |t|≤1 限制）、`atan_second_abs_le_tight`（从 `atanSecond_mem` 抽取的核心）；`atanWideBQR`（kit `atnWideB` 镜像，R≤1 取 min(紧界,13/20)，R>1 取 min(1/(1+r2),13/20)）；`atanSecondWide(Raw)` + `atanSecondWide_mem`（无侧条件）；宽盒 `atanBoxWideOfC/atanBoxWideOfB`（无侧条件，value 槽复用 `piWide`）；数据步 `dAtanWide` + **`stepAtanNWide`**（tag-11 对应 `stepAtanN`）。既有声明零改动（8 条旧 `#print axioms` 输出逐字节不变）。 |
| `lean/Kepler/Text/TaylorSecond/NLI6/Sound.lean` | **+68/−0 纯新增** | `evalStep`/`stdStep` 各加 **tag `11`** 分支（`dAtanWide`，无 OK 门——宽盒全区间 sound）；新定理 **`stdStep_sound_atanW`**（`op ≤ 6 ∨ op = 10 ∨ op = 11` 三路析构 agreement；`stdStep_sound_atan` 原样保留）。窄 tag-10 语义零变化（既有证书无 tag-11 节点，kernel replay 逐字节同路径）。 |
| `lean/Kepler/Text/TaylorSecond/NLI6/T11Pilot/AlignKit.lean` | 3 行强制重写 | 见 §4。 |

## 2. Soundness（车道侧证据；编排者亲验抽样待办）

* 新审计 8 条（AtanN）+ E2E 叶 2 条 = 全标准三或更弱（`wideCheck` 仅 `[propext]`）；
  0 `sorryAx` / `native_decide` / `Lean.ofReduceBool`（日志 grep 计数 0）。
* 全部 kernel-reducible：宽节点数据层只用 `Int`/`Nat`/`Bool` 原语（QR 偏移分母
  对 + `roundQI`），`decide +kernel` 可完整重放（E2E 叶实测）。

## 3. Parity（B4 四检同款纪律）

**17/17 盒 逐位 diff=0**（`out/parity_lean.txt` vs `out/parity_python.txt`，
`work/parity_wide.{lean,py}`）：覆盖 1.009 边界点（taum+mud/flat max_arg）、双符号、
跨零、跨 ±1、条目盒维 [4, 6.3504]、窄盒（[1/4,1/2]、[−1,0]、[−1/2,1/4]）、
1.833 点（4887115291 max_arg）。列 = `atanValueWide` lo/hi ↔ `atn_pt_lo/atn_pt_hi`、
`atanWideBQR` ↔ `atn_wide_b`。注意：parity 盒字面量必须用 QR 偏移分母约定
`⟨n,d⟩ = n/(d+1)`（首轮 diff≠0 即此坑，已修）。

## 4. AlignKit 强制接线的声明（唯一非纯新增 diff）

`Sound.evalStep/stdStep` 新增 tag-11 后，`T11Pilot/AlignKit.lean` 的四个
tag 枚举点被强制扩展（否则 T11Pilot 链无法对 patched 树重编——验收要求 ⑥）：
`fStepS`/`fStepPS` 各加 `| 11 =>`（同 atan 函数）、`fStepPS_eq_fStepS` 的 rcases
12→13 路 + 1 bullet、`sStepOf_f` 加 tag-11 case 并把通配 `k+11` 移到 `k+12`。
**定理陈述零变化**；rc=0；3 行删除即此。T11Pilot pilot 叶全部不含 tag-11 节点，
其 kernel replay 语义零变化（Leaf69 实测 rc=0）。

## 5. E2E GO（真实条目）

* **条目**：T11 B-farm `4887115291`（`Kepler.Text.mainEstimate_4887115291`，
  `main_estimate_ineq.hl:268`；dih_y_only，free 3，**max_arg = 1.833**，HOL 12 s =
  28 条 atan 阻断 B-farm 条目中最便宜者）。cheapest 首选的 taum+mud/flat
  （max_arg 1.009）需要重建 mud/flat AST，不在本车道范围；选真实条目次便宜者。
* **cell**：角 cell x ∈ [6.25, 6.3504] × [4, 4.05]² × {9.0601} × {4}²（精确 QR；
  该 cell 上 atan arg ∈ (1.6, 1.9)，wide 分支必触发）。
* **结果**：89 节点 DAG（1 atn → tag 11）、Python 侧 slack +0.804；
  `decide +kernel` rc=0（9.49 s / 6.20 GiB）；`wideCheck` [propext]、
  `thm4887115291_cell_pos` std-3。发射器 `work/emit_wide_leaf.py`：tag 11 选择 =
  max(|Ic|)>1 ∨ max(|Ib|)>1，tag-11 节点强制双侧 uniform-wide 括号（与 Lean
  tag-11 语义逐位一致）；镜像 = 主仓 `jet6_v2`（post-B4 宽版）。
* 边界说明：叶证明的是**发射 DAG 实函数** `dihX − 7/4` 在该 cell 上正——到
  `Kepler.Text.dihY` 的恒等桥与全盒覆盖/对账（StmtBridge/AlignP/CoverTree 模式）
  是 B-farm 直发工单的下一步，不在本车道（与 C549/T11 pilot 首叶同口径）。

## 6. 回归（验收 ⑥）

* **T11Pilot Leaf69**：patched 树重编 rc=0 / 0 error（35.61 s / 6.72 GiB），
  kernel replay 不变。
* **C549CornerLeaf**（mv2 快照件）：rc=0 / 0 error（261.94 s / 7.47 GiB），
  `c549_corner_leaf_pass` std-3。
* patch 0-deletion 核查：AtanN/Sound 内容 0 删除；`git apply --check` PASS；
  主仓 tracked 仅既有 ` M docs/priority-queue.md`（本车道未触碰）。

## 7. 交付对账：AtanN wide 解锁了哪些条目（对照 pilot CALIBRATION §4.1）

宽分支解锁 **28/48 条 open B-farm + 35/35 条 `7550003505` 模板族**（=63 条）：

| 类别 | 解锁数 | max_arg 范围 |
|---|---:|---|
| `taum_only`（17 rem 中 14 条 atan 阻断） | **14** | 1.009–6.069 |
| `taum+mud/flat_term2` | **10**（全部） | 1.009 |
| `dih_y_only` | **4**（含本车道 E2E 的 `4887115291`） | 1.009–1.833 |
| `7550003505` 模板族 | **35**（全部） | ≤ 6.591 |

窄通道 20/48（4 taum_only + 1 dih_y 已可行 + 15 无 atan 条目）与 taud/poly 类
不受影响（窄 tag-10 零变化）。叶级成本口径：宽值端点含 π/2（21 位有理）+ 1/q
上的 17 阶 Taylor，与窄通道在 |arg|≤1 时同量级；E2E 叶实测 9.49 s（vs 窄 T11 叶
均值 ~37 s @149 节点——本叶 89 节点）。

## 8. 环境与注意事项（给后续车道）

* **池**：`/tmp/atann-wide-w1/pool432` = repo `.lake-432` 克隆 + shadow 符号链接
  清除（0 symlink）。**repo `.lake-432` 的 NLI6 链 olean 整体 stale**（998df1ec
  dedup 后无人重编）——本车道已按依赖序在车道池内重编 Wt0MatanData→Jet6→Sem→
  AtanN→Steps→Sound→…；后续 4.32 NLI6 车道须自带重编或复用本车道池。
* kit 依赖：`QitnpeaKit6.olean`/`QitnpeaTaylor6.olean` 从 `atn-box-wide-w1` 池
  复制式带入（B4 闸件）。
* 环境脚本/队列：`work/env432.sh`、`work/compile432.sh`（guard + PPID 自检）、
  `work/queue{1,2,3}.sh`；日志在 `logs/`（queue1/2/3 + 0X_AtanN 轮次）。
* 发射器注意：`sys.path` 顺序必须让**主仓** `jet6_v2`（宽版）压过 c549 车道旧拷贝
  （`assert 'c549-invguard' not in jet6_v2.__file__` 已内置）；`expr.py` 来自
  c549 车道。QR 盒字面量 = 偏移分母约定。

## 9. 验收对照

| 验收项 | 结果 |
|---|---|
| patch apply 全绿 | PASS（HEAD `bc253fe1`） |
| 4.32 岛 rc=0 | AtanN 27.5 s / Sound 11.9 s / 全链 19 件全 rc=0 |
| 新定理 axioms 标准三 | 车道侧 10 项新审计全 std-3（编排者亲验抽样待办） |
| parity 表 diff=0 | 17/17 |
| E2E 宽盒叶 kernel PASS | `4887115291` 角 cell，`wideCheck` decide+kernel rc=0 |
| 回归两项绿 | Leaf69 rc=0 + C549CornerLeaf rc=0 |
| 交付对账 | §7（28+35 清单） |

## 10. UNRESOLVED / 移交

* 编排者亲跑 `#print axioms` 抽样（本报告为车道侧输出）。
* `taum+mud/flat` 条目（max_arg 1.009×10）的真实叶发射需重建 mud/flat AST
  （B-farm 直发工单）。
* 4887115291 叶的 `dihY` 恒等桥 + 全盒覆盖 = B-farm 直发下一步。
* `emit_7881254908.py`（t11 pilot 快照内）指向 c549 车道旧 `jet6_v2`，B-farm
  复用时应换主仓镜像（同 §8 注意）。
