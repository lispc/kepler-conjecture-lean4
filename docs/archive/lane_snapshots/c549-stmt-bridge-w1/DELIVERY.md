# DELIVERY — `c549-stmt-bridge-w1`（C549 G5 前置：A1/A2/A3 陈述桥；零落库）

日期：2026-11-30。车道在 `/tmp/c549-stmt-bridge-w1/` 工作；交付快照
`~/c17_backup/lane_snapshots/c549-stmt-bridge-w1/`。**主仓 tracked 零改动、
不落库**；`patch.diff`（纯新增 1 文件 447 行）在 HEAD `51f6d17e`
`git apply --check` PASS。

## 0. 判词总表

| 件 | 判词 | rc | 证据 |
|---|---|---|---|
| **A3** `deltaX_ge_128`（6 arg 形 + `deltaX_ge_128_fun`） | **GO**（双工具链） | 0 | `logs/Gate436_main_r11.out` / `logs/Gate432_main_r1.out`；标准三 |
| **A1+A2 桥** `dihAtn_sq_eq_dihY` | **GO**（双工具链） | 0 | 同上 |
| **银行桥** `c549_bank_bridge` | **GO**（双工具链） | 0 | 同上 |
| **089 壳** `c549_bank_bridge_089`（`lpIneqStatement_089` 同形） | **GO**（双工具链） | 0 | 同上 |
| 独立 import 审计探针 | **GO**（双工具链） | 0 | `logs/Audit436.out` / `logs/Audit432.out` |
| `F549`/`dihAtn` ≡ `C549Align.F549`/`.dihAtn`（`rfl`） | **GO**（双工具链） | 0 | `logs/Agree436_r2.out` / `logs/Agree432.out` |

七定理 + 两 agree 全部 `[propext, Classical.choice, Quot.sound]`，0 error /
0 sorryAx / 默认 `maxRecDepth` / 无 `axiom`-`sorry`-`admit`-`native_decide` /
唯一 `set_option` = 收紧项 `autoImplicit false`。逐字输出见 `GATE.md` §1。

**一句话**：`c549_bank_bridge : (∀ x, xBoxMem x → 0 < F549 x) → ∀ y, yBoxMem y →
dihY y < 1893/1000` 已双工具链真证——G4 叶定理（A4-align 已把 `sRoot.f` 钉到同一
`F549`，本车道 `rfl` 探针复核）经 A1（`dihY` 定义级）+ A2（`atn2` 圆分支）+
A3（HOL `delta_x_pos` 移植：逐槽凹二次角下降，64 角 `norm_num`）直接喂出
`lpIneqStatement_089` 同形判据，G5 主车道零额外数学。

## 1. 交付内容（`Kepler/Text/TaylorSecond/NLI6/C549StmtBridge.lean`，447 行）

| 段 | 行 | 件 |
|---|---|---|
| 头注释 + 盒 | 1–63 | `yBoxMem`（`[2.0, 2.52]^6`，**下界写 `2.0` 与 089 语句逐字同形**，§4.4）、`xBoxMem`（`[4, 6.3504]^6`）、`xBoxMem_sq` |
| A2 | 65–87 | `c549sb_atn2_eq_arctan`（`p25w_atn2_eq_arctan` 逐字逻辑复制——4.32 池无 Part02 olean，仅改名） |
| A3 | 89–381（**293 行 ≤ 300 止损**） | `quadMin2`（HOL `lemma`/`lemma'`）、`deltaX_quad_1..6`（HOL `lemma1..6` witness 逐字）、`slot1..6`（角下降）、`corner128`（64 角 `norm_num`）、`deltaX_ge_128`（HOL `delta_x_pos` 嵌套树，63 `rcases` + 64 叶 `.trans` 链）、`deltaX_ge_128_fun` |
| 桥 | 382–412 | `dihAtn`/`F549`（`C549Align` 逐字副本）、`dihAtn_sq_eq_dihY`、`c549_bank_bridge` |
| 089 壳 | 413–440 | `c549_bank_bridge_089`（六 y + 六对盒假设 → `dihY < 1.893`，语句体与 `Kepler.Assembly.LpIneqProps.lpIneqStatement_089` 逐字一致；Assembly 不 import，G5 接线时按 def 实例化） |
| 审计 | 441–445 | 7 条 `#print axioms` |

生成器 `gen/gen_bridge.py`（整文件重发；`/usr/bin/python3 gen/gen_bridge.py
src/C549StmtBridge.lean` 幂等重造）在发射前用 sympy 强制校验：六组 HOL witness
`(a,b,c)` 分解恒等式 + 64 角值全 ≥ 128（**角最小值恰为 128，HOL 界紧**）。

## 2. 数学要点（对齐 HOL 原版）

- 原版对象：`reference/flyspeck/text_formalization/tame/Inequalities.hl:157`
  `delta_x_pos`（`delta_x ≥ 128` 于 `[4, 6.3504]^6`）+ 其 `lemma`/`lemma1..6`/
  `main_lemma`（凹二次端点下界 + 64 角枚举）。本移植 = 同一对象、同一 witness
  表达式（sympy 逐式核验）、同一 64 角下降结构；`nlinarith` 未用于下降主路
  （仅 `xBoxMem_sq` 的平方端点小步），全部显式 `(x−x0)·(a·x0+a·x+b)` 分解 +
  `mul_nonneg`。
- A2 = `p25w_atn2_eq_arctan`（Part02.lean:721）逐字（改名）；A1 = `SphereKit`
  `dihY` 定义级。桥 `dihAtn_sq_eq_dihY` = `simp only [dihAtn, dihY, dihXf, h2]`
  一发闭合（A4-align 的 `F549` 形状与 `SphereKit` 形状在 `4*x0`/`-(deltaX4)`/
  同一 `atn2` 右半平面下逐字对齐）。
- 证书单位/终止参数：纯内核 `norm_num`/`ring` 有理算术，无证书、无重放。

## 3. 双工具链预算

8 闸全绿（4.36 main/audit/agree + 4.32 main/audit/agree + 4.32 附注
`C549F549` fresh 编译 + 4.36 agree 的 `-R` 修复轮），单文件 ≤ 5.51 s wall、
≤ 5.95 GB peak RSS；`guard_wait` 每闸前置；串行 ≤1 lean；无 `lake build`/
`auto_gate.sh`/地图仪器。明细见 `GATE.md` §2。

## 4. 关键发现（供后续车道避雷）

1. **`(2 : ℝ)` 与 `(2.0 : ℝ)` 在当前 Mathlib（4.36 `fc4f59e577fe`）不 defeq**
   （`rfl` 直接 Type mismatch；`probes/VecProbeF.lean` F0）——而
   `lpIneqStatement_089` 用 `2.0`。因此 `yBoxMem` 下界必须写 `2.0` 逐字同形；
   桥接两形态需 `norm_num`/`linarith`（F2 证实 linarith 可跨）。
2. **`assumption` 可经 defeq 闭合 `![a..f] ⟨k, ⋯⟩`-形目标**（`vecCons` =
   `Fin.cons` 在字面索引上 iota-归约）——所以 089 壳的 `fin_cases` 收尾对
   2-形/2.0-形假设分别依赖数字面量一致；`Matrix.cons_val_zero` 一族 simp 在
   该目标形态上并不触发（全部分支 unused-args 警告，不影响 rc，雷区 5）。
3. **4.32 池无 `PackingAuto25/Part02.olean`**（`.lake-432` 与 port-fix 池皆无），
   Text 层模块要双工具链就不能 import Part02——本车道内联复制 A2 引理；
   `LocalAuto16/22/25` 的同名引理全是 `private`，不可 import。
4. **Lean 4 bullet 是作用域嵌套不是扁平 FIFO**：`rcases` 后同列 bullet 只关本
   bullet 体；64 叶树必须逐层缩进进子弹体（r4→r5 轮修复）。
5. baselp 两套：`c549-leaf-assembly-w1/work/baselp.txt` 的 packages 路径已陈旧
   （batteries 移至 `mathlib/.lake/packages/` 下），4.36 用
   `c549-nli6-432-port-fix-w1/work/leanpath436.txt`。
6. **`C549F549.lean`（A4 产物）在 4.32 原件直接编译通过**（rc=0 标准三，
   `logs/Gate432_f549_r1.out`）——A4-align 三件套的 4.32 面只缺池，不缺源。

## 5. 接口说明（G4/G5 对接）

- G4 叶定理应以 `hleaf : ∀ x, xBoxMem x → 0 < F549 x` 形态交付（`xBoxMem` =
  `∀ i : Fin 6, 4 ≤ x i ∧ x i ≤ 6.3504`；`F549` 与 `C549Align.F549` `rfl`，
  探针已双工具链证明），`c549_bank_bridge` 即收。
- G5 接银行：`c549_bank_bridge_089 hleaf` 的语句体与 `lpIneqStatement_089`
  逐字一致（`2.0`/`2.52`/`1.893` 全部原样），按 def 实例化即得
  `(hleaf : …) : lpIneqStatement_089`；本模块刻意不 import Assembly 层。
- 覆盖树（`c549-cover6-checker-w1` 的 `Box6`）与叶证书（G4 在飞）不在本车道
  边界内；若 G4 用 `Box6.mem` 表述盒，需要一个 3 行桥
  （`Box6.mem` → `xBoxMem` 的逐分量端点比较，QR 端点 4 与 6.3504 均可精确）。

## 6. 交付物

| 路径 | 内容 |
|---|---|
| `patch.diff` | 纯新增 `lean/Kepler/Text/TaylorSecond/NLI6/C549StmtBridge.lean`（447 行）；`git apply --check` PASS @`51f6d17e` |
| `GATE.md` | 逐定理 axioms 原文、编译表、静止检查、环境 |
| `src/C549StmtBridge.lean` | 编译输入原件（= patch 内容 = 两池 staged 副本，sha256 一致） |
| `probes/C549StmtBridgeAudit.lean` | 独立 import 审计探针（双工具链同一文件） |
| `probes/F549Agree.lean` | F549-agreement `rfl` 探针（双工具链同一文件） |
| `probes/VecProbeF.lean` | `2` vs `2.0` 非 defeq 的最小展示件（§4.1 证据） |
| `gen/gen_bridge.py` | sympy 校验 + 整文件发射器（幂等） |
| `compile.sh` | 双工具链岛协议编译脚本（guard_wait 内嵌） |
| `logs/` | 全部 19 轮编译的 rc/wall/RSS + 完整 error/warning/axioms 输出 |
| `SHA256SUMS` | 全交付物哈希；`find -type l` = 0 |

## 7. UNRESOLVED

1. **零落库**：模块仍只在车道池/快照；`patch.diff` 纯新增、apply-check PASS，
   落库由编排者裁决（依赖面仅主仓 tracked 的 `Kepler.Text.SphereKit`）。
2. G4 叶定理尚未在飞落地（另车道）；本桥的 `hleaf` 形态即对接规格（§5）。
3. 4.36/4.32 双侧各余 `unusedSimpArgs` 风格警告（雷区 5：不影响 rc），未清理。
