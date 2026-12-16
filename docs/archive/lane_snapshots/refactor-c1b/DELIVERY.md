# refactor-c1b — 理论巨文件按声明边界拆分（LocalConcl / Hypermap / TameLp）

- Lane: `refactor-c1b`
- Base: `004237b6` (branch `main` at dispatch time; note main has since moved to `42812b30` — apply against `004237b6`)
- Worktree: `/tmp/refactor-c1b` (detached at `004237b6`)
- Date: 2026-11-28
- Patch: `patch.diff` (4.1 MB, 10 files, `-M`), `git apply --check` on a fresh `004237b6` checkout = **RC 0**

## 结论

3/3 文件全部拆分成功，0 跳过。原模块名不变（shim），下游 import 零改动。
验收探针 `#print axioms Kepler.Assembly.textCapstone` = **`[propext, Classical.choice, Quot.sound]`**（RC 0）。

- 新增模块 **7** 个：`Kepler.Text.Hypermap.{Part01,Part02}`, `Kepler.Text.LocalConcl.{Part01,Part02,Part03}`, `Kepler.Text.TameLp.{Part01,Part02}`
- 修改 3 个文件（仅变 shim）：`Kepler/Text/{Hypermap,LocalConcl,TameLp}.lean`
- 声明/陈述/证明体零改动（唯一文本级差异 = 14 处 `private` 标记删除，见 §4）
- 编译产物目录 `$OUT` = `/tmp/refactor-c1b-out`（日志 `/tmp/refactor-c1b-out/logs/`）

## 1. 拆分布局

| 原文件 | 原行数 | Part | 新文件行数 | 原文件行区间 (1-based, body) |
|---|---|---|---|---|
| `Kepler/Text/Hypermap.lean` | 12,339 | Part01 | 7,655 | 656–8296 |
| | | Part02 | 4,060 | 8297–12338 |
| `Kepler/Text/LocalConcl.lean` | 16,068 | Part01 | 4,880 | 533–5365 |
| | | Part02 | 5,584 | 5366–10898 |
| | | Part03 | 5,220 | 10899–16067 |
| `Kepler/Text/TameLp.lean` | 10,980 | Part01 | 6,238 | 57–6266 |
| | | Part02 | 4,742 | 6267–10979 |

shim 行数：`Hypermap.lean` 656（原 docstring 647 行 + 6 imports + 2 part imports）、
`LocalConcl.lean` 529（docstring 490 + 35 imports + 3 part imports）、
`TameLp.lean` 53（docstring 35 + 15 imports + 2 part imports）。

每个 Part 的 preamble = 原文件 import 块（逐行复制）+ 文件级 state：
- Hypermap: `namespace Kepler.Text`
- LocalConcl: `set_option maxHeartbeats 5000000` + `namespace Kepler.Text` + `open Kepler.Geom Set Classical`
- TameLp: `namespace Kepler.Text.TameLp` + `open Kepler.Geom` / `open Kepler.Text.Fan` / `open Classical`

Part k>1 追加 `import Kepler.Text.<Name>.Part{k-1}`。每个 Part 以 `end <namespace>` 收尾。
文件级 `variable`（TameLp 6950/7653/8792 等）均在 Part02 内部原位保留，无需复制到 preamble。
Hypermap 的 section/namespace 块（`section Res`、`namespace PermutesEq` 等）均整体落在某个 Part 内，无跨边界 section。

## 2. 边界选择依据

**Hypermap（最干净，优先做）**：边界 = 原 8295 行 `end Hypermap` 之后 / 8297 行
`/-! ## 面集合（hypermap.hl:10003–10276）` 横幅之前。两侧都是顶层（仅 `namespace Kepler.Text` 打开）。
全文件仅 1 条 `private`（`symm_pow_succ_symm_apply`，原 9259 行）且位于 Part02 → **零 private 提升**。

**LocalConcl**：全文无 section / 无内层 namespace（只有 `namespace Kepler.Text` 一层），
边界只能落在声明边界上，取两处 `/-!` 物料化横幅（横幅随其后的声明一起移动）：
- 5366 行 `/-! ### SCS_6I1 hexagon chain upshift`（其下 `theorem SCS_6M1_IMP_SCS_6T1` @5378）
- 10899 行 `/-! ### LA14 + LA37 + LA17 materialization capstones`（其下 `theorem la14_capstone_w1` @10951）

跨边界 private 检查（脚本 `privchk.py`）：50 条 private 全部声明在 4000 行以前，
且 **0** 条在 5000 行之后被引用 ⇒ 任一 ≥5000 行的边界都无 private 穿越。

**TameLp**：边界 = 原 6266 行 `end HypermapTypeBridge` 之后 / 6267 行
`/-! ## 9. MQMSMAB 装配章（tame/ssreflect/MQMSMAB-compiled.hl …）` 横幅之前。
该点两侧无 section 打开、无 variable 泄漏（各 section 均在 6266 前 `end`）。

## 3. 编译结果（岛协议，严格串行，每时刻本车道 ≤1 个 lean，全部 `nice -n 19`）

| target | RC | errors | warnings |
|---|---|---|---|
| `Kepler/Text/Hypermap/Part01.lean` | 0 | 0 | 31 |
| `Kepler/Text/Hypermap/Part02.lean` | 0 | 0 | 23 |
| `Kepler/Text/Hypermap.lean` (shim) | 0 | 0 | 0 |
| `Kepler/Text/LocalConcl/Part01.lean` | 0 | 0 | 708 |
| `Kepler/Text/LocalConcl/Part02.lean` | 0 | 0 | 3,727 |
| `Kepler/Text/LocalConcl/Part03.lean` | 0 | 0 | 5,072 |
| `Kepler/Text/LocalConcl.lean` (shim) | 0 | 0 | 0 |
| `Kepler/Text/TameLp/Part01.lean` | 0 | 0 | 289 |
| `Kepler/Text/TameLp/Part02.lean` | 0 | 0 | 122 |
| `Kepler/Text/TameLp.lean` (shim) | 0 | 0 | 0 |

（warning 全部为原文件既有的 deprecation / unused-variable / `declaration uses 'sorry'` 类，未新增 error。）

## 4. private 提升清单（14 条，全部在 TameLp Part01）

这些 private 声明被 Part02 引用，Part01/Part02 分属不同模块，私有名不可跨模块访问 ⇒ 删 `private`
（名字不变，同 namespace `Kepler.Text.TameLp` 内无同名冲突：文件内 decl 名多重集无重复，
全 Kepler 树 `rg -l -w <name>` 只命中 `Kepler/Text/TameLp.lean`）：

| # | 名字 | 原行号 |
|---|---|---|
| 1 | `p6g_fullySurrounded_conforming` | 1325 |
| 2 | `wk_setSum_congr` | 1557 |
| 3 | `wk_ee_eq_setOfEdge` | 1573 |
| 4 | `wk_sigmaFan_congr` | 1580 |
| 5 | `wk_azimInFan_eq_azimDart` | 1591 |
| 6 | `wk_estd_dist_le` | 1652 |
| 7 | `wk_f_surr_tauFun_eq_tauVEF` | 1694 |
| 8 | `wk_face_mem_faceSet` | 1722 |
| 9 | `wk_fan3` | 1888 |
| 10 | `wk_dtame4` | 2153 |
| 11 | `wk_dtame5` | 2156 |
| 12 | `wk_dtame6` | 2159 |
| 13 | `taylor_cos_lo` | 3320 |
| 14 | `two_le_norm_of_mem_ballAnnulus` | 4110 |

Hypermap / LocalConcl：**0 条**提升。
Part01/Part02 各自剩余 `private` 行数：TameLp 72 / 124（原 210 = 196 + 14）。

## 5. 不变量（机器校验，脚本在 `/tmp/refactor-c1b-tools/verify.py`）

对每个文件逐项 PASS（`RESULT PASS`）：

1. **文本恒等**：原件 body 的非空行序列 == 各 Part body 拼接的非空行序列
   （Hypermap 10,872 行；LocalConcl 15,223 行；TameLp 10,253 行）。
   唯一允许的归一化 = §4 的 14 处行首 `private ` 删除。`namespace`/`end`/`section` 行本身也在比较内
   ⇒ 命名空间嵌套逐行相同。
2. **声明名多重集**：`(kind, name)` 计数完全相同 — Hypermap 681、LocalConcl 185、TameLp 485
   （含 private；public-only 分别 680 / 135 / 275。与工单口径 679 / 137 / 280 的差为 decl-kind
   正则口径差：本计数器含 `abbrev/opaque/class/instance/structure/inductive` 且含 private）。
3. **import 闭包**：shim 的 import 列表 == 原 import 块 + 各 Part
   （Hypermap 6+2、LocalConcl 35+3、TameLp 15+2）。
4. **禁造检查**（shim+parts 合计 vs 原件）：`sorry` 0/0、130/130、7/7；`axiom ` 0/0、23/23、0/0；
   `native_decide` 0/0、0/0、1/1；`admit` 0/0、1/1、0/0 —— **全部相等，无新增**。
   （注：LocalConcl/TameLp 的部分 `sorry`/`axiom` 字样位于文件头 docstring，随 docstring 进 shim；
   body 内的计数差额与此一致。）
5. **shim 无声明**：三个 shim 中 `^(theorem|lemma|def|…|section|namespace)` 命中数 = 0。
6. **文件头 docstring 逐字节相同**：`diff <(git show HEAD:<file> | head -N) <(head -N <shim>)` 三者 IDENTICAL
   （N = 647 / 490 / 35）。
7. **patch 可应用**：在干净的 `004237b6` worktree 上 `git apply --check` = RC 0（`a/lean/... b/lean/...` 头，无 rename）。

## 6. 验收探针

探针文件（worktree 内临时文件，跑完已删除）：`import Kepler.TextCapstone` +
`import` 三个 shim + `#print axioms Kepler.Assembly.textCapstone` + 6 条代表性 `#check`。

- **改动前基线**（`$OUT` 为空、全走 MAIN olean）：`'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **改动后最终**（`$OUT` 优先）：`'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]`，RC 0
- 代表声明（FQN 与类型均不变）：
  - `@Kepler.Text.res : {α : Type u_1} → [DecidableEq α] → (α → α) → Finset α → α → α`
  - `@Kepler.Text.Hypermap.edge : {α : Type u_1} → [inst : DecidableEq α] → Kepler.Text.Hypermap α → α → Set α`
  - `@Kepler.Text.orbitMap : {α : Type u_1} → Equiv.Perm α → α → Set α`
  - `Kepler.Text.la34_capstone_w1 : (∀ (s : Kepler.Text.ScsV39) (k : ℕ) (w : ℕ → Kepler.Geom.V3), …`
  - `Kepler.Text.TameLp.MQMSMAB : ∀ (V : Set Kepler.Geom.V3), Kepler.Text.TameLp.Contravening V → …`
  - `Kepler.Text.TameLp.taylor_cos_lo : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → 1 - t*t/2 + … ≤ Real.cos t`（提升后 Public 可见）
- Part 编译过程中文件内既有 `#print axioms` 也照旧输出：全部 `[propext, choice, Quot.sound]`
  （如 `la34_capstone_w6`、`la18_capstone_w6`、`la6_capstone_w{1..6}`、`localconcl_wire_capstone_w{1,2}`…）。

## 7. 环境说明（重要，供复现）

- **踩到 AGENTS §7.1-19（LEAN_PATH 首 entry 独占解析）**：`$OUT` 一旦含 `Kepler/` 顶层目录，
  所有 `Kepler.*` 只在该 entry 解析，于是 `import Kepler.Text.LocalAuto1` 直接报
  “object file '/tmp/refactor-c1b-out/…' does not exist”。解法按章程：把主干
  `$MAIN/.lake/build/lib/lean/Kepler/` **整树复制**进 `$OUT/Kepler/`
  （`rsync -a`，868 个 olean，1.7 GB；`find $OUT/Kepler -type l | wc -l` = **0**，无软链），
  再在其上覆盖编译新 olean（最终 875 个 = 868 + 7 个新 Part）。
- 主仓 tracked 文件零改动；所有写操作在 `/tmp/refactor-c1b` 与 `/tmp/refactor-c1b-out`。
- 未使用 `lake build` / `auto_gate.sh` / 全树构建；只 `lean -o` 单目标串行。
- 期间机器上另有车道 `refactor-b3` 的 1 个 lean 进程（`refactor-b3-out`）；本车道自身始终 1 个，
  编译前均过内存守卫（lean RSS ≤12 GB ∧ pressure <2），全程 pressure 1。

## 8. 产物

- `patch.diff` — `cd /tmp/refactor-c1b && git add -A && git diff --cached -M > …/patch.diff`
- `DELIVERY.md` — 本文件
- 新模块 7 个；改动文件 3 个（均只留 docstring + imports）
- `$OUT` = `/tmp/refactor-c1b-out`（`Kepler/` 下 875 olean = 原 868 + 7 个新 Part；`logs/` 下 10 份编译日志）

## 9. 跳过项

无。三个文件均已拆分并通过编译 + 探针。未做任何陈述/定义/证明体改动。
