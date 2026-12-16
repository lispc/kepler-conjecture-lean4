# DELIVERY — 车道 `yobimpp-w1`

目标（工单）：真证锥内 sorry `Kepler.Text.YOBIMPP_p32`（`lean/Kepler/Text/LocalAuto32.lean:1241`）
及其必需的 4M7 梯子 kit（§2.1b K7）。**判词：BLOCKED**（0 件闭、0 删除、`patch.diff` 0 字节）。
阻断点是机器实测出来的上游 `sorryAx`：`VASYYAU` / `TUAPYYU` / `WKZZEEH` 三件
（`LocalAuto1` 内 `:= by sorry`），经 `MIN_NOT_STAND_4M7` 进入
`SCS_4M7_ARROW_STAB_4M7_4M6`，再到 `YOBIMPP`。按工单「任一上游仍含 `sorryAx` ⇒ 立即交
BLOCKED，不许绕假桩、不许立壳、不许搬债」执行，未开工证明体。

| 项 | 值 |
|---|---|
| 任务给定 HEAD | `6af779c2` |
| 交付时实测 HEAD | `981d8d7c`（期间他人落库 `vpwshto-w1` `e5a06c77` + 两笔 docs；`git diff 6af779c2..HEAD -- lean/Kepler/Text/LocalAuto32.lean` **空**、源码 sha256 不变 ⇒ 本车道基线不受影响） |
| 工作副本 | `/tmp/yobimpp-w1/work/LocalAuto32.lean`，sha1 `a95040c03e8e5c7441626821f5e5f32d0074a3f1`（= 主仓文件；sha256 `385fa907…1779`） |
| 主仓 tracked 改动 | 0（交付时 `git status --porcelain` 空） |
| patch | `patch.diff` **0 字节**（无代码改动） |

---

## 1. 点名表：阻断链（逐跳机器证据）

| # | 声明 | 位置 | 状态 | 证据 |
|---|---|---|---|---|
| B1 | `Kepler.Text.VASYYAU_concl` | `LocalAuto1.lean:4922`（`sorry` 在 :4932） | **`sorry`** | `#print axioms Kepler.Text.VASYYAU_p25` = `[propext, sorryAx, Classical.choice, Quot.sound]` |
| B2 | `Kepler.Text.TUAPYYU_concl` | `LocalAuto1.lean:4883`（`sorry` 在 :4893） | **`sorry`** | `#print axioms Kepler.Text.TUAPYYU_p25` = `[propext, sorryAx, Classical.choice, Quot.sound]` |
| B3 | `Kepler.Text.WKZZEEH_concl` | `LocalAuto1.lean:4897`（`sorry` 在 :4906） | **`sorry`** | `#print axioms Kepler.Text.WKZZEEH_p25` = `[propext, sorryAx, Classical.choice, Quot.sound]` |
| K1 | `Kepler.Text.MIN_NOT_STAND_4M7_p32` | `LocalAuto32.lean:1118`（`sorry` 在 :1122） | 目标 kit，未开工 | HOL `MIQMCSN.hl:2166-2224` 证明体**实引** B1+B2+B3（`VASYYAU`/`TUAPYYU`/`WKZZEEH`，见 Evidence §E6） |
| K2 | `Kepler.Text.SCS_4M7_ARROW_STAB_4M7_4M6_p32` | `LocalAuto32.lean:1162`（`sorry` 在 :1167） | 目标 kit，未开工 | HOL `MIQMCSN.hl:2361-2440` 实引 K1（分支「全部对角 > cstab」）；#print 探针 `[propext, sorryAx, …]` |
| T | `Kepler.Text.YOBIMPP_p32` | `LocalAuto32.lean:1241`（`sorry` 在 :1244） | **目标，BLOCKED** | HOL `MIQMCSN.hl:2453-2490` 实引 K2；#print 探针 `[propext, sorryAx, …]` |

`VASYYAU_p25`（`LocalAuto25.lean:2543`）/`TUAPYYU_p25`（:2251）/`WKZZEEH_p25`（:2387）
都只是 `LocalAuto1` 三件 `_concl` 的转发体，本身 `sorryAx` 常驻。
`LocalConcl.VASYYAU_discharged`（`LocalConcl.lean:5004`）探针同样
`[propext, sorryAx, Classical.choice, Quot.sound]` ⇒ 下游没有可用替代出口。

---

## 2. 为什么不可绕（三条机械理由）

1. **`scsArrowV39` 的定义逼出这一支。** `scsArrowV39 {scs4M7} T`（`LocalAuto1.lean:805`）=
   `(∀ t ∈ T, isScsV39 t) ∧ (MMsV39 scs4M7 = ∅ ∨ ∃ t ∈ T, MMsV39 t ≠ ∅)`。
   `MMsV39 scs4M7 = ∅` 在可达闭包里没有任何已证件（见 §3/Evidence §E8）；
   于是只能走 `v ∈ MMsV39 scs4M7`。HOL 对该 `v` 做二值分裂：
   - 某对角 `dist ≤ cstab` ⇒ `MM_4M7_IMP_STAB_4M7`（**clean**）⇒ stab-diag 目标；
   - 全部对角 `cstab < dist` ⇒ **`MIN_NOT_STAND_4M7`** ⇒ `MM_4M7_IMP_MM_4M6_12/01`。
   第二支就是 B1–B3 的入口，排中律下不可跳过。
   注：`scsArrowV39` 的第二析取支是**全局**的 `∃ t ∈ S2, MMsV39 t ≠ ∅`（不绑定源 `v`），
   但全库没有无条件的目标非空件（6 处 `MMsV39 scs4M6' ≠ ∅` 全是 `XWNHLMD_MM` 条件链），
   也没有 `MMsV39 scs4M7 = ∅` 的定理（Evidence §E8.2）⇒ 两条析取支都只能走 `MIN_NOT_STAND`。
2. **`main_nonlinear_terminal_v11`（hmn）不提供这三件。** hmn（`LocalAuto1.lean:2139`）=
   `∀ id ∈ mainNonlinearTerminalV11Ids_t11, get_main_nonlinear id`，109 条
   `mainEstimate_*`（实为 `deltaY`/`yOfX` 数值估计，如 `:1894`）的合取注册表；
   `VASYYAU`/`TUAPYYU`/`WKZZEEH` 是 `VASYYAU.hl` 的独立 master，不是注册表项。
   HOL 原证也是「hmn **加** 三件 master」一起用。
3. **没有已证的替代箭头。** 全库 grep `scsArrowV39 {scs4M7}` 只命中：目标自身
   （`LocalAuto32:1164`）、其下游 `YOBIMPP_discharged`（`LocalConcl:4717`）、
   `LocalAuto1:4941/4946` 与 `LocalConcl:4886` 的 `_concl` shim（全 `sorry`）、
   以及 `LocalAuto16:419`/`LocalAuto23:420` 里作为**假设形参**的 `a21`（消费者，不是供给）。
   没有任何已证定理能供给 `{scs4M7} → {scs4M6', scs3T3, scs3M1, scs3T4}` 或其子集。

**搬债后果（为何不能「先接上再说」）**：`VASYYAU_concl` 当前**不在锥**（基线 AA 的
SORRIED 73 清单无此名，见 Evidence §E7）；把 `MIN_NOT_STAND_4M7` 接到 `VASYYAU_p25`
会让 3 条新 `sorryAx` 根新入锥（SORRIED 73→76），且 `YOBIMPP_p32` 的
`#print axioms` 仍是 `[propext, sorryAx, …]`。这正是 `f4b95c0f`（la32-arrows-w1）已否决的
「净 +24/件 搬债式」路线，本车道不重复交付。

---

## 3. 依赖实测全表（HOL 证明体实引 → Lean → `#print axioms`）

> 方法：用脚本从 HOL 证明体抽大写标识符（Evidence §E6 有逐件实引串），逐个映射到 Lean
> 声明并 `#print axioms`（`probes/probe_deps.lean`、`probe_deps2.lean`、`probe_clean.lean`，
> 用 `.lake` 已装 olean）。全表 48 个探针，除 B1–B3 外全部
> `[propext, Classical.choice, Quot.sound]`。

### 3.1 `YOBIMPP`（MIQMCSN.hl:2453）实引

| HOL | Lean | axioms |
|---|---|---|
| `FZIOTEF_TRANS` / `FZIOTEF_UNION` / `FZIOTEF_REFL` | 同名 `Kepler.Text.*` | 标准三 |
| `SCS_4M7_ARROW_STAB_4M7_4M6` | `SCS_4M7_ARROW_STAB_4M7_4M6_p32` (`:1162`) | **sorryAx（经 K1）** |
| `STAB_SCS_4M7_ARROW_3T3_3M1_3T4` | `STAB_SCS_4M7_ARROW_3T3_3M1_3T4_p32` (`:680`) | sorry（自身；clean 可达，见 §6） |
| `SCS_4M6_IS_SCS` | `SCS_4M6_IS_SCS_p29` | 标准三 |
| `PRO_EQU_ID1` / `PROP_EQU_IS_SCS` / `YXIONXL3` | 同名 `Kepler.Text.*`（LA12） | 标准三 |
| `Yxionxl2.SCS_OPP_REFL` | `SCS_OPP_REFL_fb`（FanBaseKit，已在闭包） | 标准三 |
| `YXIONXL2` | `YXIONXL2_p33`（LA33:495） | 标准三（需 `import Kepler.Text.LocalAuto33`，无环：LA33 闭包不含 LA32） |
| `K_SCS_4M6` / `K_SCS_OPP_4M6` | `K_SCS_4M6` / `K_SCS_OPP_4M6_p32` | 标准三 |
| `SCS_4M6_OPP_IS_SCS` | `SCS_4M6_OPP_IS_SCS_p32`（本文件已证） | 标准三 |

### 3.2 `SCS_4M7_ARROW_STAB_4M7_4M6`（MIQMCSN.hl:2361）实引

| HOL | Lean | axioms |
|---|---|---|
| `MIN_NOT_STAND_4M7` | `MIN_NOT_STAND_4M7_p32` (`:1118`) | **sorryAx（经 B1–B3）** |
| `MM_4M7_IMP_MM_4M6_12` / `_01` | 同名 `_p32` (`:1135`/`:1153`) | sorry（自身；依赖 clean，见 §6） |
| `MM_4M7_IMP_STAB_4M7` | `MM_4M7_IMP_STAB_4M7_p32` (`:510`) | sorry（自身；依赖 clean，见 §6） |
| `OPP_IS_SCS` | `OPP_IS_SCS_p33`（LA33:301） | 标准三 |
| `STAB_4M7_SCS` | `STAB_4M7_SCS_p33`（LA33:3401） | 标准三 |
| `K_SCS_4M7` | `K_SCS_4M7_p32` | 标准三 |
| `SCS_4M6_IS_SCS` / `PROP_EQU_IS_SCS` | 同 §3.1 | 标准三 |

### 3.3 `MIN_NOT_STAND_4M7`（MIQMCSN.hl:2166）实引

| HOL | Lean | axioms |
|---|---|---|
| `VASYYAU` | `VASYYAU_p25`（LA25:2543） | **`[propext, sorryAx, Classical.choice, Quot.sound]`** |
| `TUAPYYU` | `TUAPYYU_p25`（LA25:2251） | **`[propext, sorryAx, Classical.choice, Quot.sound]`** |
| `WKZZEEH` | `WKZZEEH_p25`（LA25:2387） | **`[propext, sorryAx, Classical.choice, Quot.sound]`** |
| `MMS_IMP_BBS` | `MMS_IMP_BBS_p28` | 标准三 |
| `BB_VV_FUN_EQ` | `BB_VV_FUN_EQ_p26` | 标准三 |
| `STR_MOD_EQ` | `STR_MOD_EQ_p25` | 标准三 |
| `SCS_4M7_IS_SCS` / `_BASIC` | `SCS_4M7_IS_SCS_p29` / `SCS_4M7_BASIC_p29` | 标准三 |
| `SCS_4M7_STAND(_OR_PRO)` / `K_SCS_4M7` | `SCS_4M7_STAND_p32` / `SCS_4M7_STAND_OR_PRO_p32` / `K_SCS_4M7_p32` | 标准三 |

### 3.4 `SCS_4M7_SLICE_*` / `STAB_SCS_4M7_ARROW_*` 实引（clean 侧）

`LKGRQUI_krnl`、`SCS_HALF_SLICE_IS_A_SCS_p35`、`SCS_SLICE_SYM_p35`、`BASIC_HALF_SLICE_STAB`、
`D_HALF_SLICE`、`SCS_K_D_A_STAB_EQ`、`SCS_DIAG_SCS_4M7_02/13_p33`、`STAB_4M7_SCS_p33`、
`SET_EQ_DIAG_STAB_4M7_p32`、`SCS_3T4_prime_{IS_SCS,BASIC,ARROW_MM_3T4}_p29`（全线）：
**全部标准三**。`scs3T4Prime_p32` 与 `scs3T4Prime_p29` 定义体逐字相同（`LocalAuto32:159` /
`LocalAuto29:210`）⇒ 可 defeq 复用 p29 孪件。

---

## 4. 与派单/侦察的勘误（必须以机器证据为准）

| 来源 | 原文 | 实测 |
|---|---|---|
| `docs/priority-queue.md` §2.1b K7 | 「4M7 的 BB/MM 子件已证或短」 | **不成立**：4M7 的 5 条 BB/MM 子件（`:510`, `:1127`, `:1135`, `:1143`, `:1153`）全部**仍是 `sorry`** |
| 同上 K7 | EST 110–165、门「中」、可开工 | 低估：K7 的两件本身还依赖 `MIN_NOT_STAND_4M7` → **B1–B3 `sorryAx`**；且 slice 两件依赖尚 `sorry` 的 3-row prime 塔（`:373-430`，9 件）+ 3 条 prime `IS_SCS`（`:264/269/274`） |
| `text-sorry-estimates-2026-11-12.md` §(A)16 | 「外部阻塞：无」 | **不成立**：外部阻塞 = `VASYYAU.hl` master 三件（`LocalAuto1:4883/4897/4922` `:= by sorry`） |
| 同上 §(B) K6 注 | 「`VASYYAU_p25` 已证」 | 措辞误导：`VASYYAU_p25` 只是转发体，`#print axioms` 含 `sorryAx`（与 `tame-corr-w1` 判 BLOCKED 一致，queue 续 336） |
| `f4b95c0f` 落库注 | 「三箭头根债 = mnt11(farm) + **VASYYAU** + slice 孪件；净 +24/件 搬债式已否决未交付」 | **本轮实测复核：仍然成立**（VASYYAU 依旧 `sorry`，正是不许搬的那笔债） |

---

## 5. 基线证据（岛编 / 警告 / olean）

| 项 | 值 |
|---|---|
| 岛编命令（基线） | `cd lean && nice -n 19 lake env lean -o /tmp/yobimpp-w1/out/base/Kepler/Text/LocalAuto32.olean Kepler/Text/LocalAuto32.lean` |
| 基线结果 | **RC=0 / 0 error**；`declaration uses 'sorry'` = **60**（与 `f4b95c0f` 记录的 LA32 65→60 一致）；warning 总数 **81** |
| 警告直方图（6 类） | `declaration uses sorry` 60；`this tactic is never executed` 9；`'norm_num' tactic does nothing` 6；`'norm_num [h0, cstab]' tactic does nothing` 3；`push_neg deprecated` 2；`tac1 <;> tac2` 1 |
| 补丁后 | **无补丁** ⇒ 与基线逐项相同（RC=0/0 err/60 sorry/同直方图） |
| olean sha1（岛编） | `84b91a380acf8b433596642b13f4e186f74e7bd8` |
| olean sha1（安装 `.lake`） | `229dbd9127034d3dd58079e479e63e5ebb72f35a` |
| 二者关系 | **同源**：岛编日志的 60 条 sorry 行号与 `.lake/.../LocalAuto32.trace` 的 60 条**逐行相同**（247/254/…/1576），6 类警告计数也逐类相同；字节差异来自模块头元数据（岛编命令行 vs lake 构建命令行），非源码漂移。探针全部使用 `.lake` 已装 olean（即仓库权威构建） |
| 删除面 | **0 行**（无 `-` 面） |

### 5.1 闭件清单（空）

**无闭件**：0 个声明被真证，0 行 `sorry` 被删。原因见 §1–§2（BLOCKED）。
`#print axioms` 实测行只用于证明「上游已带 `sorryAx`」，不是闭件验收行：

```
'Kepler.Text.YOBIMPP_p32' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.SCS_4M7_ARROW_STAB_4M7_4M6_p32' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.MIN_NOT_STAND_4M7_p32' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.VASYYAU_p25' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.TUAPYYU_p25' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.WKZZEEH_p25' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

---

## 6. 可选后续：clean 子集（本车道不做，供编排者裁量）

4M7 簇共 13 条 `sorry`。其中 **10 条**在语法闭包上 clean（可标准三），**3 条**被 B1–B3 阻断：

- **clean 10**：`MM_4M7_IMP_STAB_4M7_p32`、`BB_4M7_IMP_4M6_12_p32`、`MM_4M7_IMP_MM_4M6_12_p32`、
  `BB_4M7_IMP_4M6_01_p32`、`MM_4M7_IMP_MM_4M6_01_p32`、`SCS_4M7_SLICE_13_p32`、
  `SCS_4M7_SLICE_13_ARROW_3T4_p32`、`SCS_4M7_SLICE_02_p32`、
  `SCS_4M7_SLICE_02_ARROW_3T3_3M1_p32`、`STAB_SCS_4M7_ARROW_3T3_3M1_3T4_p32`。
  额外前置（也是 clean、但尚 `sorry`）：3-row prime 塔 9 件（`:373-430`）+ prime `IS_SCS` 3 件（`:264/269/274`）；
  `scs3T4Prime_p32` 可用 LA29 p29 孪件 defeq 复用。
  体量估计 **300–500 行**（slice 记录恒等式是主成本），超出本车道 K7 的 450 行止损，且**不能移动
  `YOBIMPP_p32` 的 `#print axioms`**；若要做，建议单开 `yobimpp-clean-w1`，按「先 slice、再 prime 塔、
  最后装配」三段交付。
- **blocked 3**：`MIN_NOT_STAND_4M7_p32`、`SCS_4M7_ARROW_STAB_4M7_4M6_p32`、`YOBIMPP_p32`。
  正解在 `VASYYAU` 战役（`VASYYAU.hl` 2,861 行；三件合计 ~1,815 HOL 行，queue §2 已立案），
  或等 VASYYAU/TUAPYYU/WKZZEEH 任一条真证后再发本车道——梯子其余部分是机械的。

---

## 7. UNRESOLVED / BLOCKED

- **BLOCKED**：`YOBIMPP_p32`、`SCS_4M7_ARROW_STAB_4M7_4M6_p32`、`MIN_NOT_STAND_4M7_p32`（B1–B3）。
- **UNRESOLVED-1**：`VASYYAU`/`TUAPYYU`/`WKZZEEH` 的关闭归属（VASYYAU 战役 / DAG 重构裁决），
  本车道无权也不应替它选路。
- **UNRESOLVED-2**：clean 10 件是否值得单独发车（净收益 = LA32 文件级 sorry 60→50，锥面
  `sorryAx` 不变；需编排者裁量 ROI）。
- **UNRESOLVED-3**：`BASIC_OPP`（MM_4M7_IMP_MM_4M6_01 需要 `scsBasicV39 (scsOppV39 scs4M6')`）
  在 LA32 闭包内只有 `SCS_4M6_OPP_IS_SCS`、无 `BASIC_OPP` 公开件（LA16:1659 不可达）；
  clean 车道需就地补 3–5 行 `rfl` 级证明。本车道未验证其可写性（不影响 BLOCKED 判词）。

---

## 8. 给编排者的注意事项

1. **不要发「YOBIMPP 本体」的第二个车道**，除非先动 VASYYAU 家族；否则结果必然复现本判词。
2. **K7 条目请就地改账**（本车道不改 `docs/`；建议 §2.1b K7 行加 ERRATA：`MIN_NOT_STAND_4M7`
   → `VASYYAU/TUAPYYU/WKZZEEH` `sorryAx`，K7 门 = 红；EST 至少 +~180（三件 HOL））。
3. **导入建议（clean 车道照抄即可）**：`import Kepler.Text.LocalAuto33` 无环（LA33 闭包不含
   LA32，实测 `grep "import Kepler.Text.LocalAuto32"` 只命中 `LocalConcl` 与 `VASYYAU` 战役无关文件）；
   `SCS_OPP_REFL_fb`/`LKGRQUI_krnl`/`MMS_IMP_BBS_p28`/`BB_VV_FUN_EQ_p26`/`XWNHLMD_MM_p26`
   已在 LA32 现闭包，无需新 import。
4. **操作坑（新增两条，供 pit 列表）**：
   - `lake env lean` 强制输入文件在包根内：`/tmp` 下的补丁文件编译必须加 `-R /tmp/<lane>/work`，
     否则 `input file ... must be contained in root directory`。
   - 岛编 `-o` 到 `/tmp` 的 olean 与 `.lake` 装好的 olean **不会逐字节相同**（模块头元数据差异）；
     校验「同源」请比对警告行集合/直方图，不要比 sha1（本车道已实测：同源，60 sorry 行号逐行相同）。
5. **probe 纪律**：本车道全部探针走 `.lake` 已装 olean（`lake env lean <probe>.lean`），
   未装 shadow、未回灌，主仓 olean 未被触碰（`git status` 仅他人 docs 改动）。

---

## 9. 产物清单

```
~/c17_backup/lane_snapshots/yobimpp-w1/
├── DELIVERY.md            (本文件)
├── Evidence.md            (探针原文 / 依赖闭包表 / HOL 实引 / 锥证据)
├── patch.diff             (0 字节 —— 无代码改动)
├── logs/
│   ├── base_compile.log
│   ├── base_setup_compile.log
│   └── warning_histogram_base.txt
└── probes/
    ├── probe_deps.lean / probe_deps.log
    ├── probe_deps2.lean / probe_deps2.log
    └── probe_clean.lean / probe_clean.log
```
