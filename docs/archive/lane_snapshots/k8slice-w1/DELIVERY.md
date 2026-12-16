# DELIVERY — k8slice-w1（VASYYAU 闸族 / K8 `MIQMCSN_p32` ladder 底部）

状态：**DONE — 12/12 件标准三**（派单 A 3 + B 4 + C 5 全闭）；岛编 rc=0/error 0/sorry-decls 37→25；
合并当前 HEAD（`4f4703aa`，K7 已落库）后 rc=0/error 0/sorry-decls 30→18；根面 md5 `246e952c…` 逐字节同；
patch 已落盘且 `git apply --check -p1` RC=0（base `ecb95f82`，对 `4f4703aa` 亦 RC=0，hunk #4/#5 offset +251 = K7 落库的净增行）。

## 0. 基线与兼容

- 起点：`ecb95f82`（`b/START_HEAD.txt`、`b/LocalAuto32.lean.start`）。
- 车道期间 K7 车道落库（`6174e197`，LA32 +270/−19，37→30），主仓 HEAD 已到 `4f4703aa`。
- 本 patch 在 `ecb95f82` 生成；对 `4f4703aa` 的 LA32 `git apply -p1` **RC=0**（offset 仅来自 K7 在
  Section 7/8 的净增行，与本车道 hunks 无重叠）。合并后直编 **rc=0/error 0/sorry-decls 18**
  （`logs/merged_compile.log`），33/33 探针标准三（`logs/infile_probe_merged.log`）。
- 未触碰 K7 区（:1950-2090 原编号）与任何非本节区段。

## 1. 逐件状态（12/12 DONE，全标准三）

### A. IS_SCS 块（模板 = 本文件 `SCS_4T3_IS_SCS_p32` 的 `la32isScs_mkFunlist` 骨架）

| # | 声明 | HOL | 路线 |
|---|------|-----|------|
| 1 | `SCS_4M8_02_IS_SCS_p32` | MIQMCSN.hl:320 | `la32isScs_mkFunlist (k:=4) (d:=0.513)`；16 格 a/b 表扫描（`hdom`/`h2a`/`hble`）；card 集 ⊆`{0,2}`（`ncard+4≤6`，`(0,2)` 槽 3.62） |
| 2 | `SCS_4M8_13_IS_SCS_p32` | MIQMCSN.hl:434 | 同骨架；`3.62` 换到 `(1,3)` 槽；card 集同为 `{0,2}` |
| 3 | `SCS_3T7_IS_SCS_p32` | MIQMCSN.hl:766 | `k:=3, d:=0.2565`；9 格扫描；`hb3`(b(0,1)=3.62<4 / b(2,3)=cstab<4)；card 走 `la32ncard3` |

### B. STAB / SLICE 块（MIQMCSN.hl:3016-3207）

| # | 声明 | HOL | 路线 |
|---|------|-----|------|
| 4 | `STAB_4M8_02_SCS_p32` | MIQMCSN.hl:3029 | `STAB_SCS_p33`（=`YRTAFYH_p17` 实例）+ 新私有 `la32a_diag_4M8_02`（`diag_pair_cases_p33` 4 类扫描，diag 上 a=cstab）|
| 5 | `STAB_4M8_13_SCS_p32` | MIQMCSN.hl:3042 | 同上（`la32a_diag_4M8_13`）|
| 6 | `SCS_4M8_02_SLICE_02_p32` | MIQMCSN.hl:3075 | `LKGRQUI_p27` @ (p,q)=(0,2)；两半 = `pe (opp scs_3T7) 2`（`scsHalfSliceV39 … 0 2/2 0 = pe (opp scs_3T7) 2`，各 4 个 9 格 cell 引理 + `mk.injEq`）；HOL `{t}↦{t,t}` 重复集由目标侧 rw 收口 |
| 7 | `SCS_4M8_13_SLICE_13_p32` | MIQMCSN.hl:3207 | `LKGRQUI_p27` @ (1,3)；两半 = `pe scs_3T7 1`（`3.62` b 槽）；同上收口 |

### C. 4M8 slice/arrow 链（MIQMCSN.hl:1637-1799）

| # | 声明 | HOL | 路线 |
|---|------|-----|------|
| 8 | `STAB_4M8_02_ARROW_4M8_13_p32` | MIQMCSN.hl:1637 | `FZIOTEF_TRANS`：`YXIONXL2_p33`（opp arrow）∘ `YXIONXL3`（propEqu arrow），中项经 `← PROP_OPP_DIAG_4M8_13_p32` 改写 |
| 9 | `SCS_4M8_SLICE_13_p32` | MIQMCSN.hl:1655 | `LKGRQUI_p27` @ (1,3) on `scsStabDiagV39 scs4M8 1 3`；两半 = `scs3T4Prime2`（`bm 1 3 = cstab` 恰为半切缝）；`STAB_4M8_SCS_p33` 供 isScs |
| 10 | `SCS_4M8_SLICE_13_ARROW_3T4_p32` | MIQMCSN.hl:1784 | `FZIOTEF_TRANS` via `{scs3T4Prime2}` + `la32ARROW_3T4_prime2` |
| 11 | `SCS_4M8_SLICE_02_ARROW_3T4_p32` | MIQMCSN.hl:1792 | `FZIOTEF_TRANS` via `{scsStabDiagV39 scs4M8 1 3}`（#8 + #10）|
| 12 | `SET_STAB_4M8_ARROW_3T4_p32` | MIQMCSN.hl:1799 | `SET_EQ_DIAG_STAB_4M8_p32` + `FZIOTEF_UNION`（#11/#10 并集）+ 集合重结合（`{t}∪{t}={t}` 及 union→pair）|

新增私有引理 16 条（不计入闭件）：`la32a_diag_4M8_02/_13`；
`la32slice02M8_{cA,cB,cAhi,cBhi,half_lo,half_hi}`；
`la32slice13M8_{cA,cB,cAhi,cBhi,half_lo,half_hi}`；
`la32slice13s_{cA,cB,cAhi,cBhi,half_lo,half_hi}`。

## 2. 编译

**岛编（worktree @ecb95f82 源 + 主仓 .lake imports）**
`logs/island_compile.log`：
```
RC=0, error count=0, sorry-decls 25（起点 37 − 12 已闭）
12.23 s real / 74.64 s user / 6,236,454,912 B peak RSS
```
（`b/LEAN_PATH.txt` 记录所用 LEAN_PATH；`b/LocalAuto32.olean.island` 为产物 olean。）

**合并当前 HEAD（`4f4703aa` + 本 patch）**
`logs/merged_compile.log`：`RC=0, error 0, sorry-decls 18（30 − 12）`，14.60 s / 6.29 GB。

## 3. 探针（`#print axioms`）

- in-file 33/33 = `[propext, choice Quot.sound]`，**零 `sorryAx`**、零 `error`
  （`logs/infile_probe.log`；合并态 `logs/infile_probe_merged.log` 同）。
- 12 已闭件 + 21 消费/依赖件：`LKGRQUI_p27`、`STAB_4M8_SCS_p33`、`STAB_SCS_p33`、
  `SCS_4M8_IS_SCS_p29`、`SCS_4M8_02/13_BASIC_p32`、`K_SCS_4M8_p33`、`K_SCS_4M8_02/13_p32`、
  `SCS_DIAG_SCS_4M8_02/13_p33`、`SCS_DIAG_SCS_4M8_13_13_p32`、`YXIONXL2_p33`、`YXIONXL3`、
  `OPP_IS_SCS_p33`、`PROP_OPP_DIAG_4M8_13_p32`、`SET_EQ_DIAG_STAB_4M8_p32`、`FZIOTEF_TRANS`、
  `FZIOTEF_UNION`、`SCS_3T4_prime_ARROW_MM_3T4_p29`、`PRO_EQU_INV_p33`。

## 4. 根面

- `logs/root_probe.log`（`import Kepler.Final`；`namespace Kepler` 内打印）。
- `logs/root_print_block.log` = 前 589 行打印块，**md5 = `246e952cde4498a802ca0aabe6842d79`**，
  与基线逐字节同（尾带 `sorryAx` + 585 `native_decide` 公理，符合既有根面口径）。
- 装池由编排者做（本车道未改主仓 `.lake`）。

## 5. 纪律核对

- 删除面：`patch.diff` 恰好 **12** 条 `-  sorry`（= 已闭件数）；其余 20 条删除行全是 `-- NEEDS:` 注释。
- import 变化 **0**；禁项新增 **0**（无 `axiom`/`native_decide`/`admit`/`sorry`）；
  4 条声明保留原 `:= by` 签名行（改 `:= by exact`，陈述逐字节不变）。
- 陈述/定义零改动；未新增依赖面（全部为在库已落件）。
- 单 lean 串行（每次编译前 `guard_wait`，`GUARD_LEAN_MAX=2/GUARD_MEM_MAX_GB=20`）；并发 ≤3。

## 6. apply-check

```
$ cd ~/repos/kepler-conjecture-lean4 && git apply --check -v -p1 <snapshot>/patch.diff
Checking patch lean/Kepler/Text/LocalAuto32.lean...
Hunk #4 succeeded at 2789 (offset 251 lines).
Hunk #5 succeeded at 2842 (offset 251 lines).
apply-check RC=0
```
（在 base `ecb95f82` 上零 offset；上列为对当前 HEAD `4f4703aa` 的检查，hunk 1-3 精确命中。）

numstat（base）：`545  32  lean/Kepler/Text/LocalAuto32.lean`（+545/−32，单文件）。

## 7. 边界 / UNRESOLVED

- 本车道范围 A/B/C 全部完成；LA32 余 **25** 条 sorry（合并后 18），均为范围外：
  `MM_4M7_IMP_STAB_4M7`、`MIN_NOT_STAND_4M7`、`BB/MM_4M7_IMP_4M6_{12,01}`、
  `SCS_4M7_ARROW_STAB_4M7_4M6`、`YOBIMPP`、`MM_4M8_IMP_STAB_4M8`、`BB/MM_4M8_IMP_4M6_{23,01}`、
  `MIN_NOT_STAND_4M8`、`BB/MM_4M8_IMP_scs_4M8_02/13`、`SCS_4M8_ARROW_STEP_ONE`、
  `SCS_4M8_13_ARROW_3T7(_OPP)`、`SCS_3T7_OPP_IS_SCS`、`PROP_OPP_4M8_13`、
  `SCS_4M8_02_ARROW_4M8_13`、`SCS_4M8_02_ARROW_3T7`、`MIQMCSN`。
- 其中 `SCS_4M8_02_ARROW_4M8_13_p32` / `SCS_4M8_02_ARROW_3T7_p32` 与 3T7 链
  （`SCS_4M8_13_ARROW_3T7` → `SCS_4M8_13_ARROW_3T7_OPP` → `MIQMCSN`）是后续接续点；
  本车道已把其前置（`SCS_4M8_13_SLICE_13`、`SCS_4M8_02_SLICE_02`、4M8 stab 链）全部清成标准三。
- 无 BLOCKED 项。

## 8. 产物清单

```
~/c17_backup/lane_snapshots/k8slice-w1/
  patch.diff                        # 相对 ecb95f82；md5 98aab93a22f200c5aca5f6cfea8a491d
  DELIVERY.md / Evidence.md / STATUS.md
  b/START_HEAD.txt                  # ecb95f826b4c5a41afe108791a4cc486bbd23f34
  b/LocalAuto32.lean.start          # 起点全文（37 sorry）
  b/LocalAuto32.lean.final          # 车道终稿
  b/LocalAuto32.lean.merged_4f4703aa# 合并当前 HEAD 后的全文（18 sorry）
  b/LocalAuto32.olean.island        # 岛编 olean
  b/LEAN_PATH.txt                   # 岛编/探针所用 LEAN_PATH
  b/InFileProbe.lean / b/RootProbe.lean
  logs/island_compile.log           # RC=0/err 0/sorry 25
  logs/infile_probe.log             # 33/33 标准三
  logs/merged_compile.log           # 合并态 RC=0/err 0/sorry 18
  logs/infile_probe_merged.log      # 合并态 33/33 标准三
  logs/root_probe.log               # 根面原始输出
  logs/root_print_block.log         # 589 行打印块，md5 246e952c…
  logs/apply_check.log / merge_apply.log
```
