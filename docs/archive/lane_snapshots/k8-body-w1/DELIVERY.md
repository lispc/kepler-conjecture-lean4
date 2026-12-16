# DELIVERY — k8-body-w1（K8 MIQMCSN dichotomy 10 件）

车道：`k8-body-w1`（VASYYAU 闸族；K8 `MIQMCSN_p32` ladder 主体）
起点 HEAD：`eaa722873ac501b0ed9e8bbac8f356f1e8f1f689`（`b/START_HEAD.txt`）
工作区：`/tmp/k8body-w1-wt`（detached worktree，主仓 tracked 零改动；未 commit/未 push）
交付状态：**DONE — 10/10 件全部真证，标准三（subset）**

## 1. 逐件

| # | 声明（LA32 行号 @起点） | HOL | 路线 | 结果 |
|---|---|---|---|---|
| 1 | `MM_4M8_IMP_STAB_4M8_p32` (:1505) | MIQMCSN.hl:1521 | 模板 `la32MM_4M7_IMP_STAB`：`XWNHLMD_MM_p33`（`STAB_4M8_SCS_p33` 供 isScs/basic，`BB_4M8_IMP_BB_STAN_4M8_p32` 供 BBs，`MMS_IMP_BBS_p28` 降 MMs→BBs） | 标准三 |
| 2 | `BB_4M8_IMP_4M6_23_p32` (:2602) | :2491 | 模板 `BB_4M7_IMP_4M6_12_p32`：`la32BB_of_pt` + 16 格 `funlist_mod_p32`/`BB_VV_FUN_EQ` 逐点表扫；两表仅类 `{2,3}` 异（`4M6'.b=2*h0`），由针 `dist(v2,v3)=2*h0` 补上界 | 标准三 |
| 3 | `MM_4M8_IMP_MM_4M6_23_p32` (:2611) | :2527 | `XWNHLMD_MM_p33`（4M8→4M6'，d 相等 `le_refl`）+ #2 | 标准三 |
| 4 | `BB_4M8_IMP_4M6_01_p32` (:2619) | :2548 | 模板 `BB_4M7_IMP_4M6_01_p32` 但目标为**裸 `scsOppV39 scs4M6'`**（无 `prop_equ`）：`SCS_4M6_OPP_IS_SCS_p32` 取 `Periodic2`，`periodic2_mod_eq_p26` 归约 mod 4；两表仅类 `{0,1}` 异，针 `dist(v0,v1)=2*h0` | 标准三 |
| 5 | `MM_4M8_IMP_MM_4M6_01_p32` (:2628) | :2594 | `XWNHLMD_MM_p33` + `BASIC_OPP_p16`（opp 的 basic）+ #4 | 标准三 |
| 6 | `MIN_NOT_STAND_4M8_p32` (:2716) | :2669 | 模板 `MIN_NOT_STAND_4M7_p32`：`VASYYAU_kit` 在 str 0/2/1/3 四叶分别 pin 出 d2/d1/d2/d1；全非直叶 = `TUAPYYU_kit @0/@2` 分裂（`2*h0` 支入 d1/d2）+ `YEBWJNG_kit @1/@3` 补两条单位边入第三合取（`STR_MOD_EQ_p25` 处理 str 4≡0） | 标准三 |
| 7 | `BB_4M8_IMP_scs_4M8_02_p32` (:2727) | :2757 | 同 #2 表扫；与 4M8 表差 5 类：`{0,1}`/`{2,3}` a 更高（两 `cstab` 针）+ `{0,3}`/`{1,2}` b 更低=2（两单位针）+ `{0,2}` b=3.62（前提上界） | 标准三 |
| 8 | `MM_4M8_IMP_MM_4M8_02_p32` (:2738) | :2796 | `XWNHLMD_MM_p33` + #7 | 标准三 |
| 9 | `BB_4M8_IMP_scs_4M8_13_p32` (:2748) | :2814 | 同 #7，`{1,3}` b=3.62（前提 `dist(v1,v3)≤3.62`） | 标准三 |
| 10 | `MM_4M8_IMP_MM_4M8_13_p32` (:2759) | :2853 | `XWNHLMD_MM_p33` + #9 | 标准三 |

- 陈述/定义**零改动**（patch 中 0 条新增 `theorem`/`def`，0 条被删/改签名行）；
  无新增私有引理（复用 `la32BB_of_pt` 等既有件）。
- 依赖全部为在库已落件：`MMS_IMP_BBS_p28`、`BB_4M8_IMP_BB_STAN_4M8_p32`、
  `SCS_4M8_STAND_OR_PRO_p32`、`SCS_4M8_STAND_p32`、`h0_LT_B_SCS_4M8_p32`、
  `SCS_4M6_OPP_IS_SCS_p32`、`SCS_4M8_02/13_IS_SCS/BASIC_p32`（同文件）、
  `STAB_4M8_SCS_p33`、`BASIC_OPP_p16`、`STR_MOD_EQ_p25`、`periodic2_mod_eq_p26`、
  `VASYYAU_kit`、`TUAPYYU_kit`、`YEBWJNG_kit`、`XWNHLMD_MM_p33`。
- 禁项 0：未消费 `WGDHPPI_*` / `NOT_STR_IN_CASES_4*` / `TUAPYYU_IMP_CASES_p25` /
  `delta4_y_imp_obtuse_p22`（patch 新增行 grep 0 命中）。

## 2. 编译

**岛编（起点 base `eaa7228` 源 + 主仓 .lake imports；`lean -o` 单进程）**
`logs/compile5.log`：
```
RC=0, error count=0, sorry-decls 18 → 8（= 18 − 10 已闭）
16.21 s real / 104.80 s user / 6,392,905,728 B peak RSS（/usr/bin/time -l）
```

**合并当前 HEAD `ba7af457`（k8-arrow-w1 六件已落 + 本 patch）**
`logs/merged_compile.log`：
```
git apply -p1 patch.diff → APPLY OK
RC=0, error count=0, sorry-decls 12 → 2
17.36 s real / 108.08 s user / 6,383,501,312 B peak RSS
余 2 sorry = SCS_4M8_ARROW_STEP_ONE_p32 / MIQMCSN_p32（范围外，符合工单）
```

## 3. 探针（`#print axioms`，34 条）

- in-file 34/34：10 已闭件 + 24 消费/依赖件，全部
  `[propext, choice, Quot.sound]`（`periodic2_mod_eq_p26` 为 `[propext]` ⊂ 标准三），
  **零 `sorryAx`、零 `error`**（`logs/infile_probe.log`）。
- 合并态同 34/34（`logs/infile_probe_merged.log`）。
- 清单：`MM_4M8_IMP_STAB_4M8_p32`、`BB/MM_4M8_IMP_4M6_23`、`BB/MM_4M8_IMP_4M6_01`、
  `MIN_NOT_STAND_4M8_p32`、`BB/MM_4M8_IMP_scs_4M8_02/13`、`MIN_NOT_STAND_4M7_p32`、
  `XWNHLMD_MM_p33`、`BB_4M8_IMP_BB_STAN_4M8_p32`、`MMS_IMP_BBS_p28`、
  `VASYYAU_kit`、`TUAPYYU_kit`、`YEBWJNG_kit`、`SCS_4M8_STAND_OR_PRO_p32`、
  `SCS_4M8_STAND_p32`、`h0_LT_B_SCS_4M8_p32`、`SCS_4M6_OPP_IS_SCS_p32`、
  `SCS_4M8_02/13_IS_SCS_p32`、`SCS_4M8_IS_SCS_p29`、`SCS_4M8_BASIC_p29`、
  `SCS_4M6_IS_SCS_p29`、`SCS_4M6_BASIC`、`STAB_4M8_SCS_p33`、`BASIC_OPP_p16`、
  `STR_MOD_EQ_p25`、`periodic2_mod_eq_p26`、`funlist_mod_p32`、
  `SCS_4M8_02/13_BASIC_p32`。
- 注：`XWNHLMD_MM_p33` docstring 的「sorryAx standing」注记再次实证过期
  （探针实测标准三；与 k8-arrow-w1 `ba7af457` 的 ERRATA 一致）。

## 4. 根面

`logs/root_probe.log`（`import Kepler.Final` + `namespace Kepler` 内 `#print axioms`）：
前 589 行 = `logs/root_print_block.log`，
**md5 = `246e952cde4498a802ca0aabe6842d79`**，与基线逐字节同；
1 行 `sorryAx` + **585** 行 `native_decide`（其余为 propext/choice/Quot.sound），
符合既有根面口径。装池由编排者做（本车道未改主仓 `.lake`）。

## 5. 纪律核对

- 删除面：`patch.diff` 恰 **10** 条 `-  sorry`（= 已闭件数）；其余 23 条删除行全是
  doc-comment/NEEDS 注释/空行（逐行审计见 `Evidence.md` §D）。
- import 变化 **0**；禁项新增 **0**；`axiom`/`native_decide`/`admit` 新增 **0**；
  陈述/定义零改动。
- 单 lean 串行（每次编译前 `source ~/c17_backup/orch_guard.sh && export
  GUARD_LEAN_MAX=2 GUARD_MEM_MAX_GB=20 && guard_wait`）；并发 ≤1；无 `lake build`。
- 并行边界：只动 :1505 与 :2590-2770（dichotomy 区）；未碰 k8-arrow-w1 区
  （:964 / :3090-3170）——patch 5 个 hunk 全部落在 `1501..2762` 区间。

## 6. apply-check

```
$ cd ~/repos/kepler-conjecture-lean4 && git apply --check -v -p1 <snapshot>/patch.diff
Checking patch lean/Kepler/Text/LocalAuto32.lean...
Hunk #1 succeeded at 1512 (offset 11 lines).
Hunk #2 succeeded at 2616 (offset 11 lines).
Hunk #3 succeeded at 2829 (offset 11 lines).
Hunk #4 succeeded at 2979 (offset 11 lines).
Hunk #5 succeeded at 3062 (offset 11 lines).
apply-check RC=0
```
（patch 相对 base `eaa7228`；对当前 HEAD `ba7af457` 亦 RC=0，5 hunk 统一 offset +11 = k8-arrow-w1 的 :964 回填行数，无冲突。）

numstat（base）：`324  33  lean/Kepler/Text/LocalAuto32.lean`（+324/−33，单文件）。

## 7. 边界 / UNRESOLVED

- 本车道 10/10 完成；LA32 余 **2** 条 sorry（合并 `ba7af457` 后）：
  `SCS_4M8_ARROW_STEP_ONE_p32`（MIQMCSN.hl:2874）与 `MIQMCSN_p32`（:3436）——均为车道范围外，
  但本车道已把其全部前置（4M6'/opp 4M6'/4M8_02/4M8_13 的 BB/MM twins + stab 非空）清成标准三。
- UNRESOLVED：无。
- 未做：装池（oleans 交编排者）；pq §1/§8 更新（编排者职责）。

## 8. 产物清单

```
~/c17_backup/lane_snapshots/k8-body-w1/
  patch.diff                              # 相对 eaa7228；md5 5900aece4b45fb29998ed5969aaee805
  DELIVERY.md / Evidence.md / STATUS.md
  b/START_HEAD.txt                        # eaa722873ac501b0ed9e8bbac8f356f1e8f1f689
  b/LocalAuto32.lean.start                # 起点全文（18 sorry）
  b/LocalAuto32.lean.final                # 车道终稿（8 sorry）
  b/LocalAuto32.lean.merged_ba7af457      # 合并当前 HEAD 后全文（2 sorry）
  b/LocalAuto32.olean.island              # 岛编 olean（base eaa7228）
  b/LocalAuto32.olean.merged_ba7af457     # 合并态岛编 olean
  b/LEAN_PATH.txt                         # 岛编/探针所用 LEAN_PATH
  b/InFileProbe.lean                      # 终稿 + 34 条 #print axioms
  b/RootProbe.lean
  logs/baseline_compile.log               # 起点：RC=0/err0/sorry 18
  logs/compile1..5.log                    # 迭代（compile5 = 终稿）
  logs/merged_compile.log                 # 合并 ba7af457：RC=0/err0/sorry 2
  logs/infile_probe.log                   # 34/34 标准三，零 sorryAx
  logs/infile_probe_merged.log            # 合并态 34/34 同
  logs/root_probe.log                     # 根面原始输出
  logs/root_print_block.log               # 589 行，md5 246e952c…
```
