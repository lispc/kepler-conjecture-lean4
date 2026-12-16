# MIQMCSN 收线，LA32 零 sorry

车道：`miqmcsn-w1`（VASYYAU 闸族**终局车道**；K8 `MIQMCSN_p32` 收线）
起点 HEAD：`d490e099116de8698ca55e29c0f435c6643d85db`（`b/START_HEAD.txt`）
工作区：`/tmp/miqmcsn-w1-wt`（detached worktree；主仓 tracked **零改动**，未 commit / 未 push）
交付状态：**DONE — 2/2 件真证，全树标准三；LA32 sorry-decls 2 → 0**

## 1. 逐件

| # | 声明（LA32 @final 行号） | HOL | 路线 | 结果 |
|---|---|---|---|---|
| 1 | `SCS_4M8_ARROW_STEP_ONE_p32` (:3071) | `MIQMCSN.hl:2874` | `scs_arrow_v39` 展开：`is_scs` 五叶（`SCS_4M6_IS_SCS` / `OPP_IS_SCS scs4M6'` / `SCS_4M8_02_IS_SCS` / `SCS_4M8_13_IS_SCS` / `STAB_4M8_SCS`）+ `{scs_4M8}` 上的 MMs 二分（`MIN_NOT_STAND_4M8` 三合取 → `MM_4M8_IMP_MM_4M6_23` / `MM_4M8_IMP_MM_4M6_01` / `quad_diag_362` + `MM_4M8_IMP_MM_4M8_13` / `MM_4M8_IMP_MM_4M8_02`；非严格叶 → `MM_4M8_IMP_STAB_4M8`） | 标准三 |
| 2 | `MIQMCSN_p32` (:3553) | `MIQMCSN.hl:3436` | `FZIOTEF_TRANS` 过 STEP_ONE 中间集：五片各入 `{scs4M6', scs3T7, scs3T4}`——`{4M6'}`（`FZIOTEF_REFL`）、`{opp 4M6'}`（`YXIONXL2` + `SCS_OPP_REFL` 折叠）、`{4M8_02}`/`{4M8_13}`（`SCS_4M8_{02,13}_ARROW_3T7`）、stab 集（`SET_STAB_4M8_ARROW_3T4`）——`FZIOTEF_BOTH`/`FZIOTEF_UNION` 归并 + `SING_PAD` 填充 + 源集重结合 `hsrc` | 标准三 |

- **陈述 / 定义零改动**：patch 中新增行无 `theorem`/`def`/`lemma`（新增声明 0），
  删除行 = 2 条 `  sorry` + 6 条 `-- NEEDS:` 注记（逐行见 `Evidence.md` §D）。
- **无新增私有引理**（复用既有 `la32BB_of_pt`/`FZIOTEF_*`/`SING_PAD_p33` 等）。
- 依赖全为在库已落件（探针 46 条全标准三，`logs/infile_probe.log`）：
  `MIN_NOT_STAND_4M8_p32`、`MM/BB_4M8_IMP_*`、`BB_4M8_IMP_BB_STAN_4M8_p32`、
  `MM_4M8_IMP_STAB_4M8_p32`、`quad_diag_362_p16`（LA16）、`XWNHLMD_MM_p33`、
  `FZIOTEF_{TRANS,UNION,REFL,SUBSET,BOTH}_*`、`SING_PAD_p33`、`OPP_IS_SCS_p33`、
  `YXIONXL2_p33`、`SCS_OPP_REFL_fb`、`SET_STAB_4M8_ARROW_3T4_p32`、
  `SCS_4M8_{02,13}_ARROW_3T7_p32`、`SCS_4M8_02_ARROW_4M8_13_p32`、
  `STAB_4M8_SCS_p33`、各 `*_IS_SCS`/`*_BASIC`/`K_*`。
- 禁项 0：新增行无 `axiom`/`sorry`/`admit`/`native_decide`/`import`（grep 命中 0）。

### 实参映射（两件路线逐项对表 HOL）

**STEP_ONE**（HOL 逐段 → Lean）

| HOL | Lean |
|---|---|
| `REWRITE_TAC[scs_arrow_v39;...]` + `ASM_SIMP_TAC[SCS_4M6_IS_SCS]` | `refine ⟨?_, ?_⟩` 第一面，`SCS_4M6_IS_SCS_p29` |
| `MATCH_MP_TAC(GEN_ALL OPP_IS_SCS)` on `scs_opp_v39 scs_4M6'` | `OPP_IS_SCS_p33 scs4M6' SCS_4M6_IS_SCS_p29` |
| `SCS_4M8_02_IS_SCS` / `SCS_4M8_13_IS_SCS` | 同名 `_p32` |
| `STAB_4M8_SCS;K_SCS_4M8` | `(STAB_4M8_SCS_p33 i j (by rw [K_SCS_4M8_p33]; exact hd)).1` |
| `DISJ_CASES_TAC(!s. s=scs_4M8 ==> MMs s = {})` | `by_cases hempty : ∀ s ∈ {scs4M8}, MMsV39 s = ∅` |
| `~(A={}) <=> ?v. v IN A` | `push_neg` 直接产出 `(MMsV39 scs4M8).Nonempty`，`obtain ⟨v, hv⟩ := hne`（本树 Mathlib 的 `push_neg` 语义：`≠∅` → `Nonempty`，故不调 `Set.nonempty_iff_ne_empty`） |
| `MIN_NOT_STAND_4M8` + `THAYTHE_TAC 0[v]` | `MIN_NOT_STAND_4M8_p32 h v hv hstr`（三合取 `h23 \| h01 \| ⟨h01,h12,h23,h30⟩`） |
| `EXISTS_TAC scs_4M6'` + `MM_4M8_IMP_MM_4M6_23` | `MM_4M8_IMP_MM_4M6_23_p32 h v hv hstr h23` |
| `EXISTS_TAC scs_opp_v39 scs_4M6'` + `MM_4M8_IMP_MM_4M6_01` | `MM_4M8_IMP_MM_4M6_01_p32 h v hv hstr h01` |
| `quad_diag_362` `THAYTHE 0[v 1;v 2;v 3;v 0]` + `DIST_SYM` 两遍 → 分裂 | `quad_diag_362_p16 h (v 1) (v 2) (v 3) (v 0) h12 h23 h30 (dist_comm ▸ h01)` → `dist(v1,v3) ≤ 3.62 ∨ dist(v2,v0) ≤ 3.62` |
| 支 A：`EXISTS_TAC scs_4M8_13` + `MM_4M8_IMP_MM_4M8_13` | `MM_4M8_IMP_MM_4M8_13_p32 … h13le` |
| 支 B：`EXISTS_TAC scs_4M8_02` + `MM_4M8_IMP_MM_4M8_02`（HOL 再 `DIST_SYM`） | `MM_4M8_IMP_MM_4M8_02_p32 … (dist_comm ▸ h20le)` |
| 非严格叶：`REAL_ARITH ~(a<b)<=> b<=a` + `MM_4M8_IMP_STAB_4M8` + `EXISTS_TAC scs_stab_diag_v39 …` | `push_neg at hstr` → `MM_4M8_IMP_STAB_4M8_p32 v i j hv hdij hle` |

**MIQMCSN**（HOL 逐段 → Lean）

| HOL | Lean |
|---|---|
| `FZIOTEF_TRANS` + `EXISTS_TAC` 中间集 | `have h1 := SCS_4M8_ARROW_STEP_ONE_p32 h`；末尾 `FZIOTEF_TRANS _ _ _ h1 c4` |
| `{A,B,C,D,U} = ({A,B,C,D}) UNION U` 与 `{A}∪{B}∪…` 的 `SET_RULE` 重结合 | `hsrc`（`ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_left_comm, or_comm]`，与本文件 `SET_STAB_4M8_ARROW_3T4` 同款写法） |
| `{scs_4M6',scs_3T7}={scs_4M6',scs_4M6',scs_3T7,scs_3T7}` 的重复元技巧 + 层层 `FZIOTEF_UNION` | `FZIOTEF_BOTH_p33`（内部 = `FZIOTEF_UNION` + `FZIOTEF_SUBSET` 把 `T ∪ T` 收回 `T`）三次 + 每片 `SING_PAD_p33` 填进最终目标集（避免重复元） |
| `FZIOTEF_REFL {scs_4M6'}` + `SCS_4M6_IS_SCS` | `hself` / `hselfT` |
| `ASSUME_TAC SCS_4M6_OPP_IS_SCS` + `SCS_OPP_REFL` + `YXIONXL2[4]` | `hopp := YXIONXL2_p33 (scsOppV39 scs4M6') SCS_4M6_OPP_IS_SCS_p32 (K_SCS_OPP_4M6_p32 ▸ norm_num)` 再 `SCS_OPP_REFL_fb` 折叠 → `{opp 4M6'} → {4M6'}` |
| `SCS_4M8_02_ARROW_3T7` / `SCS_4M8_13_ARROW_3T7` | 同名 `_p32`，各接 `SING_PAD_p33 scs3T7` 进目标集 |
| `SET_STAB_4M8_ARROW_3T4` | 同名 `_p32`，接 `SING_PAD_p33 scs3T4` |

## 2. 编译（单 lean 串行；每次前 `guard_wait`，`GUARD_LEAN_MAX=2 GUARD_MEM_MAX_GB=20`）

岛编命令（`<wt>/lean` 下；`-o` 单目标，无 `lake build`）：

```
LEAN_PATH="$(cat b/LEAN_PATH.txt)" lean -o /tmp/miqmcsn-w1-out/Kepler/Text/LocalAuto32.olean \
  Kepler/Text/LocalAuto32.lean
```

| 日志 | 面 | RC | error | sorry-decls | 时长 / 峰值 RSS |
|---|---|---|---|---|---|
| `logs/baseline_compile.log` | 起点（:3071, :3509） | 0 | 0 | **2** | 15.98 s / 6,374,031,360 B |
| `logs/step1_compile.log` | +STEP_ONE | 0 | 0 | 1 | — |
| `logs/step2_compile.log` | +MIQMCSN | 0 | 0 | **0** | — |
| `logs/final_compile.log` | 终稿（worktree @d490e099） | 0 | 0 | **0** | 16.30 s / 6,392,037,376 B |
| `logs/compile_at_945709ce.log` | patch 打到**当前主仓 HEAD `945709ce`** | 0 | 0 | **0** | 16.23 s / 6,380,879,872 B |

- 两处 olean **逐字节同**：`md5 3a1f905328459a2bafce1cc4dda0ee32`（base d490e099 与 HEAD 945709ce 一致
  ⇒ LA22 相关提交不影响本文件产物）。
- `logs/*` 中仅新增 **2 条 `push_neg` 弃用警告**（与本文件既有 K7 段同类，无 error）。

## 3. 探针（`#print axioms`）

- **in-file 46/46 全标准三**（`logs/infile_probe.log`，RC=0、error 0、`sorryAx` 命中 0）：
  两件终局 + 4M8 dichotomy/stab 全家 + `quad_diag_362_p16` + `FZIOTEF_*`/`SING_PAD`
  + `OPP_IS_SCS`/`YXIONXL2`/`SCS_OPP_REFL` + 各 `IS_SCS`/`BASIC`
  + 4M8 slice/arrow 链 + K6/K7 消费件（`SCS_4M6_ARROW_SCS_4T3_STAB_4M6_p32`、`NWDGKXH_p32`、
  `SCS_4M7_ARROW_STAB_4M7_4M6_p32`、`YOBIMPP_p32`）。逐条原文见 `Evidence.md` §A。
- **两件终局原文**：
  ```
  'Kepler.Text.SCS_4M8_ARROW_STEP_ONE_p32' depends on axioms: [propext, choice, Quot.sound]
  'Kepler.Text.MIQMCSN_p32'               depends on axioms: [propext, choice, Quot.sound]
  ```
- **LA32 sorry = 0**：`rg -c "^\s*sorry\s*$" lean/Kepler/Text/LocalAuto32.lean` → **无命中（RC=1）**；
  编译面 `declaration uses 'sorry'` 2 → **0**。

## 4. 根面

`logs/root_probe.log`（`import Kepler.Final` + `#print axioms the_kepler_conjecture_e2e`，
LEAN_PATH 以 symlink farm 置本车道新 olean 于首位；**未改主仓 `.lake`**，装池由编排者做）：

```
logs/root_print_block.log（前 589 行）
md5 = 246e952cde4498a802ca0aabe6842d79      ← 与基线逐字节同
585 × native_decide + 1 × sorryAx + propext/Classical.choice/Quot.sound
```

## 5. 纪律核对

- 主仓 tracked **零改动**（`git status --porcelain` 空）；worktree 仅 `LocalAuto32.lean` 一处改动；
  无 commit / 无 push。
- 删除面：`patch.diff` 共 **8** 条删除行 = **2 条 `  sorry`** + 6 条 `-- NEEDS:` 注记；无空行、无陈述行
  （`Evidence.md` §D 逐行）。
- 新增声明 **0**（无新 `theorem`/`def`/`lemma`）；import 变化 **0**；禁项新增 **0**。
- 并发 ≤1 lean（每批前 `guard_wait` 实测 `lean=0 rss=0.0GB p=1`）；无 `lake build` / `auto_gate.sh` /
  地图仪器；检索只用 `rg`。
- 起编译前 `source ~/c17_backup/orch_guard.sh`（`GUARD_LEAN_MAX=2 GUARD_MEM_MAX_GB=20`）。

## 6. apply-check

```
$ cd ~/repos/kepler-conjecture-lean4
$ git apply --check -v -p1 < ~/c17_backup/lane_snapshots/miqmcsn-w1/patch.diff
Checking patch lean/Kepler/Text/LocalAuto32.lean...
apply-check RC=0
```

另在**当前 HEAD `945709ce` 的独立 worktree**（`/tmp/miqmcsn-w1-wt2`）实打：
`git apply -p1` → `Applied patch … cleanly`；岛编 RC=0 / error 0 / sorry 0（见 §2 末行）。

numstat（base d490e099）：`112  8  lean/Kepler/Text/LocalAuto32.lean`（+112/−8，单文件、2 hunk）。
`patch.diff` md5 `9d50c38e1ad8b909fbde1fd4c4e4d338`；终稿源 md5 `6cb1b97c5ce5f906c5cfeb12d5f5ff74`。

## 7. 边界 / UNRESOLVED

- 本车道 2/2 完成；**LA32 零 sorry**，全树标准三（探针 46/46）。
- 未做（编排者职责）：olean 装池、模块级闸 `auto_gate.sh`、`#print axioms` 亲跑、pq §1/§8 更新。
- UNRESOLVED：无。

## 8. 产物清单

```
~/c17_backup/lane_snapshots/miqmcsn-w1/
  patch.diff                       # 相对 d490e099；md5 9d50c38e1ad8b909fbde1fd4c4e4d338
  DELIVERY.md / Evidence.md / STATUS.md
  b/START_HEAD.txt                 # d490e099116de8698ca55e29c0f435c6643d85db
  b/LocalAuto32.lean               # 起点全文（2 sorry）
  b/LocalAuto32.lean.final         # 车道终稿（0 sorry；md5 6cb1b97c…）
  b/LocalAuto32.olean.island       # 岛编 olean（md5 3a1f9053…）
  b/InFileProbe.lean               # in-file 探针（终稿 + 46 条 #print axioms）
  b/RootProbe.lean                 # 根面探针
  b/LEAN_PATH.txt                  # 岛编/探针所用 LEAN_PATH
  logs/baseline_compile.log step1_compile.log step2_compile.log
  logs/final_compile.log compile_at_945709ce.log
  logs/infile_probe.log root_probe.log root_print_block.log
```
