# sf107-w1 交付 — SF-107 执行（`TUAPYYU_concl` 补 `main_nonlinear_terminal_v11` 前提）

- 车道：`sf107-w1`（工作目录 `/tmp/sf107-w1/`；交付 `$S=~/c17_backup/lane_snapshots/sf107-w1/`）
- 起始 HEAD：`fb89790e`（2026-11-12 02:10）；交付时 HEAD：`38d64102`（外部车道 `g482kit` 落库）
- HEAD 漂移核验：`git diff fb89790e..38d64102 -- LocalAuto1/LocalAuto25/LocalConcl/VasTuaKit` = **0 行**（三目标 blob 未动）；`git apply --check` 在 `fb89790e` 与 `38d64102` 均 **PASS**
- 一句话：按 SF-107 (c) 只改陈述前缀与传参。LA1 `TUAPYYU_concl` 加 `(h : main_nonlinear_terminal_v11)`；LA25 `TUAPYYU_p25` 转发改为 `fun h => TUAPYYU_concl h`；LocalConcl `TUAPYYU_discharged` 加 `(hmn : main_nonlinear_terminal_v11)`；**VasTuaKit 零改动**（其结论槽 `TUAPYYU_concl_p25` 的定义体本就以 `main_nonlinear_terminal_v11 →` 开头，证明体已 `intro … h …`，只需用新 olean 重编验证）。四文件岛编 RC=0 / 0 error；`#check` 以 `main_nonlinear_terminal_v11 →` 开头；VasTuaKit 三件仍标准三；警告谱与基线逐条相同；零 `sorry` 删除、零新公理、零新 import。

## 0. 验收摘要

| 验收点 | 结果 |
|---|---|
| `#check @Kepler.Text.TUAPYYU_concl` | `Kepler.Text.TUAPYYU_concl : Kepler.Text.main_nonlinear_terminal_v11 → ∀ (s : ScsV39) …`（RC=0） |
| `#print axioms Kepler.Text.TUAPYYU_concl` | `[propext, sorryAx, Classical.choice, Quot.sound]`（预期，本 SF 不证本体） |
| `#check @Kepler.Text.TUAPYYU_discharged` | `… : Kepler.Text.main_nonlinear_terminal_v11 → ∀ (s : ScsV39) …`（RC=0） |
| LA1 岛编 | RC=0，0 error，80 warnings = 78 `declaration uses sorry` + 2 既有 unused-var（基线与改后**逐条相同**） |
| LA25 岛编 | RC=0，0 error，2 warnings = 1 `declaration uses sorry` + 1 既有 unused-simp（基线相同） |
| LocalConcl 岛编 | RC=0，0 error，4804 warnings = 21 `declaration uses sorry` + 4783 既有（基线与改后**逐条相同**） |
| VasTuaKit 岛编（源码未改，对新 LA1/LA25 重编） | RC=0，0 error，**0 warning** |
| VasTuaKit 三件 axioms | `WGDHPPI_vaskit` / `SCS_STR_CASES_4_vaskit` / `TUAPYYU1_vaskit` 均 `[propext, Classical.choice, Quot.sound]` |
| `git apply --check patch.diff` | `RC=0`（`--stat`：3 files changed, 8 insertions(+), 5 deletions(-)） |
| 主仓 tracked 改动（本车道） | **0**；交付时 `git status --porcelain` = 0 行 |

**工单勘误（机器证据优先，AGENTS §7）**：
1. `TUAPYYU_p25` 在 HEAD `fb89790e` 的实际行号是 **LA25:2251**（工单写 :1264；该行现属 `ZITHLQN_CASE_5_pro_cs_p25` 区域）。声明内容 `fun _ => TUAPYYU_concl` 与工单描述逐字吻合，按实际行号执行。
2. `VasTuaKit.TUAPYYU1_vaskit` 的结论槽是 **`TUAPYYU_concl_p25`**（LA25:2220 def，定义体已是 `main_nonlinear_terminal_v11 → ∀ …`），不是 LA1 的无条件 `TUAPYYU_concl`；其证明体第三个 `intro` 就是 `h`。故本 SF 对该文件**无需任何编辑**，只需用新 LA1/LA25 olean 重编验证（RC=0，三件仍标准三）。

## 1. 修改清单（3 文件，+8 / −5）

| # | 文件 | HEAD 行 | 声明 | 改动 |
|---|---|---|---|---|
| 1 | `lean/Kepler/Text/LocalAuto1.lean` | 4881–4882 | `TUAPYYU_concl` | docstring 补 HOL 条件式锚（`VASYYAU.hl:524-525`）；`theorem TUAPYYU_concl (h : main_nonlinear_terminal_v11) :`，`∀` 绑定顺序 / 全部 hypotheses / 结论逐字不动（`∀` 行按四兄弟格式换行缩进 4 空格，token 不变）。改后定理在 :4883 |
| 2 | `lean/Kepler/Text/LocalAuto25.lean` | 2251 | `TUAPYYU_p25` | `:= fun _ => TUAPYYU_concl` → `:= fun h => TUAPYYU_concl h`；类型 `TUAPYYU_concl_p25` 不变 |
| 3 | `lean/Kepler/Text/LocalConcl.lean` | 4948–4951 | `TUAPYYU_discharged` | docstring 原文逐字保留，仅追加一行 ERRATA（说明补 `hmn` 与 LA25 行号历史）；`theorem TUAPYYU_discharged (hmn : main_nonlinear_terminal_v11) :`，其余逐字不动；body 仍为 `sorry`。cycle 注释与 HOLD (b) 计数说明未改 |
| — | `lean/Kepler/Text/VasTuaKit.lean` | 79 | `TUAPYYU1_vaskit` | **零改动**（见 §2.4） |

## 2. 调用点清单与改法（全树 grep + HEAD 核验）

全树 `.lean` 对四名的全部命中只有 4 个文件；`docs/` 命中均为记录性文字（本车道不改 docs）。权威清单见 `logs/consumers_HEAD.txt`。

### 2.1 `TUAPYYU_p25`（LA25:2251，唯一必改调用点）
```lean
-- 旧
theorem TUAPYYU_p25 : TUAPYYU_concl_p25 := fun _ => TUAPYYU_concl
-- 新
theorem TUAPYYU_p25 : TUAPYYU_concl_p25 := fun h => TUAPYYU_concl h
```
任务给的 `LA25:1264` 是旧行号；HEAD 实测该声明在 **:2251**（内容 `fun _ => TUAPYYU_concl` 完全吻合）。按现状行号执行。

### 2.2 `TUAPYYU_IMP_CASES_p25`（LA25:2266 / :2269）
```lean
rcases TUAPYYU_p25 h s v p h1 h2 h3 h4 h5 h6 h7 h8 with he | he
```
**不需要改**：`TUAPYYU_p25` 的类型仍是 `TUAPYYU_concl_p25`，其定义体本来就把 `h` 作为首参；LA25 改后岛编 0 error 实测。

### 2.3 `TUAPYYU_concl_p25`（LA25:2220 def）
```lean
def TUAPYYU_concl_p25 : Prop :=
  main_nonlinear_terminal_v11 → ∀ (s : ScsV39) …
```
**不需要改**：定义体已带 `main_nonlinear_terminal_v11 →`；`#print` 逐字见 `logs/probe_LA25.log`。

### 2.4 `TUAPYYU1_vaskit`（VasTuaKit:79）
```lean
theorem TUAPYYU1_vaskit : NEHXMWH1_concl_p25 → NEHXMWH_concl_p25 → TUAPYYU_concl_p25 := by
  intro hN1 hN2 h s v p his hb hk hv hdiag hval hstr1 hstr2
```
**不需要改**：SF-107 说“结论槽需要接受 `h`”在本文件已成立——结论槽是 `TUAPYYU_concl_p25`（定义体首项即 `main_nonlinear_terminal_v11 →`），证明体第三个 `intro` 正是 `h`。若强行改成显式 `(h : …)` 首参，会破坏“证明体逐字不动”。用新 LA1/LA25 olean 重编：RC=0 / 0 error / 0 warning，三件 axioms 仍标准三（`logs/patched_VasTuaKit.log`、`logs/probe_Kit.log`）。

### 2.5 其余
- `TUAPYYU_discharged`：全树仅 LocalConcl 定义处 1 处，无调用者；body `sorry`，无需“传下去”。
- `LocalConcl.lean:235` 的 HOLD (b) 索引行（`TUAPYYU (TUAPYYU_p25 = fun _ => TUAPYYU_concl)`）是历史记录，按工单未改。
- `LocalAuto25.lean:61`、`LocalAuto32` 相关提及均为注释/NEEDS，无代码引用。

## 3. UNRESOLVED

**无。** 所有命中调用点都拿到了 `h`（LA25 的 `TUAPYYU_IMP_CASES_p25` 本来就有 `h`）；无新增 `sorry`/`axiom`/`admit`/`native_decide`，无删除任何既有 `sorry`。

## 4. 复现命令（节选；完整原文见 Evidence.md）

```bash
# 岛编（LEAN_PATH 首置 /tmp/sf107-w1/lib —— 全量 hardlink 克隆，见 Evidence §1）
cd ~/repos/kepler-conjecture-lean4/lean
export LP="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="/tmp/sf107-w1/lib:$LP"
nice -n 19 lean -R /tmp/sf107-w1/shadowroot \
  -o /tmp/sf107-w1/lib/Kepler/Text/LocalAuto1.olean \
  /tmp/sf107-w1/shadowroot/Kepler/Text/LocalAuto1.lean
# LA25 / LocalConcl / VasTuaKit 同形（依次，依赖新 olean）
```

| 文件 | RC | error | warnings（sorry / 其它） | real | peak RSS | olean bytes |
|---|---|---|---|---|---|---|
| LA1（patched） | 0 | 0 | 80（78 / 2） | 7.35 s | 6.19 GB | 5,938,544 |
| LA25（patched） | 0 | 0 | 2（1 / 1） | 8.13 s | 6.07 GB | 4,200,312 |
| LocalConcl（patched） | 0 | 0 | 4804（21 / 4783） | 43.57 s | 6.77 GB | 8,043,856 |
| VasTuaKit（未改，新依赖重编） | 0 | 0 | 0 | 4.04 s | 5.82 GB | 191,112 |

基线（未改源码，同法编译）：LA1 0err/80warn；LA25 0err/2warn；LocalConcl 0err/4804warn。归一化（去路径/行号）警告消息序列 diff **完全相同**（Evidence §4）。

## 5. 主仓纪律

- 本车道全部写入在 `/tmp/sf107-w1/` 与 `$S/`；未对主仓 tracked 文件执行任何写操作，未 `git apply`、未 commit。
- 交付时 `git status --porcelain` = 0 行；HEAD 由 `fb89790e` 推进到 `38d64102`（外部 `g482kit` 落库），三目标文件 `git diff fb89790e..38d64102 -- …` = 0 行，故 patch 仍相对 `fb89790e` 生成、在 `38d64102` 上 `git apply --check` PASS。
- 过程中曾见 5 个外部 dirty tracked 文件（`AGENTS.md`、`docs/e2e-reachability-map.md/.tsv`、`docs/priority-queue.md`、`docs/trust-base.md`），非本车道产物，交付时已被外部车道提交/清理。

## 6. 预算

约 60 次工具调用、墙钟约 40 分钟（预算 ≤120 / ≤3h）；无 `lake build` / `auto_gate.sh` / 地图仪器；并发峰值 2 个 `lean`。
