# DELIVERY — lane taustar-w1（三件：`taustar_taum` / `taustar_taum_dfun` / `MMs_minimize_tau_fun_p21`）

HEAD 基准：起点 `30aefbc5`；交单时主仓 HEAD = `9c8a0e9f`（仅 `docs/priority-queue.md`
一笔入账，两个目标 `.lean` 与 `30aefbc5` **逐字节相同**）。工作副本
`/tmp/taustar-w1/work/`，`patch.diff` 于当前 HEAD `git apply --check` **RC=0**。

目标（工单三件，全部原为 `:= sorry`）：

| # | 声明 | 原位置 | HOL |
| --- | --- | --- | --- |
| 1 | `Kepler.Text.taustar_taum` | `lean/Kepler/Text/LocalAuto38.lean:1577` | `terminal.hl:618` |
| 2 | `Kepler.Text.taustar_taum_dfun` | `LocalAuto38.lean:1612`（补丁后 :1617） | `terminal.hl:642` |
| 3 | `Kepler.Text.MMs_minimize_tau_fun_p21` | `lean/Kepler/Text/LocalAuto21.lean:3423` | `CUXVZOZ.hl:3549`（消费点 :4096） |

## 0. 一句话结论

**三件全部真证闭洞，零新增 `axiom`/`sorry`/`admit`/`native_decide`，零 BLOCKED。**
每个闭件 `#print axioms` = `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）。
两文件各自岛编 RC=0 / 0 error；`declaration uses sorry` 计数 LA38 **47→45（恰 −2）**、
LA21 **9→8（恰 −1）**；警告类型直方图其余逐项不变（无新警告类型）。

## 1. 交付物

| 文件 | 说明 |
| --- | --- |
| `patch.diff` | 相对 HEAD 的双文件 diff：2 files changed, **49 insertions(+), 9 deletions(−)**，只触 LA38 / LA21 |
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 原文证据：shadow 装池配方、RC/计数、`#print axioms` 原文、md5 |
| `logs/la38_baseline.log` / `logs/la38_compile1.log` | LA38 HEAD 基线 / 补丁后单文件岛编 |
| `logs/la21_baseline.log` / `logs/la21_compile1.log` | LA21 HEAD 基线 / 补丁后单文件岛编 |
| `logs/probe_w1.log` | 五条 `#print axioms` 原文（三闭件 + 两条回归） |
| `lein.sh` | 本车道岛编驱动（全量 shadow + LEAN_PATH 装池，见 §5） |

## 2. 三件状态与证明路线（逐件对 HOL）

### 2.1 `taustar_taum` — ✅ 已证

HOL 证体（`terminal.hl:618`）只有两步：`MATCH_MP_TAC (REWRITE_RULE[LET_DEF] taustar3)` +
`MATCH_MP_TAC tau3_taum_d` + `ASM_REWRITE_TAC[]`——即"盒变换 + `tau3_taum` 传递"。
两件上游在库且真证（`taustar3` LA38:566、`tau3_taum_d` LA38:1492），所以 Lean 侧是
**一行纯 labor**：

```lean
exact taustar3 d a b
  (tau3_taum_d d (a 0 1) (a 1 2) (a 0 2) (b 0 1) (b 1 2) (b 0 2)
    h1 h2 h3 h4 h5 h6 h) vv hbb
```

旧注释「BLOCKED: as tau3_taum (DIHV_EQ_DIH_Y + taum_dih_y)」**已过时**（`tau3_taum`
2026-09-28 起真证），注释已按事实改写为 `PROVED:`。

### 2.2 `taustar_taum_dfun` — ✅ 已证

HOL 证体（`terminal.hl:642`）= `LET` 展开 → `MATCH_MP_TAC taustar3_fun` →
`TYPIFY dist(v2,v0) = dist(v0,v2)`（`DIST_SYM`）→ `MATCH_MP_TAC tau3_taum_dfun`。
Lean 侧 1:1：

```lean
refine taustar3_fun d a b f ?_ vv hbb
intro v0 v1 v2 n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u e02l e02u
rw [dist_comm v2 v0]
exact tau3_taum_dfun d (a 0 1) (a 1 2) (a 0 2) (b 0 1) (b 1 2) (b 0 2)
  (fun y4 y5 y6 => 0.1 * (if isEarV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
    (fun _ => False) (fun _ => False)) then 1 else -1) *
    ((if f 0 1 then cstab - y6 else 0) + (if f 1 2 then cstab - y4 else 0) +
     (if f 2 3 then cstab - y5 else 0) + 0))
  h1 h2 h3 h4 h5 h6 h v0 v1 v2 n0 n0u n1 n1u n2 n2u e01l e01u e12l e12u e02l e02u
```

唯一形状差 `dist v2 v0` vs `dist v0 v2` 用 `dist_comm`（= HOL `DIST_SYM`）；
修正泛函以 `f y4 y5 y6` 三槽传入，`y6/y4/y5` 对应
`dist v0 v1 / dist v1 v2 / dist v0 v2`，与 HOL 的 `f (dist(v1,v2)) (dist(v0,v2)) (dist(v0,v1))` 一致。

### 2.3 `MMs_minimize_tau_fun_p21` — ✅ 已证

HOL 证体（`CUXVZOZ.hl:3549`）：展开 `taustar_v39`/`BBprime_v39`（`LET_THM`）→
`3 < k` 消 `k <= 3` 支 → `BBprime` 极小性取 `w` → 两侧 `tau_fun_azim`（`BBs_inj`
供单射、`3 < k ==> 3 <= k`）→ `dsv_v39 s v = dsv_v39 s w`（`dsv_J_empty` +
`scs_basic` 的 `J = ∅`）→ `REAL_ARITH`。Lean 逐步同构（`hv` 展开取极小性
`hminv w hw`；`tau_fun_azim v/w`；`dsv_J_empty` 两次；`linarith` 收口）。
关键 API：`tau_fun_azim`（LA38:2422）、`dsv_J_empty`（LA1:431 区）、
`BBs_inj_p21`（LA21:2107）——全部在库、本次探针证明其上游零 `sorryAx`。

## 3. 上游依赖表（无 BLOCKED）

| 上游 | 位置 | 状态 |
| --- | --- | --- |
| `taustar3` | LA38:566 | 已证（本次探针经目标件传递验证：无 sorryAx 入根） |
| `taustar3_fun` | LA38:591 | 同上 |
| `tau3_taum` | LA38:1286 | 已证（回归探针 = 标准三） |
| `tau3_taum_40` | LA38:1314 | 已证（回归探针 = 标准三） |
| `tau3_taum_d` | LA38:1492 | 已证（被 #1 直接消费） |
| `tau3_taum_dfun` | LA38:1536 | 已证（被 #2 直接消费） |
| `tau_fun_azim` | LA38:2422 | 已证（被 #3 直接消费） |
| `dsv_J_empty` | LocalAuto1:430 | 已证（被 #3 消费） |
| `BBs_inj_p21` | LA21:2107 | 已证（被 #3 消费） |
| `LocalAuto21.lean:105` import LA38 | — | 已存在，无 DAG 死锁 |

三件的 `#print axioms` 均为标准三 ⇒ 其证明项传递闭包内**没有** `sorryAx`，
上表"已证"是机器证据而非人读。

## 4. 验收证据（摘要；原文见 `Evidence.md`）

| 项 | 基线（HEAD） | 补丁后 | 判定 |
| --- | --- | --- | --- |
| LA38 岛编 | RC=0 / 0 error / 47 sorry-decl | RC=0 / 0 error / **45** | 恰 −2 ✅ |
| LA21 岛编 | RC=0 / 0 error / 9 sorry-decl | RC=0 / 0 error / **8** | 恰 −1 ✅ |
| LA38 警告类型直方图 | 15 类 | 15 类（仅 sorry 计数变） | 无新类型 ✅ |
| LA21 警告类型直方图 | 1 类（sorry） | 1 类（sorry） | 无新类型 ✅ |
| `taustar_taum` axioms | — | `[propext, Classical.choice, Quot.sound]` | ✅ |
| `taustar_taum_dfun` axioms | — | `[propext, Classical.choice, Quot.sound]` | ✅ |
| `MMs_minimize_tau_fun_p21` axioms | — | `[propext, Classical.choice, Quot.sound]` | ✅ |
| `tau3_taum` / `tau3_taum_40` 回归 | 标准三 | 标准三 | 无回归 ✅ |
| `git apply --check` @ `9c8a0e9f` | — | RC=0 | ✅ |

## 5. 方法学（olean 纪律，供落库复核）

`lake env` 会**覆盖**外部预设的 `LEAN_PATH`（实测），故岛编用裸 `lean` +
手装 `LEAN_PATH`，且**不是**直传主仓 `.lake`（那是假绿/穿越源）：先把
`.lake/build/lib/lean` 全量 `cp -Rs` 成 `/tmp/taustar-w1/shadowlib`（9994 olean
符号链接），**删除** LA38/LA21 的符号链接后用 `lean -R work -o shadowlib/....olean`
单件重编；import 全部经 shadow 解析。`shadowlib` 中 LA38 = 常规文件
`c71ec3b4…`（6597648 B）、LA21 = `cfa36ed0…`（5863520 B），均与主仓池
（`297f8311…`/旧 LA38）不同。**装池顺序：LA38 先、LA21 后**（LA21 的 olean
是对新 LA38 编的；反序会让池里 LA21 指向旧 LA38 的 sorryAx 态）。

## 6. 删除面

`patch.diff` 的 `-` 面共 **9 行**：3 行 `sorry` + 6 行旧 `--` 注释（两条
`DISCHARGES/BLOCKED` 各 2 行、LA21 4 行 `DISCHARGES/NEEDS`）。
**零声明删除、零陈述改动**（diff 中所有 `-`/`+` 均在证明体内）。

## 7. 未动项（按工单）

LA38/LA21 其余 sorry（`sol_x` 族桩、LA38 Section E–J 的 tau 族、
`WMJHBGX`、`dih_x5_mono` 等）、`MMs_minimize_tau_fun` 之外的 tau 家族一律未碰；
主仓 tracked 零改动（`git status --short` 空）。
