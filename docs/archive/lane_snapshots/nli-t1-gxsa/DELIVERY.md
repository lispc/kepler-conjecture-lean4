# DELIVERY — lane `nli-t1-gxsa`（T1 `nliTskGXSA` 闭合）

日期 2026-11-06。主仓 HEAD **`38c46b52`**（本车道开工时 `33821f6f`，作业期间其它车道推进 2 笔）。
**主仓 tracked 零改动**：`git status --short` 只剩别的车道的 `docs/priority-queue.md`（M），
本车道未写主仓任何文件、未写 `.lake/`、未写 `PackingAuto21.lean` / `Assembly.lean`。
工作区 `/tmp/t1gxsa/`（`Kepler/` 下是主仓 olean 树的**符号链接** + 本车道的两个新模块；
落库前已把 `Assembly.olean` 的符号链接**删链接**换成独立文件，主仓 `.lake` mtime 未变）。

## 0. 结论：**DONE**（不是 GAP）

`Assembly:913 nliTskGXSA` 的 `:= sorry` **真的闭掉了**：

```
'Kepler.Assembly.nliTskGXSA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（原始输出见 `logs/audit_assembly_nliTskGXSA.log`；这是**重编后**的 Assembly olean 上打印的，
不是旧 olean。）

- `sorry` 净变化 = **−1**（Assembly 的 `declaration uses sorry` 警告：**63 → 62**，
  两个数都是本车道同一条命令实测，基线控制编译见 `logs/logs_base.log`）。
  注：工单里的"64 → 63"是**陈旧数字**；机器证据是 63 → 62。
- 新增 `sorry` / `axiom` / `admit` / `native_decide` = **0**；陈述一字未改。
- 根面 `#print axioms Kepler.the_kepler_conjecture_e2e` **仍是 628 行**（sorryAx 还在，符合预期；
  `logs/rootface.log`）。

## 1. 走的是哪条路线（与工单假设不同，重要）

工单建议的两条路线（①细分失败子盒 ②中心化包络）**都没用**，也不需要 `xspace-deriv-kit`
的导数层。原因：数值反证——把那个"失败子盒"从整盒 1/1 细分到 1/64，自然区间下界只从
`−7.56e−4` 挪到 `−3.69e−4`（**不是线性收缩**，是 Δ 的三次多项式依赖性 + `xas` 的区间相关性），
在 Lean 里等于 1024 盒 × 8 项闭式界，不可行。

本车道改用**纯函数值区间证书**（无导数、无单调性、无 corner walk 的 kernel 版）：

1. **`deltaX` 的六轴角点游走**：`Δ(xᵢ) − Δ(c) = ±(xᵢ−c)·Sᵢ`（六条 `ring` 恒等式），
   六个括号 `Sᵢ` 在盒上**符号定号**（自然区间下界 `54.47 / 58.58`，见 §3 表），
   于是 `Δ` 在整个盒上有**精确有理**上下界：`0 ≤ Δ ≤ 11534404/390625 = 29.52807424`
   （下角点 `(8,4,4,8,4,4)` 处 `Δ = 0` 精确；上角点 `(7.84,4.0401,4.0401,7.84,4.0401,4.0401)`
   处 `Δ = 29.52807424` 精确）。**这是本车道唯一真正的新数学**：`Δ ≥ 0` 的 infimum 恰好是 0，
   任何"自然区间"都给不出（整盒自然区间是 `[−23.1, 53.9]`），必须靠角点游走。
2. `a = eulerAX` 在四个 sol 槽上 `≥ 26.7998`（自然区间，四槽同值）。
3. `deltaX4 ∈ [58.9008, 66.5680]` 在四个 ldih 槽上（自然区间，两两同值）。
4. `lfun(√x/2) ≥ 0.980769`、`√(4x) ≥ 4`（ldih 首坐标 ∈ [4, 4.0401]）。
5. `matan` 括号直接用**已在库**的 `nb10_matan_le_one`（`≤ 1`）与 `nb10_matan_ge`（`1 − t/3 ≤ ·`）——
   因为 `Δ ≥ 0` 保证了所有 `matan` 变元 `≥ 0`，`NliBanks12/13/14` 的负支/导数**完全没用上**。
6. 收口：`1/12 − A·Σsol + B·Σldih ≥ 1/12 − 0.6443107122·(4/26.799) + 0.0647174928·(4·0.05622)`
   `= 1.7176e−3 > 0`（A、B 括号来自 `g4v_AB_bounds`）。

⇒ 银行第一析取在**整个盒**上成立；第二析取 `deltaX < 0` 一次都没用。

## 2. 交付物

| 文件 | 行数 | 内容 |
|---|---|---|
| `NliBanks15.lean` | **443** | 六轴角点游走（`nb15_walk_x1…x6` + 两个精确角点值 + `nb15_deltaX_lo/hi`）、`nb15_eulerA`、三个 `a` 下界（P1/P2/P3 三种宽轴位置）、两个 `deltaX4` 括号、`nb15_lfun_ge` |
| `NliBanks16.lean` | **247** | 五个 `deltaX` 旋转不变性（`ring`）、`nb16_sol_le`、`nb16_ldih_ge`、**八个槽的实例化**、`nb16_gxsaMain_nonneg`、`bank_TSKAJXYGXSA_proved` |
| `patch.diff` | 723 行（+692/−1） | 两个新文件 + `Assembly.lean` 两处（+`import Kepler.NliBanks16`、913 行 `:= sorry` → `:= Kepler.NliBanks16.bank_TSKAJXYGXSA_proved`） |
| `Evidence.md` | — | 每个常数、每个括号、每条 `#print axioms` 原始输出 |
| `logs/` | — | 两件 `-o` 编译（RC=0）、31 条 axiom 审计、Assembly 改前/改后编译（63 vs 62）、`Assembly.nliTskGXSA` axiom、根面 628 |
| `scripts/` | — | 复用的区间引擎（`ivlib.py`/`nlicert.py`）+ 本车道新增：`walk.py`（六括号/角点值）、`final.py`/`consts.py`/`mv.py`（常数链） |

为什么拆两件：单文件会到 ~690 行，超 AGENTS §7 的 450 行止损线；拆法与上一波
`NliBanks12/13/14`（360/303/432）一致。两件都 ≤450 行。

## 3. 关键数字（全部精确有理，可复算）

| 量 | 盒上括号 | 出处 |
|---|---|---|
| `Δ` | `[0, 29.52807424]`（精确角点） | `nb15_deltaX_lo/hi` |
| 括号 `S₁,S₄`（x1/x4 轴） | `≥ 54.4688` | `nb15_walk_x1/x4` |
| 括号 `S₂,S₃,S₅,−S₆` | `≥ 58.5768` | `nb15_walk_x2/x3/x5/x6` |
| `a`（四槽） | `≥ 26.7998` | `nb15_a_p1/p2/p3` |
| `Δ₄`（四槽） | `[58.9008, 66.5680]` | `nb15_d4_p1/p2` |
| `lfun(√x/2)` | `≥ 0.980769` | `nb15_lfun_ge` |
| `u = Δ/(4a²)`（sol） | `[0, 0.0102787]` | `nb16_sol_le` |
| `u₂ = 4x₁Δ/Δ₄²`（ldih） | `[0, 0.1375487]` | `nb16_ldih_ge` |
| `sol`（每槽） | `≤ 0.0373148` | — |
| `ldih`（每槽） | `≥ 0.0562256`（用 0.05622） | — |
| **kernel 下界** | **`1.7176e−3`** | `nb16_gxsaMain_nonneg` |

真值参考（独立 Python，mpmath/有理区间）：corner kernel `4.858e−3`，整盒 `K ∈ [1.05e−3, 9.97e−3]`
（`scripts/probe_kernel.py`）。本车道的 Lean 证书比该数值引擎松 ~0.7e−3，仍为正。

## 4. 验收（逐条，附原始输出）

```
$ cd lean && LEAN_PATH="/tmp/t1gxsa:$(lake env printenv LEAN_PATH)" \
    nice -n 19 lean -R /tmp/t1gxsa -o /tmp/t1gxsa/Kepler/NliBanks15.olean /tmp/t1gxsa/Kepler/NliBanks15.lean
RC=0  real 15.51s   （0 error）
$ ... NliBanks16.olean ... NliBanks16.lean
RC=0  real  7.95s   （0 error）

$ # 31 条定理逐条审计
$ ... lean -R /tmp/t1gxsa /tmp/t1gxsa/probe/AuditAll.lean
31/31 = [propext, Classical.choice, Quot.sound]        （logs/audit_all.log）

$ # Assembly 重编（改后；独立 olean，不碰主仓 .lake）
$ LEAN_PATH="/tmp/t1gxsa:/tmp/t1gxsa/mods:$(lake env printenv LEAN_PATH)" \
    nice -n 19 lean -R /tmp/t1gxsa/mods -o /tmp/t1gxsa/Assembly_built.olean /tmp/t1gxsa/mods/Kepler/Assembly.lean
RC=0   0 error   62 条 "declaration uses sorry"   real 34.22s   （logs/logs_assembly.log）
$ # 基线控制：同一命令、未改的 Assembly.lean
RC=0   0 error   63 条 "declaration uses sorry"        （logs/logs_base.log）

$ # 重编后 olean 上的目标 axiom
'Kepler.Assembly.nliTskGXSA' depends on axioms: [propext, Classical.choice, Quot.sound]

$ # 根面
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext,
 sorryAx, ... ]                                         （628 行，未变）
```

`git apply --check /tmp/t1gxsa/patch.diff` → **通过**（相对 HEAD `38c46b52`；
`lean/Kepler/NliBanks15.lean` +443、`NliBanks16.lean` +247、`Assembly.lean` 3 行 = +2/−1）。

## 5. 给编排者的 4 条

1. **落库顺序**：先 `git add -N lean/Kepler/NliBanks15.lean lean/Kepler/NliBanks16.lean`
   再 `git apply`；两件必须同 commit（16 import 15）。
2. **闸**：建议
   `LANE_FILES=Kepler/NliBanks15.lean,Kepler/NliBanks16.lean \
    bash scripts/auto_gate.sh Kepler/Assembly.lean Kepler.NliBanks16.bank_TSKAJXYGXSA_proved`
   —— 因为**唯一的删除行在 Assembly.lean**（`-theorem nliTskGXSA : bank_TSKAJXYGXSA := sorry`，
   其 statement 前缀在 add 行里逐字重现 → 默认规则 2(c) 的骨架重写形状；
   注意 `GATE_MODE=REWIRE` 会因"删除含 declaration header"拒绝，别用 REWIRE）。
   两个新文件零删除（NOTES-LANE 豁免规则 5）。若闸不便跑 Assembly，则单独跑闸
   `FILE=Kepler/NliBanks16.lean` + 人工核这 1 行 rewire。
   `NliBanks15.lean` 无 `Prop` 级总定理，定理名只需给 16（15 的定理全在 16 的审计覆盖里）。
3. **`docs/priority-queue.md` §1/§8 对表我没动**（AGENTS §5 第 4 步在闸 PASS 之后，
   且该文件当前有别的车道的 M）。
4. **数字勘误**：Assembly 的 `declaration uses sorry` 实测 **63**（不是 64），
   闭合后 **62**。`:= sorry` 字面量同样 63 → 62。抱歉不能凑成 64。
