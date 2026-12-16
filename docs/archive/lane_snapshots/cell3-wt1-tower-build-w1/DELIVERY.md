# DELIVERY — cell3-wt1-tower-build-w1（wt1 二阶塔路线 A′ 第一阶段）

日期：2026-11-20（车道墙钟 ≈ 68 min：19:50 起，20:58 收）
车道工作区 `/tmp/cell3-wt1-tower-build-w1/`；快照
`~/c17_backup/lane_snapshots/cell3-wt1-tower-build-w1/`。
主仓 tracked 文件零改动（本车道只读）。环境注记：开工时主仓带 wt2A 未提交
patch（如工单所述）；收线前该 patch 已由编排者提交（HEAD `66961454`），
主仓新出现 `IysL23*` 未跟踪件（他车道在写）——**均非本车道动作**；
本车道 `patch.diff`（纯新增）对收线时工作树 `git apply --check` RC=0。

## 0. 一句话判词

**第一阶段三件全部落地并通过车道内验收（编译 + 逐声明公理审计），但未验收：
等编排者亲编 + 亲跑 `#print axioms`。** 纯新增 3 个 Lean 文件、共 2619 行
（`patch.diff` 2637 行，`a/lean/... b/lean/...` 双侧头，主仓
`git apply --check` RC=0，未 apply）。车道内：3/3 文件 RC=0、error 计数 0、
97/97 条声明公理面恰 `[propext, Classical.choice, Quot.sound]`、零 `sorryAx`、
零新增 `axiom`/`native_decide`/`admit`。

## 1. 交付文件与状态

| 文件 | 行数 | 声明数 | 编译（岛池） | 公理审计 |
|---|---|---|---|---|
| `lean/Kepler/Text/Wt1TowerSymm.lean` | 126 | 6 | RC=0，error 0 | 6/6 标准三 |
| `lean/Kepler/Text/Wt1TowerKit.lean` | 723 | 20 | RC=0，error 0 | 20/20 标准三 |
| `lean/Kepler/Text/Wt1TowerDeriv.lean` | 1770 | 71 | RC=0，error 0 | 71/71 标准三 |

`sha256`（快照内源件）：
- Symm `921ef99c39db7f87d70915b02efb366f4871bbd1a4368f2533764c017804ed15`
- Kit `a636dddd784f9459f45eff955310d7f6371a6a0882e0e68b1f705f1452c0313a`
- Deriv `3d1de2c099bda8361c6f9fb05174d7a3c7ea6a2f10b9420814ad7495f1307398`

## 2. 三个文件的内容（工单对照）

### 2.1 Wt1TowerSymm（工单 §1 件 1）

- `nb21_dih_swap35`：槽形 `dih(u1,2,u3,2,u5,2)` 对 `u3↔u5` 不变
  （δ 为对称 Delta、`deltaX4 = u1(u3+u5-u1)`，两处 `ring` 钉定）；
- `nb21_solEuler_perm13`：槽形 `solEuler` 对 `u1↔u3` 不变
  （a 的四项逐项对称 + `ring`）；
- 加权和层：`nb21_se_sum_symm`、`nb21_dih_sum_symm`、`nb21_w1aD_swap`；
- `nb21_w1aF_symm : w1aF y4 y5 y6 = w1aF y4 y6 y5`（非负坐标），
  消费 `nb21_w1aG_explicit` / `nb21_w1aD_explicit` 重排求和。
  ⇒ 塔的 "M6 免费" 输入就位。

### 2.2 Wt1TowerKit（工单 §1 件 2）

- 定义 `matanD` / `matanDD`（SCOUT §1.5 的干净代数形，
  `t≠0` 为 `(1/(2t))(1/(1+t)-matan t)` 与
  `-(3/(4t²))(1/(1+t)-matan t)-1/(2t(1+t)²)`，`t=0` 分别 `-1/3`、`2/5`）；
- `matanD_eq_deriv`（桥到 `NliBanks13.matanDeriv`）与
  `matan_hasDerivAt : HasDerivAt matan (matanD t) t`（`-1<t`）；
- 新证明二阶：`matanD_hasDerivAt : HasDerivAt matanD (matanDD t) t`
  （`t≠0` 走公式 + 商规则；`t=0` 走三次括号 `nb12w_matan_bracket3` 的
  squeeze，两边符号统一）；
- 系列括号：`nb12w_arctan_ge_sub7`、`nb12w_artanh_ge_sub5`、
  `nb12w_artanh_le_sub7`、三次括号 `nb12w_matan_bracket3`
  （`|matan t-(1-t/3+t²/5)| ≤ (4/21)|t|³`，`|t|≤1/4`）；
- 单调性：`nb12w_arctan_gt_div`、`nb12w_artanh_lt_div`、
  `matanD_neg`（`matan' < 0` 于 `(-1,∞)`）、`nb12w_matan_strictAntiOn`。

**未含**：`|t|>1/4` 的 matan 值括号（按工单属 P1 证书层；闭式
`atan(√t)/√t` + π/atan 行走留给二阶段生成器）。

### 2.3 Wt1TowerDeriv（工单 §1 件 3）

结构（文件内 §1–§6）：
1. 钉定槽数据：`w1Dlt`（对称 Delta）/`w1DltD`/`w1DltDD`、`w1aA/B/C` 及
   一/二阶导 `w1aAD…`、`w1d4A/B/C` 及一/二阶导 `w1d4AD…`，
   以及 `deltaX`/`deltaX4` 到它们的槽等式；
2. 基础 `HasDerivAt`（二次/四次多项式助手 + 20 条基事实）；
3. 通用链规则：`w1_se_hasDerivAt`/`w1_se_hasDerivAt2`（`matan(T)/A` 槽，
   D1/D2 = SCOUT §1.1 `dSE`/`d²SE`）、
   `w1_dih_hasDerivAt`/`w1_dih_hasDerivAt2`（`W·matan(T)` 槽）、
   抽象 `t/g/W` 商规则机（`w1tOf/w1tDfun/w1tDDOf` 等 12 个定义 + 6 条定理）；
4. 槽实例：`w1tA/B/C`、`w1tAD…`、`w1tADD…`、`w1gA/B/C`、`w1gAD…`、
   `w1gADD…`、`w1WA/B/C`、`w1WAD…`、`w1WADD…` 的全部 D1/D2 `HasDerivAt`；
   盒上非零性 `w1aA/B/C_pos`、`w1d4A/B/C_pos`；
5. 槽值 + 六条展开引理（`solEuler`/`dih` 的 sqrt 钉定）+ 12 条槽值
   `HasDerivAt`（`w1SEA…`、`w1DIHA…`、`w1SEAD…`、`w1DIHAD…` 等）；
6. 组装：
   - **`w1aF_hasDerivAt_y5`（D1）**：
     `HasDerivAt (fun s => w1aF y4 s y6) (w1F1 y4 y5 y6) y5`；
   - **`w1aF_hasDerivAt2_y5`（D2）**：
     `HasDerivAt (fun s => w1F1 y4 s y6) (w1F2 y4 y5 y6) y5`。

D1/D2 值 `w1F1`/`w1F2` 是**明确的 matan/matanD/matanDD 线性组合**
（SCOUT §1.1 的形状：SE 槽 `[t'²/a]matanDD + [(t''a-2t'a')/a²]matanD
+ [(2a'²-aa'')/a³]matan`；dih 槽 `W''matan + 2W'g'matanD +
W g'² matanDD + W g'' matanD`）。

**陈述的假设面（二阶段起点，非缺陷）**：两条定理除 wt1 盒假设
`0≤y4, 0<y5, 0≤y6` 外，显式携带
- 六个非零假设（`w1aA/B/C ≠ 0`、`w1d4A/B/C ≠ 0`）——已备盒上正性引理
  `w1aA_pos`/`w1d4A_pos` 等可直接消去；
- 六个 `-1 < t` / `-1 < g` 可微域假设（`t_A/B/C`、`g_A/B/C`）——
  这是 P1 证书层的参数范围义务（SCOUT §1.5 实测 `t∈[-0.0056,0.026]`、
  `g∈[-0.357,8.22] ⊂ (-1,∞)`），本阶段不假证、不省略。

## 3. 车道内验证（非验收）

- 编译：岛池（复制式，`$LANE/pool`，`find -type l | wc -l = 0`）+
  `nice -n 19 lean` 单文件、3 槽信号量 + guard；三件 RC=0、error 计数 0
  （日志 `logs/Wt1Tower{Symm,Kit,Deriv}.log`）。
- 公理审计：独立探针 `probe/audit_{symm,kit,deriv}.lean` 逐声明
  `#print axioms`；97/97 恰标准三，零 `sorryAx`
  （日志 `logs/audit_{symm,kit,deriv}.log`）。
- 数学独立复核（不依赖 Lean 证明项，只复核陈述/定义式）：
  1. **符号验证**：把 `w1tDfun/w1tDDOf/w1gDfun/w1gDDOf/w1WDfun/w1WDDOf`
     逐字翻译为 sympy，对 A/B/C 三槽验证
     `t'=d/dt(t)`、`t''=d/dt(t')`、`g'=d/dt(g)`、`g''=d/dt(g')`、
     `W'=d/dt(W)`、`W''=d/dt(W')` —— **15/15 全 True**；
  2. **数值验证**：把 `w1F1`、`w1F2` 按 Lean 定义翻译为 mpmath (50 dps)，
     与 build 车道 `w1eval.w1aF` 的有限差分对照：D1 于 4 点
     （worst/kink/corner/mid）相对误差 ≤ 1.7e-35；D2（二阶差分）相对误差
     ≤ 2.6e-24。
- 勘误（过程）：`w1WDDOf` 初版把 `W''` 分母写成 `A⁸`（应 `A⁴`），
  符号验证抓出、已修（最终版通过 15/15 符号验证；见 Evidence.md）。
- patch：`patch.diff` 三文件纯新增、头 `a/lean/... b/lean/...`，
  主仓 `git apply --check` RC=0（只校验未 apply；apply 后主仓 `git status`
  无 `Wt1Tower` 项）。

## 4. 环境注记（给编排者）

- Lean 4.32.2 下 `lean -o` 对 cwd-root 之外源文件报
  `input file ... must be contained in root directory`；工单给的
  `/tmp/land-batch-w1/orch_compile.sh` 无 `-R`，故本车道用**新文件名**
  `$LANE/orch_compile_root.sh`（同 guard/信号量协议 + `-R $LANE/src`，
  PR-44 口径：不改在飞脚本）。快照内含该脚本。
- 池内唯一 symlink 来自主仓 `.lake` 自带的
  `Kepler/LP/W6Align/W6Align` 自指环（源即链接）；已仅删池内副本，
  快照池外 `find -type l | wc -l = 0`。主仓未动。

## 5. 未闭项 / 二阶段 handoff 起点

1. **域假设**：六个 `-1<t`/`-1<g` 未从盒界推出。建议二阶段第一步：
   `Δ ≥ -40`（U/V/W 形）⇒ `t > -4a²` 干净；三个 `g > -1` 用
   `4Δ + y5²E² > 0` 的多项式不等式（实测余量肥；nlinarith/顶点证书待试）。
2. **P1 证书层**（本阶段明令不做）：消费 `w1SEAD…`/`w1DIHAD…`/`w1F1`/`w1F2`
   与 `w1aA_pos` 等；值括号 `|t|>1/4` 用 Kit 的闭式 + π。
3. **D2 形**：`w1tADD/w1gADD/w1WADD` 是原始商规则形（非 SCOUT 的逐项
   因式化原子表），但已是 matan 线性形且逐项可展开；若 P1 需要
   `[t'²/a]` 式的原子分组，再做 `w1F2` 的 re-association 引理（纯 ring）。
4. **Deriv 行数 1770 > 工单估 500–850**：超出来自 (a) 6 槽 × D1/D2 的
   显式商规则定义，(b) 通用 `t/g/W` 机。全部真证、97/97 审计通过；
   提请编排者知悉（非造假、非捷径）。
5. 本阶段**不含**任何 P1/棱/肥点/Assembly 接线；`Assembly.lean` 未动。

## 6. 验收口径（重述）

**本交付未验收。** 需编排者：
① 模块级 `lake build Kepler.Text.Wt1Tower{Symm,Kit,Deriv}`（或岛协议
`lean -o` + `LEAN_PATH` 探针）；② 亲跑独立探针的 `#print axioms`
（本快照 `probe/audit_*.lean` 可直接复用，注意 `import` 面按最新叶闭包）；
③ error 计数 0 与 axioms 双检（PR-14/15/48）。车道日志只作参考，不作验收。
