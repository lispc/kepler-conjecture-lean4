# DELIVERY — bodyclosed-w2b（ClosedSyKit 上游 kit + LA23 收口 + LA18 叶退役）

- 车道：bodyclosed-w2b。日期：2026-11-02。发车基线 HEAD = **10173c32**；主仓 tracked 全程零改动（`git status --porcelain` 空，末次复核在现 HEAD = bb3de127）。
- **运行中基线前进记录**：本车道运行期间编排者落库 b5cde927（la25-rhonode1-w1）+ bb3de127；`git diff --stat 10173c32..HEAD -- LocalAuto18.lean LocalAuto23.lean` 为空（两文件字节不变），kit 对现 HEAD `git apply --check` PASS；影子编译（09:46–09:52）全部消费重编后的现 HEAD olean，证据按新基线有效。
- scratch = /tmp/bcw2b/（探针 10 发，全部单进程串行 + `nice -n 19` + `script` pty 日志，读时 `tr -d '\r'`）。
- 交付目录 = `$S/bodyclosed-w2b/`：`kit-bcw2b.diff`、`DELIVERY.md`（本文）、`Evidence.md`、`logs/`（8 份）、`probes/`（axprobe.lean / gb2probe.lean 可复跑源）。

## 0. 一句话结论

**三件全部达成并编译实证**：① 新模块 `ClosedSyKit.lean`（LA18 载体段 `:147–:237` 逐字 `_cs` 孪生 + `POWER_MOD_FUN_cs` + 巨人债根 `CLOSED_SY_cs` + G-B1 `_cs` 重定向）整编译 RC=0、恰 1 个 axiom-gap（`CLOSED_SY_cs`）；② LA23 一行 import + 私有 G-B2 + `bodyClosed_p23` 体内三行装配完成换位——RC=0，`#print axioms bodyClosed_p23 = [propext, sorryAx, Classical.choice, Quot.sound]` 且 sorryAx 唯一入口 `CLOSED_SY_cs`，词面 47→46、警告 34→33；③ LA18 `CLOSED_SY_p18` 经定义层孪生桥重定向（语句冻结逐字），叶 sorry 退役——词面 20→19、警告 15→14，债并入 `CLOSED_SY_cs` 单根。e2e 预期：`bodyClosed_p23` 出列（债边改挂 parent=LA23 装配的 `CLOSED_SY_cs`）、`CLOSED_SY_cs` 进列，SORRIED 根数计数不变；`CLOSED_SY_p18` 本就不在路径（其公理面经新根传递含 sorryAx，属预期合并形态）。

## 1. 交付物：kit-bcw2b.diff（三段，git 仓相对双头）

```
$ git apply --check kit-bcw2b.diff   # PASS（对 10173c32 与 bb3de127 皆验）
$ git apply --stat kit-bcw2b.diff
 lean/Kepler/Text/ClosedSyKit.lean  | 227 +++++++++++++++++++++++++++++++++++++
 lean/Kepler/Text/LocalAuto23.lean  | 143 ++++++++++++++++++++++++
 lean/Kepler/Text/LocalAuto18.lean  |  22 ++--
 3 files changed, 382 insertions(+), 10 deletions(-)
```

`--stat` 恰三路径 ✓（新文件段 `a/dev/null → b/lean/Kepler/Text/ClosedSyKit.lean`）。

### 1a. 新模块 ClosedSyKit.lean（+227，namespace Kepler.Text）

import 只许四项照办：`LocalAuto1 / SphereKit / LocalAuto4 / Mathlib`（无 `open Classical`，文件级 `open Kepler.Geom Set`；无 `set_option`）。逐字孪生件（体与 docstring 逐字照录，名 `_p18`→`_cs`）：

| 件 | LA18 原位 |
|---|---|
| `torsor_cs` / `constraintSystem_cs` / `stableSystem_cs` / `rowV3_cs` / `CONDITION2_SY_cs` / `BSY1body_cs` | :147/:154/:164/:173/:178/:185 |
| `POWER_MOD_FUN_cs`（证明逐字照录） | :210 |
| `SYset_cs` | :232 |
| `CLOSED_SY_cs`（语句逐字孪生 LA18:238；`:= by sorry`；docstring 注明「bodyClosed 战役 W3–W7 目标；HOL CLOSED_SY WJSCPRO.hl:63-3174；SF-89b/bodyclosed-recon 路线 B 债根」） | :238 |
| `bcw2b_row_fin_cs` / `bcw2b_row_nat_cs`（private，= bcw2 的 row 桥 p18→cs） | （bcw2 kit 块） |
| `bcw2b_bodyClosed_of_SYset_cs`（**G-B1**，bodyclosed-w2 代码逐字重定向 `SYset_p18`→`SYset_cs`、`rowV3_p18`→`rowV3_cs`） | （bcw2 kit 块） |

**边界注记**：区间 `:147–:237` 内的 `MainNonlinearTerminalV11_p18`（:195）与 `mainNonlinearTerminalV11_p18`（:204）**未孪生**——二者不属 SY 载体链（本波 G-B1/G-B2/巨人目标零消费，且其依赖 `h0`/LA1 语境独立），按「本波按需最小」略去；W3+ 需要时补孪生（纯 def，无连锁）。

### 1b. LA23（+143/−10 行级；仅三个改动区）

1. **import 行**：头部加 `import Kepler.Text.ClosedSyKit`（一行）。
2. **私有 G-B2**（`bcw2b_stableSystem_cs_of_p23`，private，插在 `continuousOn_tauFun_p23` 之后、`bodyClosed_p23` docstring 之前）：bodyclosed-w2 的 `bcw2_stableSystem_p18_of_p23` 逐字照搬，重定向 `torsor_cs` / `stableSystem_cs` / `POWER_MOD_FUN_cs`；`stableSystem_p23` / `cstab_p4` 原样。零 proof debt（`#print axioms` 干净三，见 §3）。
3. **`bodyClosed_p23` 区（:1596 附近）**：陈述逐字冻结（含 6 行 docstring 尾追加 `EXECUTED (bodyclosed-w2b)` 记录性注释，语句本体零改动）；体 `by sorry`（:1603）→ 装配四行：

```lean
  obtain ⟨a, b, J, hcar, hsa, hsb⟩ := hstab
  obtain ⟨Jf, hsys_cs⟩ := bcw2b_stableSystem_cs_of_p23 hcar
  exact bcw2b_bodyClosed_of_SYset_cs aR bR _ _
    (fun p q => hsa p q) (fun p q => hsb p q) (CLOSED_SY_cs hsys_cs (by omega) hm)
```

不触 :867 tri-stable 区、不触 :1606+（HDPLYGY/tauStar 区，case3 车道属地）——diff 可验，唯一语句级 hunk 即 bodyClosed_p23 体。

### 1c. LA18（可选件，+22 行级）

1. **import 行**：`import Kepler.Text.ClosedSyKit`（LocalAuto1/SphereKit 之后、LocalAuto4 之前）。
2. **`CLOSED_SY_p18`（:238，语句逐字冻结）**：体 `:= by sorry` → `:= CLOSED_SY_cs (d := d) _hsys _hk1 _hk2`（定义层孪生桥；`(d := d)` 见 Evidence API-2）。`BOUNDED_SY_p18` / `WJSCPRO_p18` 及全部既有件零改动。

## 2. 编译实证（EV32，全串行 nice19 + script pty）

| 发 | 内容 | RC | sorry 警告 | errors | 要点 |
|---|---|---|---|---|---|
| kitsy-try0 | 首发用发车令配方 `LEAN_PATH=$O:$LP` | 1 | — | 1 | **复现 bcw2 trap#13**：`$O/Kepler/Text/LocalAuto1.olean does not exist` 硬错（主仓 olean 在场仍不回退搜索）。解法见 Evidence API-1（符号链接农场） |
| **kitsy** | ClosedSyKit 整编译 `-o/-i`（olean 301KB） | **0** | **1**（:126 CLOSED_SY_cs） | 0 | 全部 `_cs` 孪生 + G-B1 一次通过 |
| **la23** | LA23 副本整编译（olean 3.58MB） | **0** | **33**（基线 34，见 la23base） | 0 | 装配收口；:1732（bodyClosed_p23）**不在**警告行清单 |
| **la18** | LA18 副本整编译（olean 4.72MB） | **0** | **14**（基线 15，见 la18base） | 0 | :239（CLOSED_SY_p18）**不在**警告行清单——叶退役 |
| la23base | 主仓原版 LA23 整编译（对照） | 0 | 34 | 0 | 差 −1 = bodyClosed_p23 自身 |
| la18base | 主仓原版 LA18 整编译（对照） | 0 | 15 | 0 | 差 −1 = CLOSED_SY_p18 自身 |
| **axprobe** | 影子 LA23+LA18 消费探针 `#print axioms`×4 + `#check`×4 | **0** | — | 0 | §3 原文 |
| **gb2probe** | 私有 G-B2 逐字外置探针 | **0** | — | 0 | §3 原文（`choice` 显示形 = trap#11） |

首编失败后所有源经两处返工再编：横幅注释去 "sorry/admit/native_decide" 词面（保持计数口径干净，承 bcw2 教训）；LA18 桥补 `(d := d)`（API-2）。

## 3. `#print axioms` 原文（axprobe.log / gb2probe.log 逐字）

```
'Kepler.Text.bodyClosed_p23' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.CLOSED_SY_cs' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.bcw2b_bodyClosed_of_SYset_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CLOSED_SY_p18' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'_private.Kepler.Text.Bcw2bGb2Probe.0.Kepler.Text.bcw2b_stableSystem_cs_of_p23_probe'
    depends on axioms: [propext, choice, Quot.sound]
```

- `bodyClosed_p23` = 发车令目标面 **逐字命中**；装配链 G-B2（净三）→ `CLOSED_SY_cs`（唯一 gap）→ G-B1（净三）⟹ sorryAx 唯一入口 = `CLOSED_SY_cs`。
- `CLOSED_SY_p18` 仍显示 sorryAx = **传递继承新根**（预期）：其自身 sorry 词面/警告已退役（§4），债根唯一化由 axiom 面继承语义如实反映。
- `#check` 四条签名与冻结语句逐字同形（axprobe.log）。

## 4. sorry 计数（三口径）

| 文件 | 词面 `\bsorry\b` | 编译警告（声明级） | term 级 `^\s*sorry\s*$` |
|---|---|---|---|
| LA23 | 47 → **46** | 34 → **33** | 34 → **33** |
| LA18 | 20 → **19** | 15 → **14** | 15 → **14** |
| ClosedSyKit（新） | **1**（恰 `CLOSED_SY_cs`） | **1** | **1** |
| 新件净增 gap | — | — | **+1（CLOSED_SY_cs），净 0** |

LA18 既有 `native_decide`（1 处）与全部既有 sorry 件零改动。

## 5. BFS 无环证据（bfs.log，python 全仓 import 闭包）

- ClosedSyKit 闭包 = 72 个仓内模块（Geom.* 9 + Text.* 36 + Statement/PA6 + Mathlib 子集），**不含 LA18 / LA23 / LA24 / LA27**；
- LA23 副本闭包（ClosedSyKit + LA1/LA4/LA9/SphereKit）**不含 LA18**；
- LA18 副本闭包 93 模块（含既有 LA27→LA24/25/35→LA23 链），ClosedSyKit 闭包无任何模块回指 ClosedSyKit ⟹ 新边零环。

## 6. e2e 预估与落地注记

- reach-map：根 `bodyClosed_p23` 脱 SORRIED，其债边改挂 `CLOSED_SY_cs`（parent = LA23 `bodyClosed_p23` 装配）；`CLOSED_SY_p18` 维持不在路径。SORRIED 根数**计数不变**（换位不增减）。
- LA24 三 CASE 锥（经 `fullStable_of_isScsV39` 喂 `hstab`）SORRIED 计数不变——`bodyClosed_p23` 本就在其上游，形态零变。
- 落地：新模块入 `lean/Kepler/Text/`（lakefile glob 自动收录）；两条新 import 边（LA23→ClosedSyKit、LA18→ClosedSyKit）由 §5 证无环。
- **落地勿带**：`probes/` 两文件与 scratch 内 Bcw2bAxProbe/Bcw2bGb2Probe 模块名（Kepler.Text.Bcw2b*）不得入仓。
- **与旧 kit-bcw2.diff 互斥**：若日后考虑落库 bodyclosed-w2 的 LA18 块（`bcw2_bodyClosed_of_SYset` 等），须先剔除——G-B1 已由 `_cs` 版在 ClosedSyKit 承担，双落会双实现（无名冲突但冗余）；G-B2 已在 LA23 私有承担。

## 7. 缺口与预算

- 缺口：① `CLOSED_SY_cs` 本体仍未证（W3–W7 巨人波，落点已就绪：`POWER_MOD_FUN_cs` 已获 G-B2 消费点）；② `MainNonlinearTerminalV11` 孪生未做（见 §1a 注记，无连锁）；③ LA18 词面 19 中含既有横幅注释外的真实债 14 件（SLICE/LKGRQUI 传染面），本波不动。
- 预算：探针/编译 10 发（含 1 发配方失败），墙钟 ~35 分钟 / 2.5h，工具调用 ~38/110。主仓 tracked 零改动；未触 `lake`、`lean/.lake/`（农场只读建链接）、禁写目录。
