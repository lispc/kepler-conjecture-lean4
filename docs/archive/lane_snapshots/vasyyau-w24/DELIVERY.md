# DELIVERY — lane `vasyyau-w24` (VASYYAU 闸族第 24 笔)

**结论：DONE（PARTIAL 无，UNRESOLVED 无）**

在 `lean/Kepler/Text/VasMasterKit.lean` 追加公共定理 `VASYYAU_kit`，
把 LA1 四 master 的最后一条 `VASYYAU_concl` 追平到下游 kit 面。
`#print axioms Kepler.Text.VASYYAU_kit` = `[propext, Classical.choice, Quot.sound]`。

| 项 | 值 |
|---|---|
| 起点 HEAD | `131e6f3a498027fbeefeda82ea8d0dac6238f1ce` |
| 落点文件 | `lean/Kepler/Text/VasMasterKit.lean` |
| 新增定理 | `VASYYAU_kit`，**:1703 起**（陈述 :1703-1713，证明体 :1714-1819） |
| diff | `1 file changed, 140 insertions(+)`, **0 deletions** |
| import 变化 | 新增 1 行 `import Kepler.Text.VasArcKit`（:49）；`rg "^import .*VasMasterKit" lean/Kepler` = **0**，无环 |
| 岛编 | RC=0，error **0**，warning **0**（`sorry` 声明 0，双检） |
| 陈述同形 | name-normalized diff = **IDENTICAL**（机械核 + `example` 探针双证） |
| pending 公理 | 四 kit 公共面均标准三；`VASYYAU_concl`（LA1 双胞胎）仍 `sorryAx`（上游未动） |
| 根面 | md5 = **`246e952cde4498a802ca0aabe6842d79`**（589 行），逐字节同基线 |
| `git apply --check -p1`（clean worktree） | RC=0 |

## 1. 陈述逐行对表（vs `lean/Kepler/Text/LocalAuto1.lean:5303`）

`VASYYAU_kit` 的陈述是 LA1 `VASYYAU_concl` 的**逐字复制**（含缩进/断行），
仅改定理名。机械核（`b/` 中脚本产物，见 Evidence §2）：

```
LA1 lines: 10  kit lines: 10
NAME-NORMALIZED IDENTICAL: True
```

三段式验收：
1. 行级文本 diff（name-normalized）= 相同；
2. `example` 探针把 LA1 原文陈述**重打一遍**并用 `VASYYAU_kit h` 收口，
   编译通过（`logs/probe1.log`）⇒ 不仅是 defeq，连 binder 顺序 / 假设个数 / 属性
   位置都一致；
3. `#check @Kepler.Text.VASYYAU_kit` 打印的 type 与 LA1 原文逐字同形。

## 2. 证明骨架与 HOL 分支映射

HOL 正文：`lean/scripts/local/VASYYAU.hl:2364-2844`（`prove_by_refinement`）。
`prove_by_refinement` 只对首个目标逐元素作战术，故分支归属以**机器证据**（编译
通过 + axioms）为准；下述映射是实测落地形态，与 HOL 列表顺序对得上。

| 支 | 前提 | Lean 消费件 | HOL 行 |
|---|---|---|---|
| 入口 | `SCS_A_2_p27 s his p` ⇒ `2 ≤ a(p,p+1)`，split `=2` / `2<` | `SCS_A_2_p27` | :2395 |
| A | `a(p,p+1) = 2`：第一等式 | `PWEIWBZ_kit h s v p …` | :2407 |
| A' | 同支第二等式：`NUXCOEAv2@(l=p, j=p+1)` | `NUXCOEAv2_p28 s 4 v p (p+1)`；`haj` 由 `SCS_A_SYM + dist_comm + h1`，`hbj` 由 `CONDTION_A_LT_B + SCS_A_2` | :2469 |
| B | `2 < a(p,p+1)`：`SCS_A_2_p27 s his (p+3)` + `Periodic2 s.a 4` ⇒ `2 ≤ a(p+3,p)` | `SCS_A_2_p27`, `hpa4 (p+3) p).2` | :2485 |
| B1 | `a(p+3,p) = 2`：`PWEIWBZ@(p+3)` + `NUXCOEAv2@(l=p, j=p+3)`，**一次调用给两条等式** | `PWEIWBZ_kit … (p+3)`, `NUXCOEAv2_p28 s 4 v p (p+3)`；`hj` 用第二析取 `(p+4)%4 = p%4` | :2494-2558 |
| B2 | `2 < a(p+3,p)`：两条单位边 | `A_NOT_EQ2_IMP_B_p25 @p / @p+3` → `PRO_ADD_NOT_IN_SCS_M_p25 @p / @p+3` → `B_LE_2h0_2_SCS_M_4_pair_p25 @p` → `B_LE_2h0_IMP_B_p25 @p+1 / @p+2` → `YEBWJNG_kit @p+1 / @p+2` | :2565-2584 |
| B2' | 收官：arc 双等式 | `vasArcKit_2b s v p … h2a h2b hnc haff hlunar h12 h23` | :2594-2844 |

公共生产者（各支共用）：`pweiwbz_str_arc h s v p his hb hk hv hstr` 给
`¬Collinear3 0 (v(p+1)) (v(p+3))` / `v p ∈ affGt {0} {v(p+1),v(p+3)}` /
`¬Lunar …`——正是 `NUXCOEAv2_p28` 与 `vasArcKit_2b` 要的 `hnc/haff/hlunar`。
`NUXCOEAv2_p28` 要的 `haz` 就是 `scsIsStr` 的定义体（`exact hstr` 直接过）。

`¬scsIsStr` 三处（B2 支的 `p+1 / p+2 / p+3`）**全部**走
`pweiwbz_str_uniq h s v his hk hv p (p+k) hstr ·` + `omega`。
**未消费**任何带 `sorryAx` 的孪生件：`WGDHPPI_*`、`NOT_STR_IN_CASES_4{,_1}_p25`、
`TUAPYYU_IMP_CASES_p25`、`delta4_y_imp_obtuse_p22` 一条都没出现。

## 3. import 变化说明

新增 `import Kepler.Text.VasArcKit`（唯一新增 import），理由是 B2 支的收官件
`vasArcKit_2b` 在该模块。无环证明：
* `rg "^import .*VasMasterKit" lean/Kepler` = **0**（VasMasterKit 是 DAG 汇点，无下游）；
* `VasArcKit` 只 import `LocalAuto1{8,22,25,28}` / `PackingAuto25` / `YebwjngKit`，
  全部在 VasMasterKit 既有 import 闭包内或上游。

## 4. 编译 / 探针原始输出摘要

见 `logs/` 与 `Evidence.md`。

* `logs/compile4.log`：岛编 `lean -R <wt>/lean -o /tmp/…/Kepler/Text/VasMasterKit.olean`，
  **RC=0**，`error` 0 行、`warning` 0 行（⇒ `declaration uses 'sorry'` = 0）；
  peak RSS 6.05 GB，olean 2 076 064 B。
* `logs/probe1.log`：`#check` + `example` 陈述同形 + 5 条 `#print axioms`，**RC=0**：
  ```
  'Kepler.Text.VASYYAU_kit'  depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.PWEIWBZ_kit'  depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.WKZZEEH_kit'  depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TUAPYYU_kit'  depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.VASYYAU_concl' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
  ```
  末行是 LA1 上游双胞胎（本笔**未动**，`sorry` 仍在），作为对照。
* `logs/rootface.log`：主仓 `lake env lean Kepler/Final.lean`，RC=0，
  `md5 -q` = **`246e952cde4498a802ca0aabe6842d79`**，589 行 = 585 native + 标准三 + `sorryAx`，
  与 AGENTS §1 基线逐字节同。

## 5. `git apply --check` 输出

在 clean worktree（`git stash` 后）执行：

```
Checking patch lean/Kepler/Text/VasMasterKit.lean...
CHECK_RC=0
```

patch 已落 `~/c17_backup/lane_snapshots/vasyyau-w24/patch.diff`（156 行，`-p1`）。

## 6. 禁项自检

`grep "^+" patch.diff | grep -v "^+++" | grep -nE "\baxiom\b|\badmit\b|\bnative_decide\b|\bsorry\b"`
⇒ **无命中**（rc=1）。删除面 **0 行**。

## 7. UNRESOLVED

无。

## 8. 归零后的 LA1 四 master 面

`WKZZEEH_kit` / `TUAPYYU_kit` / `PWEIWBZ_kit` / **`VASYYAU_kit`** —— 四者齐备。
LA1 侧 `*_concl` 仍是 `sorry`（上游 registry 占位，按章程由编排者走 LocalConcl
discharge 或后续 wave 处理；本笔按工单只做 downstream kit 面）。
