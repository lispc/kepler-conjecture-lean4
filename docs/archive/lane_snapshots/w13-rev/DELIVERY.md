# W13-rev 交付：W13a-ii — straight 支 `ConvexLocalFan V' E' FF'` 收口（新文件 261 行，6 件）

- 开工基线 HEAD **`b96549a2`**（W13A 已落库；W12E–P、W13A、LA7 零改动）。
  **`git apply --check` 复核于 HEAD `e4228562`**（本车道工作期间其它车道落库，HEAD 已前移；
  new file 补丁与这些 commit 无交集，RC=0 PASS）。
- 新文件 `lean/Kepler/Text/LocalAuto7W13B.lean`（**261 行**），
  `import Kepler.Text.LocalAuto7W13A` + **`import Kepler.Text.LocalFanPerimeterGeneric`**（唯一新增 import）。
- 主仓 tracked 零改动：`git status --short` **空**；车道工作目录 `/tmp/w13-rev/`。

## B1. 件数 / 行数（6 公开 + 4 私 + 2 重排小件）

| # | 件 | 可见性 | 行（声明块） | 行数 | 陈述 |
|---|---|---|---|---|---|
| 1 | `p13b_collinear3_comm` | private | 31–36 | 6 | `Collinear3 a c b → Collinear3 a b c` |
| 2 | `p13b_ncollinear3_comm` | private | 37–39 | 3 | 否命题版 |
| 3 | `p13a_ncol_ivs_rho` | **public** | 46–55 | 10 | `¬ Collinear3 0 ιv ρv` |
| 4 | `p13a_azim_same` | **public** | 62–82 | 21 | `∀ z, azim 0 w (r w) z = azim 0 w (ρw) z`（`w ∈ V'`） |
| 5 | `p13a_azim_le_pi` | **public** | 89–98 | 10 | `azimInFan (w, r w) E' ≤ π` |
| 6 | `p13b_azim_rho_ivs` | private | 105–124 | 20 | `azim 0 (ρv) (ρ(ρv)) ιv = azim 0 (ρv) (ρ(ρv)) v` |
| 7 | `p13b_pre_eq_ivs` | private | 129–145 | 17 | `w ≠ ρv ⇒ pre w = ιw` |
| 8 | `p13b_pre_of_eq_rho` | private | 148–161 | 14 | `w = ρv ⇒ pre w = ιv` |
| 9 | `p13b_old_wedge_le` | private | 166–175 | 10 | `u ∈ V ⇒ azim 0 w (ρw) u ≤ azim 0 w (ρw) (ιw)` |
| 10 | `p13a_wedgeInFanGe_FF'` | **public** | 183–204 | 22 | `wedgeInFanGe (w, r w) E' = wedgeGe 0 w (r w) (pre w)` |
| 11 | `p13a_wedge` | **public** | 214–234 | 21 | `V' ⊆ wedgeInFanGe (w, r w) E'` |
| 12 | `p13a_convex` | **public** | 239–250 | 12 | **`ConvexLocalFan V' E' FF'`**（A1 装配形） |

声明块合计 **166** 行（`theorem` 行到证明末行，不含 docstring）；其余 95 行 = 文件头 20 +
12 个 docstring 块 29 + 7 个 `/-!` 节标题 7 + 探针节标题 1 + `#print axioms` 6 + `end` 1 + 空行 31。

## B2. 验收（唯一语言 `#print axioms`）

### B2.1 岛编译（单文件，RC=0，3.82 s，0 error / 0 warning）

```
'Kepler.Text.p13a_ncol_ivs_rho' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_azim_same' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_azim_le_pi' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_wedgeInFanGe_FF'' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_wedge' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13a_convex' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w13b.log`；`/usr/bin/time -l` 同次记录：3.82 s、峰值 RSS 5.60 GB、0 swaps，`logs/time_w13b.log`。）
**6/6 标准三，零 `sorryAx`。**

### B2.2 独立 olean 审计（symlink farm 新环境，RC=0）

独立 olean：`lean -R /tmp/w13-rev/island -o /tmp/w13-rev/out/Kepler/Text/LocalAuto7W13B.olean`
（RC=0，3.41 s，`logs/olean_build_w13b.log`）。审计 farm `/tmp/w13-rev/farm`
（`Kepler/` 86 项 + `Kepler/Text/` 948 项符号链接，`LocalAuto7W13B.olean` 指向车道 olean，
**LEAN_PATH 已剔除主仓 build 目录**），探针 `audit_w13b.lean` 只 import 模块：**6/6 标准三，零 `sorryAx`**

```
'Kepler.Text.p13a_ncol_ivs_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13a_azim_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13a_azim_le_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13a_wedgeInFanGe_FF'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13a_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13a_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`logs/audit_w13b.log`。）审计同时证明**新增 import `LocalFanPerimeterGeneric` 不带 `sorryAx`**
（`p13w_convexLocalFan_p2_of_clf` 的信任类别 = 标准三，被 `p13a_azim_le_pi` / `p13b_old_wedge_le` 消费）。

## B3. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0；`axiom` 7 处命中**全部是 `#print axioms`
  探针行（6）与探针节标题（1）**，无 `axiom` 声明。
- **comment-depth**：token 扫描 `blocks_opened=24 / blocks_closed=24`、max depth **1**、final **0**、
  无负深度（`tools/comment_depth.py`）；`-/` 共 24 处，全部是 24 个注释块的闭合符，**正文无提前闭合**
  （对照已落库 W13A：7/7、max 1、final 0）。
- **起编并发**：三次 `lean` 起编前 `ps aux | grep 'bin/lean'` 均为 **0**；只跑单文件
  `nice -n 19 lake env lean`，无 `lake build` / `auto_gate.sh` / 地图仪器。
- **规模**：261 行 < 450；单件最长 21 行。
- **陈述改动**：零（全部是**新增**定理；未碰 W12E–P / W13A / LA7 任何一行）。
- 编译迭代 2 轮（第 1 轮 6 个机械 error：p1/p2 同体但语法不同导致 `rw` 匹配失败 ×4、`if_pos`
  pattern ×1、`obtain … rfl` on `Prod` ×1；第 2 轮 RC=0），未触发结构性卡死。

## B4. patch

`patch_w13b.diff`：new file **+261 / −0**（`git apply --stat` 同）；主仓 `git apply --check -v`
**PASS（RC=0）**。sha256：源 `801bda74…`（`/tmp/w13-rev/` 与快照目录两处一致）、patch `996047b9…`。

## B5. 与 §A9 / §A10 估行偏差（**支 2 消解**）

| 件 | A9/A10 估 | 实测（声明块行） | 偏差 |
|---|---|---|---|
| `p13a_azim_same` | 40–70 | **21** | −19 … −49 |
| `p13a_azim_le_pi`（含支 2） | 60–100 | **10** | **−50 … −90（支 2 消失）** |
| `p13a_wedge`（本体 + 5 私件） | 90–120 | **82**（21+20+17+14+10） | −8 … −38 |
| `p13a_convex` | 10 | 12 | +2 |
| **计划四件小计** | **200–300** | **125** | **−75 … −175（低于下界）** |
| A9/A10 未列的新件 | — | 41（`p13a_ncol_ivs_rho` 10 + `p13a_wedgeInFanGe_FF'` 22 + 重排小件 9） | +41 |
| **声明合计** | — | **166** | — |
| **文件总行** | — | **261** | 命中 200–300（但结构与估不同） |

**§A10 的「支 2 需先证同向 azim 等式（+30–50）」未成立——支 2 在 azim 半不存在**：

1. `IN_V_IMP_AZIM_LESS_PI`（LocalAuto9:1389）的结论是 `∀ w ∈ V, azim 0 v (ρv) w ≤ π`，
   **对 `V` 的任意点成立**，不限于 `ιv`。而 `pre w ∈ V' ⊆ V`（`p12e_pre_spec` + `p12b_V_subset`）。
   故 `p13a_azimInFan_FF'` → `p13a_azim_same` → `IN_V_IMP_AZIM_LESS_PI` 在顶点 `w`、点 `pre w`
   上**一步到位**，`pre w = ιw` 与 `pre w = ιv` **两支无需拆分**。
   （HOL 3306-3313 也是这个形态：`IN_V_IMP_AZIM_LESS_PI` 直接 `SPEC u` 后 `MATCH_MP_TAC`。）
2. A10 指出的同向等式 `azim 0 (ρv) (ρ(ρv)) ιv = azim 0 (ρv) (ρ(ρv)) v` **确实需要**，
   但用在 **wedge 半**（HOL 3336-3355），不在 azim 半 ⇒ 落成私件 `p13b_azim_rho_ivs`（19 行），
   总账未超。
3. 真正的 case split 是 **`w = ρv`**（不是 `ρw = v`）：`pre w` 的两种识别按 `w = ρv` 分
   （`p13b_pre_of_eq_rho` / `p13b_pre_eq_ivs`），而 `p13a_azim_same` 的分支按 `ρw = v` 分。
   两者是**不同的**二分——A10 混用了一处（写成「支 2：`pre w = ιv` 当且仅当 `w = ρv`」是对的，
   但把它当成 azim 半的分支则多算了）。
4. 唯一超 A9 预期的是**新增件** `p13a_wedgeInFanGe_FF'`（21 行）：把
   `wedgeInFanGe (w,r w) E'` 展开成 `wedgeGe 0 w (r w) (pre w)`。走
   「新扇 `localFan_p2`（`p12p_localFan_p3`）+ `DETERMINE_WEDGE_IN_FAN` + `p12e_azim_fwd` +
   `wedgeInFanGe_eq_wedgeInFanGe_p3`（配 `p12c_FAN`）」，**没有**重推 `sigmaFan = pre w`
   （W13A 里 `p13a_azimInFan_FF'` 的 20 行 `hsig` 推导不必复制）。

## B6. 第一步 `#check` 侦察结论（工单要求「先报」）

| 候选 | 结论 |
|---|---|
| **`AZIM_SAME_RAY`** | **树内不存在**（全 `Kepler/**/*.lean` grep = 0 命中） |
| `AZIM_SAME_WITHIN_AFF_GE` | **存在**（LocalAuto7:863，public）：`v ∈ affGe {a}{u,w} → ¬Collinear3 a u v → ¬Collinear3 a u w → azim a u v z = azim a u w z` |
| `AZIM_SAME_WITHIN_AFF_GE_ALT` | **存在**（LocalAuto7:888，public）：`… → azim a u z v = azim a u z w` |
| `p12a_azim_pi_alt` | **存在**（W12A:104），但**本批未用** |
| 其它「同向射线 azim 不变」件 | 无（`AZIM_DIHV_SAME_STRONG` 是 dihV 桥，不吃同向） |

⇒ **工单 ① 的自证分支（估 30–50）未触发，实际 0 行**：`AZIM_SAME_WITHIN_AFF_GE(_ALT)` 配
`p12b_straight_mem`（`v ∈ affGe {0}{ιv,ρv}`）已足够；两处非共线前提按 HOL 原路用
`COLLINEAR_WITHIN_AFF_GE_COLLINEAR` + `p12b_straight_mem` 反证（撞
`LOCAL_FAN_CHARACTER_OF_RHO_NODE2` / `LOFA_IMP_NOT_COLL_IVS`）。故**未拆 B/C 两文件**。

## B7. 接口对照表（W13b / W13c 可用）

`p13a_convex` 签名（**W13b/W13c 的直连入口**）：

```
p13a_convex (hcl : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
  (hg : Generic V E) {v w0 : V3} (hv : v ∈ V) (hw0 : w0 ∈ p12b_V V v)
  (hpi : interiorAngle1 (0:V3) FF v = Real.pi) (hcard : 3 ≤ V.ncard)
  (hcard3 : 3 ≤ (p12b_V V v).ncard) :
  ConvexLocalFan (p12b_V V v) (p12b_E V FF v) (p12b_FF V FF v)
```

八槽与 `p12p_LocalFan` / `p12c_FAN` / `p12p_localFan_p3` **完全一致**（可直接拼 `WSEWPCH_final`）。

供 W13c（perimeter）复用：`p13b_pre_eq_ivs`（`w ≠ ρv ⇒ pre w = ιw`）与
`p13b_pre_of_eq_rho`（`w = ρv ⇒ pre w = ιv`）正是 A7 路线第 4 步「其余点 `sum` 逐点相等」所需的
`pre/ι` 不动性；`p13a_azim_same` 是 `azim` 层面的同一事实。**二者仍是 private**——若 W13c 需要，
落库时改 public（一行）或 W13c 自带同形件。

## B8. 落库建议

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w13b.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w13b.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W13B.lean p13a_convex
```

建议 commit message：
`LocalAuto7W13B 落库: W13a-ii straight 支 ConvexLocalFan V' E' FF' 收口 261 行 6 件 (6/6 标准三, RC=0 0 error/warning); azim 半支 2 消解 (IN_V_IMP_AZIM_LESS_PI 覆盖 pre w ∈ V, 60-100→9); 唯一新 import LocalFanPerimeterGeneric; 261 vs 估 200-300`

## B9. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**：`ConvexLocalFan V' E' FF'` 全证，无新公理、无 `sorry`、无陈述改动。
- **W13b（`Generic V' E'`）与 W13c（`fanPerimeter` 拆分）不在本批**（工单「一波只做一波」）；
  路线仍在 w11-rev DELIVERY §A6 / §A7（本批未改动、未验证其估算）。
- **一处需编排者裁决**：`p13b_pre_eq_ivs` / `p13b_pre_of_eq_rho` / `p13b_azim_rho_ivs` /
  `p13b_old_wedge_le` 现为 `private`。W13c 大概率要 `pre/ι` 不动性；若届时不想重证，
  可在 W13c 落库同批把前两件改 `public`（不改陈述，仅可见性）。
- **并发观察（如实报）**：本批**首次**起编前 `ps aux | grep 'bin/lean'` 曾读到 **3**（随后读数为 0，
  疑为其它车道瞬时编译或自身探针残留）；此后每次起编前均为 0。若编排者要求严格 0，请复核该次。

---

# 续：W13b — straight 支 `Generic V' E'`（新文件 `LocalAuto7W13C`，95 行，3 件）—— 2026-11-10

- 基线 HEAD **`4eccd936`**（W13a-ii 已落库 `c0e638ad`；W13A / W13B / W12E–P / LA7 零改动）。
- 新文件 `lean/Kepler/Text/LocalAuto7W13C.lean`（**95 行**），`import Kepler.Text.LocalAuto7W13B`。
- **无新增 import**（`UNION_AFF_GE_1_2` / `LOCAL_RHO_NODE_PAIR_E` / `LOCAL_FAN_IVS_IN_V` /
  `LOFA_IN_V_SO_DO_RHO_NODE_V` / `IVS_RHO_IDD` / `p12b_straight_mem` 全在 W13B 闭包内）。
- 主仓 tracked 零改动（`git status --short` 只有其它车道的未跟踪件）。

## C1. 前件 / 件表

**`Generic` 不带数据槽**（`#print Generic`：`Set V3 → Set (Set V3) → Prop`，本体
`∀ v w u, {v,w} ∈ E → u ∈ V → affGe {0}{v,w} ∩ affLt {0}{u} = ∅`）⇒ 无需额外数据，
按工单要求先 `#check` 报件目（见 C6）。

| # | 件 | 可见性 | 行（声明块） | 行数 | 陈述 |
|---|---|---|---|---|---|
| 1 | `p13c_E_subset` | public | 30–45 | 16 | `E' ⊆ insert {ιv, ρv} E`（HOL 2825-2840） |
| 2 | `p13c_ivs_v_edge` | public | 48–56 | 9 | `{ιv, v} ∈ E` |
| 3 | `p13c_generic` | public | 64–87 | 24 | **`Generic (p12b_V V v) (p12b_E V FF v)`** |

声明块合计 **49** 行；其余 46 行 = 文件头 18 + 3 个 docstring 5 + 3 个 `/-!` 节标题 +
探针节标题 1 + `#print axioms` 3 + `end` 1 + 空行 15。

**前件实际只需 5 槽**：`hcl` / `hedge` / `hg` / `hv` / `hpi`。
`hw0` / `hcard` / `hcard3` **未被使用**，故未列入签名（避免 unused-variable 警告）；
调用方按 5 参即可，与 W13a-ii 八槽前件相容。

## C2. 验收（唯一语言 `#print axioms`）

### C2.1 岛编译（单文件，RC=0，4.21 s，0 error / 0 warning）

```
'Kepler.Text.p13c_E_subset' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13c_ivs_v_edge' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13c_generic' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w13c.log`；`/usr/bin/time -l` 同次：4.21 s、峰值 RSS 5.60 GB、0 swaps，`logs/time_w13c.log`。）
**3/3 标准三，零 `sorryAx`。**

### C2.2 独立 olean 审计（symlink farm 新环境，RC=0）

独立 olean：`lean -R /tmp/w13-rev/island -o /tmp/w13-rev/out/Kepler/Text/LocalAuto7W13C.olean`
（RC=0，3.64 s，`logs/olean_build_w13c.log`）。farm `/tmp/w13-rev/farm`（`Kepler/` 86 + `Kepler/Text/` 950
符号链接；**含已落库的 `LocalAuto7W13B.olean`**，`LocalAuto7W13C.olean` 指向车道 olean；
LEAN_PATH 已剔除主仓 build 目录），探针只 import 模块：**3/3 标准三，零 `sorryAx`**

```
'Kepler.Text.p13c_E_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13c_ivs_v_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13c_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`logs/audit_w13c.log`。）

## C3. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0；`axiom` 4 处 = `#print axioms` 探针 3 + 节标题 1。
- **comment-depth**：`blocks_opened=7 / blocks_closed=7`、max **1**、final **0**、无负深度。
- **起编并发**：7 次起编前 6 次读到 **0**；最终一次读到 **2**（其它车道瞬时编译，编译期间已消失），
  如实报；本车道自身从未并发。
- **规模**：95 行 < 150 上限；单件最长 24 行。
- **陈述改动**：零（全新增；W13A/W13B 一行未动）。
- 编译迭代 3 轮（第 1 轮 `LOCAL_RHO_NODE_PAIR_E` 的顶点是**隐参**，3 处调用写成显式 → 6 error；
  第 2 轮 `LOCAL_FAN_RHO_NODE_IVS` 的 pattern 是 p2 形、`h` 里是 p1 内层 → 1 error；第 3 轮 RC=0），
  无结构性卡死。

## C4. patch

`patch_w13c.diff`：new file **+95 / −0**；`git apply --check` **PASS（RC=0）**，两处验证：
工作期间的当前 HEAD `bbb36dc0` / `20fc0f69`（其它车道持续落库）与**工单指定基线 `4eccd936`**
（`git archive 4eccd936` 解包到 `/tmp/w13-rev/wt` 后 `git apply --check`，RC=0）。
sha256：源 `e9803676…`（两处一致）、patch `5faacae3…`。

## C5. 与工单估行偏差 / **W13c 拆分报告**

| 件 | 工单估 | 实测（声明块） | 偏差 |
|---|---|---|---|
| `p13c_E_subset` | （A6 未单列） | 16 | — |
| `p13c_ivs_v_edge` | （A6 未单列） | 9 | — |
| `p13c_generic` | 40–60（本体） | 24 | −16 … −36 |
| **声明合计** | **40–60** | **49** | 命中 |
| 文件总行 | ≤150 | 95 | 命中 |

**关键结构发现（比 A6 更省）**：A6 计划「按 `r w = ρw` 两例逐边拆」，实际 HOL 自己先用一条
**边集二分** `E' ⊆ insert {ιv,ρv} E`（polar_fan.hl:2825-2840）把两例压进一个子目标，`Generic`
本体只剩「旧边继承 `hg`（1 行）+ 合并边 union 拆分（6 行）」。这样 `r w = ρw` 的分支只出现在
`p13c_E_subset` 内部，`p13c_generic` 里完全没有 `pre`/`r` 词汇。

### W13c（`fanPerimeter`，70–110）拆分报告（**本波不交**）

1. **可复用的现成件**：`p13c_E_subset` / `p13c_ivs_v_edge` 与 W13c 无关（不构成省工）。
2. **A7 第 4 步「其余点 `sum` 逐点相等」需要 `w ≠ ιv ⇒ r w = ρw`**：这是 `p13c_E_subset`
   证明里第一支的逆否，**现成 5–8 行**（`unfold p12b_R; by_cases ρw = v`），建议在 W13C 里
   作为公开小件 `p13c_R_eq_rho_of_ne` 直接落。
3. **A7 第 4 步还需要 `pre/ι` 不动性**：`p13b_pre_eq_ivs`（`w ≠ ρv ⇒ pre w = ιw`）与
   `p13b_pre_of_eq_rho`（`w = ρv ⇒ pre w = ιv`）**已在 W13B 落库但为 `private`**
   （实测 `#check` = unknown identifier）。三个选项：
   (a) W13C 同批把这两件改 `public`（**不改陈述**，各改一个词）；
   (b) W13C 重证（各 ~17/14 行，合计 ~31）；
   (c) W13C 只用 `p13a_azim_same` 的 azim 层事实绕开（不推荐，A7 的 `sum` 重组要 `pre` 本体）。
   建议 (a)——但这是**改已落库文件**，请编排者裁决（§B9 已挂账）。
4. **树内件齐备、无需新 import**：`fanPerimeter`（LA7:3817）、`FAN_PERIMETER`（LA7:3969）、
   `ANGLES_ADD_AFF_GE`（LA7:767）、`arcV`（LuneVolume:30）均在 `LocalAuto7` 闭包内。
5. **估行复核**：A7 的 70–110 仍成立（`sum` 重组 3 件 + 角度加法 1 件 + 上述 2–3 小件）；
   **未发现可提前收口的整块**，故本波确实只交 W13b。

## C6. 侦察结论（工单要求「先 `#check`/报件目再落体」）

| 目标/候选 | 结论 |
|---|---|
| `Generic` | **无数据槽**（`Set V3 → Set (Set V3) → Prop`）⇒ 不需额外数据，可直接落体 |
| `UNION_AFF_GE_1_2` | 存在（LA7:995，public）：`v ∈ affGe {a}{u,w} → u ≠ a → v ≠ a → w ≠ a → affGe {a}{u,v} ∪ affGe {a}{v,w} = affGe {a}{u,w}`（用 `.symm`） |
| `LOCAL_RHO_NODE_PAIR_E` | 存在（public）：`localFan_p2 V E FF → v ∈ V → {v, rhoNode1_p2 FF v} ∈ E`（顶点是**隐参**） |
| 三点非零 | 由 `fan2`（`0 ∉ V`，投影 `(hcl.1.1).2.2.2.1`）+ 成员性给出，无需新件 |
| `LOCAL_RHO_NODE_PAIR_E` 的旧名 `LOCAL_RHO_NODE_PAIR_E`（HOL） | 同一件，无需 `IVS_RHO_NODE_IN_EDGE` 替代 |

## C7. 落库建议

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w13c.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w13c.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W13C.lean p13c_generic
```

建议 commit message：
`LocalAuto7W13C 落库: W13b straight 支 Generic V' E' 95 行 3 件 (3/3 标准三, RC=0 0err 0warn); 走 HOL 边集二分 E' ⊆ insert {ιv,ρv} E 故本体仅 24 行 (估 40-60); 前件 5 槽 (hw0/hcard/hcard3 不需); 无新 import`

## C8. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**：`Generic V' E'` 全证，无新公理、无 `sorry`、无陈述改动。
- **W13c 不在本批**；拆分报告见 C5。**唯一待裁决**：W13B 的 `p13b_pre_eq_ivs` /
  `p13b_pre_of_eq_rho` 是否在 W13c 同批改 `public`（不改陈述）。
- 并发：最终一次起编前读到 2（其它车道），如实报（C3）。

---

# 续：W13c — `fanPerimeter` 删 straight 点不变（新文件 `LocalAuto7W13D` 210 行 + W13B 可见性 2 行）—— 2026-11-10

- 基线 HEAD **`7fb37238`**（W13b 已落库 `74de66b1`；W13A–C / W12E–P / LA7 零改动）。
- **patch 含两个文件**：
  1. `lean/Kepler/Text/LocalAuto7W13B.lean`：**2 行可见性改动**（`private theorem p13b_pre_eq_ivs` →
     `theorem`，`private theorem p13b_pre_of_eq_rho` → `theorem`；**陈述零改**，先例 AQ12 `12I`）；
  2. `lean/Kepler/Text/LocalAuto7W13D.lean`（**新增 210 行**），`import Kepler.Text.LocalAuto7W13C`。
- **无新增 import**（`fanPerimeter` / `FAN_PERIMETER` / `ANGLES_ADD_AFF_GE` / `arcV` /
  `sum_insert_pair_v` 全在闭包内）。
- 主仓 tracked 零改动（`git status --short` 只有其它车道的未跟踪件）。

## D1. 件表（2 公开 + 5 私，210 行）

| # | 件 | 可见性 | 行（声明块） | 行数 | 陈述 |
|---|---|---|---|---|---|
| 1 | `p13c_R_eq_rho_of_ne` | **public** | 30–43 | 14 | `w ≠ ιv ⇒ r w = ρw`（工单指定件，A7 第 4 步） |
| 2 | `p13d_arcV_eq_angle` | private | 48–53 | 6 | `arcV u v w = EuclideanGeometry.angle v u w` |
| 3 | `p13d_setSum_congr` | private | 55–62 | 8 | `setSum` 逐点相等 |
| 4 | `p13d_setSum_insert` | private | 64–74 | 11 | `setSum (insert a s) f = f a + setSum s f` |
| 5 | `p13d_collinear3_comm` | private | 79–83 | 5 | `Collinear3` 重排 |
| 6 | `p13d_affGt_of_affGe` | private | 87–127 | 41 | `affGe {0}{p,q} + 两非共线 ⇒ affGt {0}{p,q}` |
| 7 | `p13d_fanPerimeter` | **public** | 133–202 | 70 | **`fanPerimeter V E FF = fanPerimeter V' E' FF'`** |

声明块合计 **155** 行（`theorem` 行到证明末行）；其余 55 行 = 文件头/`import`/`namespace`/`open` 24 +
4 个 `/-!` 节标题 4 + 6 个 docstring 14 + 探针节标题 1 + `#print axioms` 2 + `end` 1 + 空行 9。

## D2. 验收（唯一语言 `#print axioms`）

### D2.1 岛编译（单文件，RC=0，3.99 s，0 error / 0 warning）

```
'Kepler.Text.p13c_R_eq_rho_of_ne' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13d_fanPerimeter' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w13d.log`；`/usr/bin/time -l` 同次：3.99 s、峰值 RSS 5.63 GB、0 swaps，`logs/time_w13d.log`。）
**2/2 标准三，零 `sorryAx`。**

### D2.2 组合补丁的岛协议验证（**可见性改动 + 新文件一起**）

1. 把 W13B 的两行改成 `theorem` 后在 island 编译：**RC=0，3.44 s，W13B 6/6 仍标准三**
   （`logs/olean_build_w13b_vis.log`）；
2. 以该 olean 为上游编译 W13D：**RC=0，3.60 s，2/2 标准三**（`logs/olean_build_w13d.log`）。

### D2.3 独立 olean 审计（symlink farm 新环境，RC=0）

farm `/tmp/w13-rev/farm2`（`Kepler/` 86 + `Kepler/Text/` 955 符号链接；
`LocalAuto7W13B.olean` = **可见性改动版**、`LocalAuto7W13D.olean` = 车道 olean；
LEAN_PATH 已剔除主仓 build 目录）。探针 `audit_w13d.lean` 只 import 模块：

```
'Kepler.Text.p13c_R_eq_rho_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13d_fanPerimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
```

并 `#check` 两件**从下游模块可见**（可见性改动在 olean 层生效，不只是源码）：
`@Kepler.Text.p13b_pre_eq_ivs`、`@Kepler.Text.p13b_pre_of_eq_rho` 均解析成功。
（`logs/audit_w13d.log`。）

## D3. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0；`axiom` 3 处 = 探针 2 + 节标题 1。
- **comment-depth**：`blocks_opened=13 / blocks_closed=13`、max **1**、final **0**、无负深度。
- **起编并发**：8 次起编前 7 次读到 0；1 次读到 3（其它车道瞬时编译），如实报；本车道自身从未并发。
- **规模**：210 行 ≤ 250 上限；单件最长 70 行。
- **陈述改动**：W13B 仅两处 `private` 关键字删除（**陈述零改**，与工单要求一致）；W13A/W13C 一行未动。
- 编译迭代 5 轮（错误单调：6 → 4 → 2 → 1 → 0），无结构性卡死。

## D4. patch

`patch_w13d.diff`：**2 文件，+212 / −2**（`git apply --stat`：
`LocalAuto7W13B.lean | 4 -`、`LocalAuto7W13D.lean | 210 ++++`）。
`git apply --check` **PASS（RC=0）** 两处验证：工单指定基线 **`7fb37238`**（`git archive` 解包后，
RC=0）与工作期间当前 HEAD **`3888d146`**（RC=0；W13B blob `648b247` 与 patch `index` 行一致）。
sha256：源 `a7ad7337…`（两处一致）、patch `b82dbdf3…`。
另存 `LocalAuto7W13B_vis.lean`（可见性改动版全文）供对表。

## D5. 与工单估行偏差

| 件 | 工单估 | 实测（声明块） | 偏差 |
|---|---|---|---|
| `p13c_R_eq_rho_of_ne` | 5–8 | **14** | +6 … +9 |
| `p13d_fanPerimeter`（本体） | — | **70** | — |
| 5 个私件（arcV 6 / setSum 8+11 / 重排 5 / affGt 41） | — | **71** | — |
| **合计** | **70–110** | **155**（文件 210） | +45 … +85，但 **≤250 上限** |

**超估的三个来源（均为"树内无公开现成件"，如实报）**：

1. **`ARCV_ANGLE` 不存在**（grep 全树 0 命中；实际是 `PackingAuto7.p7_arcV_eq_angle`，
   **private**）⇒ 本地副本 6 行。
2. **`setSum_insert` / `setSum_congr` 在闭包内无公开版**（`TameLp.setSum_insert` 在闭包外，
   `PackingAuto2.setSumCongr_p2`、`LocalFanPerimeterGeneric.p13w_setSum_congr` 皆 private）
   ⇒ 本地各 11 / 8 行。
3. **`ANGLES_ADD_AFF_GE` 的 `affGt` 前提比预想强**：`affGt {u}{v,w}` 是**开锥**
   （`Affsign` 对 `{v,w}` 两系数都要求 `> 0`），而 `p12b_straight_mem` 只给 `affGe`
   （`≥ 0`）。必须把 `v = r•ιv + s•ρv` 的两个系数都抬成严格正（`r = 0` ⇒ `v ∥ ρv` 撞
   `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`，`s = 0` 对称撞 `LOFA_IMP_NOT_COLL_IVS`），
   再按 `Affsign` 显式给见证 ⇒ `p13d_affGt_of_affGe` 42 行。
   **省工点**：`Kepler.Geom.Aff` 的 `sum_insert_pair_v/s` 是**公开**的，系数提取与见证求和
   不必自己做 `toFinset` 分解。

## D6. 踩坑记档（供后续车道）

- **`rw [hV]`（`V = insert v V'`）会误重写 `p12b_V V v` 里的 `V`**（工单预警的"同一变量
  兼作整表/派生表参数"雷区）⇒ 用 `conv_lhs => rw [hV]` 限定到 `setSum` 的索引位。
- `Set.Finite.diff` 已弃用且**集合参数是隐参**（`hVfin.diff _` 报 "Function expected"）⇒ 用
  `Set.Finite.sdiff`（`hVfin.sdiff`，`t` 由期望类型推断）。
- `LOCAL_RHO_NODE_PAIR_E` 的顶点是**隐参**；`LOCAL_FAN_RHO_NODE_IVS` / `IVS_RHO_IDD` 的
  pattern 是 `_p2` 形（`rhoNode1_p2`），`rw` 需 `show` 成 p1 形才能匹配。

## D7. 落库建议

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w13d.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w13d.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W13D.lean p13d_fanPerimeter
```

建议 commit message：
`LocalAuto7W13D 落库: W13c fanPerimeter V E FF = fanPerimeter V' E' FF' 210 行 7 件 (2/2 标准三, RC=0 0err 0warn) + W13B 两件可见性改动 (private→theorem, 陈述零改; 下游 #check 已验); 155 声明行 vs 估 70-110 (ARCV_ANGLE/setSum_insert 无公开版 + affGt 需严格正系数); 无新 import`

## D8. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**：`fanPerimeter V E FF = fanPerimeter V' E' FF'` 全证，无新公理、
  无 `sorry`、无陈述改动（W13B 只删 `private` 关键字）。
- **W13c 的消费方**：该恒等式是 `WSEWPCH_final` straight 支把 `fanPerimeter V E FF` 换到
  `V'` 上、再吃 `p13w_generic_perimeter`/`CVX_LO_IMP_*` 的桥；**组装本身不在本批**。
- 交班接口：`p13d_fanPerimeter` 八槽前件与 `p13a_convex` / `p12p_LocalFan` 完全一致
  （`hcl`/`hedge`/`hg`/`hv`/`hw0`/`hpi`/`hcard`/`hcard3`）。
- `p13c_R_eq_rho_of_ne`（public，5 槽：`hcl`/`hedge`/`hw`/`hne`）与
  `p13b_pre_eq_ivs` / `p13b_pre_of_eq_rho`（现已 public）构成 A7 第 4 步的完整 `pre/r` 不动性
  工具组，W13c 之后的 perimeter 重组可直接用。

---

# 续：W13e — WSEWPCH straight 支 perimeter 换位组装（新文件 `LocalAuto7W13E` 192 行 + W13D 可见性 4 行）—— 2026-11-10

- 基线 HEAD **`80cf6bed`**（W13c 已落库 `6b1e4660`；W13A–D / W12E–P / LA7 零改动）。
- **patch 含两个文件**：
  1. `lean/Kepler/Text/LocalAuto7W13D.lean`：**4 行可见性改动**（`p13d_arcV_eq_angle` /
     `p13d_setSum_congr` / `p13d_setSum_insert` / `p13d_affGt_of_affGe`：`private theorem` → `theorem`，
     **陈述零改**；先例 W13B 两件 / AQ12 `12I`）；
  2. `lean/Kepler/Text/LocalAuto7W13E.lean`（**新增 192 行**），`import Kepler.Text.LocalAuto7W13D`。
- **无新增 import**。
- 主仓 tracked 零改动（`git status --short` 只有其它车道未跟踪件）。

## E1. 开工侦察：组装所需件目 + 在库判定（**先报**）

HOL 锚：`polar_fan.hl:2625-2634`（straight 入口）+ `:2650-2800`（构造 + **两子支**）。

| # | 需求 | 状态 | 件 |
|---|---|---|---|
| 1 | perimeter 换位本体 `fanPerimeter V E FF = fanPerimeter V' E' FF'` | **已在库** | `p13d_fanPerimeter`（W13D） |
| 2 | 递归前提 `ConvexLocalFan V' E' FF'` | **已在库** | `p13a_convex`（W13B） |
| 3 | 递归前提 hedge(V') | 本批内联 1 行 | `⟨p12b_R FF v x, x, hx, rfl⟩` |
| 4 | 测度下降 `V'.ncard < V.ncard` | **已在库** | `p12b_card_lt`（W12B） |
| 5 | straight 入口 `¬(∀ v, interiorAngle1 < π) ⇒ ∃ v, interiorAngle1 = π` | **需新落** | `p13e_straight_perimeter_of_not_generic`（底件在库：`CONVEX_LOFA_IMP_INANGLE_LE_PI` LA5 + `p13w_convexLocalFan_p2_of_clf`） |
| 6 | **`V'.ncard ≤ 2` 子支**（HOL 2758 第一支） | **需新落（关键发现）** | `p13e_fanPerimeter_setSum` + `p13e_setSum_arcV_le_two_pi` |
| 7 | 两子支合一 + IH 应用 | **需新落** | `p13e_straight_perimeter` |
| 8 | W13D 四私件复用 | **同批可见性改动**（4 行） | §E2 |

**关键发现（判定 6 为何必须新落）**：`p13d_fanPerimeter` 的 `hcard3 : 3 ≤ V'.ncard` 正是
`V'.ncard ≤ 2` 子支的**否定**——该子支里新扇的 `LocalFan V' E' FF'` 不可得
（`p12p_LocalFan`/`p13a_convex` 均需 `hcard3`），故 `p13d_fanPerimeter` **不可用**。
HOL 2758 的第一支走的是「`fan_perimeter (V,E,FF) = sum V' (arcV 0 v (ρ_{FF'} v))` 直接上界」，
即**不需要新扇 local-fan** 的 `setSum` 形。故本批补 `p13e_fanPerimeter_setSum`
（同一条 sum 重组，RHS 直接写 `setSum V' (arcV 0 w (r w))`；与 `p13d_fanPerimeter` 的差别仅在
少一次 `FAN_PERIMETER` 新扇重写、故不需要 `hcard3`/`hw0`）。

## E2. 件表（4 公开，192 行）+ 可见性改动

| # | 件 | 行（声明块） | 行数 | 陈述 |
|---|---|---|---|---|
| 1 | `p13e_fanPerimeter_setSum` | 39–102 | 64 | `fanPerimeter V E FF = setSum V' (arcV 0 w (r w))`（**不需 `hcard3`**） |
| 2 | `p13e_setSum_arcV_le_two_pi` | 108–119 | 12 | `s.ncard ≤ 2 ⇒ setSum s (arcV 0 w (r w)) ≤ 2π` |
| 3 | `p13e_straight_perimeter` | 131–158 | 28 | **两子支合一**：`hIH`（∀ 更小扇）+ 前件 ⇒ `fanPerimeter V E FF ≤ 2π` |
| 4 | `p13e_straight_perimeter_of_not_generic` | 167–183 | 17 | **straight 支入口**：`¬∀<π` ⇒ 结论（HOL 2625-2634） |

声明块合计 **121** 行；其余 71 行 = 文件头 26 + 4 个 `/-!` 节标题 + 4 个 docstring 19 +
探针节标题 1 + `#print axioms` 4 + `end` 1 + 空行 16。
**W13D 可见性改动 4 行**（两文件合计 **+196 / −4**）。

## E3. 验收（唯一语言 `#print axioms`）

### E3.1 组合补丁的岛协议编译（**可见性改动 + 新文件一起**；RC=0，4.03 s，0 error / 0 warning）

> 说明：本批 `p13e_fanPerimeter_setSum` 复用 W13D 四件，故**单文件 `lake env lean` 不适用**
> （对未改可见性的 W13D olean 会报 unknown identifier）；验收走岛协议，与 W13c 批同法。

1. W13D 四行改 `theorem` 后 island 编译：**RC=0，2/2 标准三**（`logs/olean_build_w13d_vis.log`）；
2. 以其 olean 为上游编译 W13E：**RC=0，4.03 s，峰值 RSS 5.77 GB、0 swaps，4/4 标准三**
   （`logs/compile_w13e.log`、`logs/time_w13e.log`）：

```
'Kepler.Text.p13e_fanPerimeter_setSum' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13e_setSum_arcV_le_two_pi' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13e_straight_perimeter' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p13e_straight_perimeter_of_not_generic' depends on axioms: [propext, choice, Quot.sound]
```

**4/4 标准三，零 `sorryAx`，0 error / 0 warning。**

### E3.2 独立 olean 审计（symlink farm 新环境，RC=0）

farm `/tmp/w13-rev/farm3`（`Kepler/Text/` 960 符号链接；`LocalAuto7W13D.olean` = 可见性改动版、
`LocalAuto7W13E.olean` = 车道 olean；LEAN_PATH 已剔除主仓 build 目录）。探针 `audit_w13e.lean`：

```
'Kepler.Text.p13e_fanPerimeter_setSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13e_setSum_arcV_le_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13e_straight_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13e_straight_perimeter_of_not_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

并 `#check` 四件 W13D 私件**从下游可见**（`@p13d_arcV_eq_angle` / `@p13d_setSum_congr` /
`@p13d_setSum_insert` / `@p13d_affGt_of_affGe` 均解析成功）。（`logs/audit_w13e.log`。）

## E4. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0；`axiom` 5 处 = 探针 4 + 节标题 1。
- **comment-depth**：`blocks_opened=10 / blocks_closed=10`、max **1**、final **0**、无负深度。
- **起编并发（如实报）**：本批 7 次起编前**均**读到 **2–4** 个 `bin/lean` 进程（**0 次读到 0**；
  其它车道持续编译中）；本车道每次只跑 **1 个**单文件编译，**自身从未并发**。
  另有 1 次探针编译（`probe_w13e.lean`）未做 `ps` 前置检查，如实报。
- **规模**：192 行 ≤ 200；单件最长 64 行。
- **陈述改动**：W13D 仅 4 处 `private` 关键字删除（陈述零改）；W13A–C 一行未动。
- 编译迭代 4 轮（error 计数：**6 → 2 → 2 → 0**；均为机械名/方向问题：
  `Set.Finite.card_toFinset` 需 `Fintype` 实例 → 换 `Set.ncard_eq_toFinset_card`；
  `le_or_lt` / `le_of_not_lt` 不在本闭包 → `by_cases`+`omega` / `not_lt.mp`；
  `not_imp` 歧义 → `Classical.not_imp`；`setSum_congr` 的 `h` 在 `arcV` 层不在点层）。
- **`lake env lean` 单文件形式**：见 §E3.1 说明（依赖同批可见性改动，不适用）。

## E5. 与工单估行偏差

| 项 | 工单 | 实测 |
|---|---|---|
| **组装本身**（§E2 件 3+4） | — | **45** 行 |
| 两个支撑件（§E2 件 1+2） | — | **76** 行 |
| 声明合计 | — | **121** |
| 文件总行 | ≤200 | **192** |
| 可见性改动 | — | 4 行（W13D） |

组装本身 45 行 ≪150（工单"若 ≤150 直接落"成立）；支撑件的 76 行是 §E1 判定 6 的必然代价
（`V'.ncard ≤ 2` 子支无新扇 local-fan），无新几何件。

## E6. patch / 落库建议

`patch_w13e.diff`：**2 文件，+196 / −4**（`git apply --stat`：
`LocalAuto7W13D.lean | 8 +`、`LocalAuto7W13E.lean | 192 ++++`）。
`git apply --check` **PASS（RC=0）** 多处验证：工单指定基线 **`80cf6bed`**（`git archive` 解包后，RC=0）
与工作期间的当前 HEAD **`5bae8247`** / **`bfef93d0`**（RC=0；W13D blob `0d15bb4` 与 patch `index` 行一致）。
sha256：源 `a20b7573…`（两处一致）、patch `ca7c2e9e…`。
另存 `LocalAuto7W13D_vis.lean`（W13D 可见性改动版全文）供对表。

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w13e.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w13e.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W13E.lean p13e_straight_perimeter
```

建议 commit message：
`LocalAuto7W13E 落库: W13e WSEWPCH straight 支 perimeter 换位 192 行 4 件 (4/4 标准三, RC=0 0err 0warn) + W13D 四件可见性改动 (陈述零改, 下游 #check 已验); 关键: V'.ncard ≤ 2 子支需 setSum 形 (p13d_fanPerimeter 的 hcard3 恰为其否定); 组装本身 45 行, 总 192 ≤ 200`

## E7. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**：straight 支 perimeter 换位（含 HOL 2758 两子支）全证，无新公理、
  无 `sorry`、无陈述改动。
- **WSEWPCH_final 接线形状**（五分支总装时直接可用）：
  ```
  p13e_straight_perimeter
    (hIH : ∀ U E' g, U.ncard < V.ncard → ConvexLocalFan U E' g → (∀ v ∈ U, ∃ w, {v,w} ∈ E') →
            fanPerimeter U E' g ≤ 2π)
    hcl hedge hg hv hpi hcard
    : fanPerimeter V E FF ≤ 2π
  p13e_straight_perimeter_of_not_generic   -- 同上 + (hng : ¬∀ v ∈ V, interiorAngle1 0 FF v < π)
  ```
  `hIH` 即 `Nat.strong_induction_on`/`WellFounded.fix` 的直接形态；
  `¬∀<π` 即 generic 支（`p13w_generic_perimeter`）的 `hia` 之否定，二者拼成 `hia` 二分。
- **仍缺（不在本批）**：`WSEWPCH_final` 本体（五分支 + CIZMRRH 三分 + `hia` 分叉），
  以及 generic 支的上游 `hNKE : 0 ≤ solLocal_p2 E' FF'`（`NKEZBFC`，LA2:1606 仍 `:= sorry`，
  非本车道范围）。
- 交班：`p13e_fanPerimeter_setSum`（8 槽：`hcl`/`hedge`/`hg`/`hv`/`hpi`）是**不带 `hcard3`** 的
  换位形，`V'.ncard ≤ 2` 之外的场景也可用；`p13e_setSum_arcV_le_two_pi` 是通用的
  「≤2 点 `arcV` 和 ≤ 2π」上界。

---

# 续：W15 — `WSEWPCH_final`（**无 `hg`**，唯一槽 `hNKE`）（新文件 `LocalAuto7W13F` 122 行，2 件）—— 2026-11-10

- 基线 HEAD **`40f17cce`**（W13e 已落库 `9405ca8c`；W13A–E / LA7 / W12E–P 零改动）。
- 新文件 `lean/Kepler/Text/LocalAuto7W13F.lean`（**122 行**），
  `import Kepler.Text.LocalAuto7W13E` + 显式 `import Kepler.Text.LocalFanPerimeterGeneric`
  （后者已在 W13B 闭包内，**无新依赖**）。
- 主仓 tracked 零改动。

## F1. 裁决执行结果：**无 `hg` 包装成立**

裁决要求「先试无 `hg` 包装」。**成立，且原因与裁决理由 1 完全一致**：`hg` 不需要全局前提，
由 **`CIZMRRH` 三分的第一析取**直接供。

件表（2 件，全 public）：

| # | 件 | 行（声明块） | 行数 | 陈述 |
|---|---|---|---|---|
| 1 | `WSEWPCH_final_aux` | 51–105 | 55 | `N`-索引强归纳主体；IH **无 generic**（与 HOL `:2260` 同形） |
| 2 | `WSEWPCH_final` | 108–115 | 8 | **`ConvexLocalFan V E FF → hedge → fanPerimeter V E FF ≤ 2π`**（无 `hg`） |

其余 59 行 = 文件头 39 + docstring 16 + 探针 3 + `end` 1。
**唯一显式槽 `hNKE`**（= HOL `NKEZBFC`，形状与 `p13w_generic_perimeter` 的槽一致）：

```
(hNKE : ∀ U E' g, ConvexLocalFan U E' g → Generic U E' →
    0 ≤ solLocal_p2 (polarFan U E' g).2.1 (polarFan U E' g).2.2)
```

## F2. 分支结构（HOL 逐段；**三分在前，`hia` 二分在后**）

```
① V.ncard ≤ 2            → FAN_PERIMETER_LE_2PI_OF_CARD_LE            (HOL :2633-2648)
② 3 ≤ V.ncard ⇒ CIZMRRH（localFan_p3 由 localFan_p2 定义同一性直取）
   ├ 析取1 generic      → hg := generic_p3（simpa [generic_p3, Generic]）
   │    ├ hia (∀ < π)   → p13w_generic_perimeter … (hNKE …)           (HOL :2553-2623)
   │    └ ¬hia          → p13e_straight_perimeter_of_not_generic hIH   (W13e)
   ├ 析取2 circular     → FAN_PERIMETER_LE_2PI_OF_CIRCULAR             (HOL :2276-2335)
   └ 析取3 lunar        → FAN_PERIMETER_LE_2PI_OF_LUNAR                (HOL :2336-2350)
```

- **`hg` 只在析取 1 内就地取用**，不跨支、不进签名 ✓（裁决理由 1）。
- **IH 是「无 generic」形**（`U.ncard < V.ncard` + `ConvexLocalFan U E' g` + hedge），
  正好是 `p13e_straight_perimeter` 的 `hIH` 槽 ✓（裁决理由 2 的实现方式：递归小扇**不需要**
  小扇的 generic —— 见 §F5 的 HOL 判读）。
- p3→LA1 词汇桥**零新数学**：`generic_p3`/`circular_p3`/`lunar_p3` 与
  `Generic`/`Circular`/`Lunar` **定义体逐字同形**，三处 `simpa only [...]` 内联（先例
  `LocalAuto34:5308`）。

## F3. 验收（唯一语言 `#print axioms`）

### F3.1 岛编译（单文件，RC=0，4.07 s，0 error / 0 warning）

```
'Kepler.Text.WSEWPCH_final_aux' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.WSEWPCH_final' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w13f.log`；`/usr/bin/time -l` 同次：4.07 s、峰值 RSS 5.60 GB、0 swaps，
`logs/time_w13f.log`。）**2/2 标准三，零 `sorryAx`。**

### F3.2 独立 olean 审计（symlink farm 新环境，RC=0）

独立 olean：`lean -R /tmp/w13-rev/island -o …/LocalAuto7W13F.olean`（RC=0，3.68 s，
`logs/olean_build_w13f.log`）；farm4（`Kepler/Text/` 964 符号链接，LEAN_PATH 已剔除主仓 build 目录），
探针只 import 模块：**2/2 标准三**，并 `#check` 出最终签名（无 `hg`）：

```
'Kepler.Text.WSEWPCH_final_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WSEWPCH_final' depends on axioms: [propext, Classical.choice, Quot.sound]
Kepler.Text.WSEWPCH_final : (∀ (U : Set V3) (E' : Set (Set V3)) (g : Set (V3 × V3)),
    ConvexLocalFan U E' g → Generic U E' →
      0 ≤ solLocal_p2 (polarFan U E' g).2.1 (polarFan U E' g).2.2) →
  ∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)},
    ConvexLocalFan V E FF → (∀ v ∈ V, ∃ w, {v, w} ∈ E) → fanPerimeter V E FF ≤ 2 * Real.pi
```

（`logs/audit_w13f.log`。）

## F4. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0（注释里也一并不出现）。
- **comment-depth**：`blocks_opened=6 / blocks_closed=6`、max **1**、final **0**、无负深度。
- **起编并发**：3 次起编前读到 1–3（其它车道），如实报；本车道每次只跑 1 个编译。
- **规模**：**122 行 ≤ 300**（亦低于 180–250 估算下界，见 §F6）。
- **陈述改动**：零（全新增）。
- 编译迭代 2 轮（error 计数 **1 → 0**：`lunar_p3 → Lunar` 的 `simpa` 需同时展开
  `circular_p3`/`Circular`，其余一次通过）。

## F5. **任务 B 判读：HOL `:2260-2270` 的 `WF_INDUCT_TAC` 强化形**

**结论：IH 没有强化出 `generic`；`generic V E` 来自 `CIZMRRH` 第一析取。**

证据链（`scripts/local/polar_fan.hl`）：

1. `:2260` `GEN_TAC THEN WF_INDUCT_TAC `CARD(V)`` —— 归纳变量 = `V`，测度 = `CARD V`；
   `:2261` `RULE_ASSUM_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP])` 把 IH 化成
   **合取前件形** `!V' E' FF'. CARD V' < CARD V ∧ convex_local_fan(V',E',FF') ==> perimeter ≤ 2π`。
2. **递归用点只消解两个前件**：`:2790` 附近的 straight 支递归
   `FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]`，前件正是 `CARD V' < CARD V`
   （`:2765` 的 `ASM_ARITH_TAC` 已备）与 `convex_local_fan (V',E',FF')`（`:2761` 的
   `SUBGOAL_THEN … ASSUME_TAC` 已备）——**不含 `generic`**。
3. **`generic` 的两个用点都在「¬circular ∧ ¬lunar」区域**：`:2272` 先
   `ASM_CASES_TAC circular`、`:2336` 再 `ASM_CASES_TAC ∃ v w. lunar`；
   `:2705`（`hdis`）与 `:2801`（新扇 fan6）都 > `:2336`。
4. `polar_fan.hl` 全文 `generic` 仅作 *其它* 定理（`:410`、`:1067`）的前提出现，
   WSEWPCH 正文**没有显式引入** ⇒ 唯一来源就是 `CIZMRRH` 的析取 1。

**推论（对编排者）**：

- **HOL 的 WSEWPCH 陈述（无 `hg`）可实现** —— 本件 `WSEWPCH_final` 与该陈述**同形**
  （唯一差别是显式槽 `hNKE`）。
- **LA7 的 `WSEWPCH` 桩（`:7412`，无 `hg`）可以退休，且陈述无需改动**（无需 SF 通道）：
  `NKEZBFC` 落库后 `WSEWPCH_final (hNKE 实例) hcl hedge` 即其证明。
  实例化形已写在 `WSEWPCH_final` 的 docstring（含 `generic_p2`/`Generic` 一处 `simpa`）。

## F6. 与工单估行偏差

| 项 | 工单 | 实测 |
|---|---|---|
| 文件总行 | 180–250（≤300） | **122**（−58 … −128） |
| 声明块 | — | **63**（aux 55 + 终形 8） |
| 分支数 | 5 支 + wrapper | 5 支（4 支在库直呼 + generic 支 2 行 + straight 支 1 行） |

**省工原因**：(i) `hg` 由三分供 ⇒ 不需要 hg 版的额外包装件（原估 W4 的 5–10 行 + 一个 hg 版新名件）；
(ii) p3→LA1 桥是**定义同形**，三处 `simpa` 内联（原估 W2 的 10–15 行归零）；
(iii) IH 的 `hIH` 构造只需 3 行（`ih U.ncard (by omega) …`）；
(iv) CARD≤2 前置分支 3 行。原估 180–250 里对「wrapper 需要独立件」的假设偏保守。

## F7. patch / 落库建议

`patch_w13f.diff`：new file **+122 / −0**。`git apply --check` **PASS（RC=0）**：
工单指定基线 **`40f17cce`**（`git archive` 解包后）与当前 HEAD **`17147da6`**。
sha256：源 `40fa8576…`（两处一致）、patch `8274c75c…`。

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w13f.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w13f.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W13F.lean WSEWPCH_final
```

建议 commit message：
`LocalAuto7W13F 落库: W15 WSEWPCH_final 122 行 2 件 (2/2 标准三, RC=0 0err 0warn) — 无 hg! generic 由 CIZMRRH 三分第一析取供; 唯一槽 hNKE (= NKEZBFC); 五支 = CARD≤2/circular/lunar(在库) + generic(p13w_generic_perimeter) + straight(W13e); 判读: HOL IH 无 generic 强化 => LA7 WSEWPCH 桩陈述无需改即可退休`

## F8. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**：`WSEWPCH_final`（无 `hg`）全证，2/2 标准三，无陈述改动。
- **唯一未闭 = `hNKE` 槽**（= `NKEZBFC`，锥内 78 条之一，`LocalAuto2:1606` 未证桩）：
  落库后一行实例化即得**完全无条件**的 `WSEWPCH` 形（陈述与 LA7 桩一致）。
- **给编排者的两条已决事项**：
  1. LA7 `WSEWPCH` 桩退休**不需要 SF 通道**（陈述同形，见 §F5）；
  2. **不再需要** hg 版「比 HOL 弱」的新名件（裁决 3 的触发条件未命中）。
- **`WSEWPCH_CORE` 接线**（yk11 消费的 dart-sum 形）：`WSEWPCH_CORE WSEWPCH_final'` 一行，
  其中 `WSEWPCH_final'` 是 `hNKE` 已填的版本 —— 同样等 `NKEZBFC`。

---

# 续：W16b — 切片↔`vPrime` 桥链（新文件 `LocalAuto7W16b` 239 行，8 件）—— 2026-11-10

- 基线 HEAD **`7556c4b6`**（W16 前置两件已落库 `cc246f20`；W16 / W13A–F / LA2 / LA6 / LA9 零改动）。
- 新文件 `lean/Kepler/Text/LocalAuto7W16b.lean`（**239 行**），`import Kepler.Text.LocalAuto7W16`。
- 主仓 tracked 零改动（`git status --short` 仅其它车道未跟踪件）。

## F16b.0 **ERRATA（最高优先，纠 W16 报告的结论）**

**W16 交付里「`EJRCFJD_ALT2` BLOCKED」的判定是过时的，必须撤回。** 机器证据：

- `Kepler/Text/LocalFanNkezbfcAlt2.lean:575` 的 **`pB_EJRCFJD_ALT2`** 与 `EJRCFJD_ALT2`
  （LA2:1589）**陈述逐字同形**（本批 `#check` 原文比对：`convexLocalFan_p2 V E FF → v ∈ V →
  w ∈ V → hcol → hsub →` 七合取，`slicev/e/f_p2` + `tauFun_p2`/`solLocal_p2`/`ncard`/`generic_p2`）；
- 该件 **`#print axioms` = `[propext, Classical.choice, Quot.sound]`（std3，无 `sorryAx`）**；
- 落库 commit **`64892e87`（2026-11-09 21:49）**，比 W16 落库（`cc246f20`，2026-11-10 03:21）
  **早 5.5 小时**。

⇒ **ALT2 的内容早已真证**，只是走了另一条路（该文件**不消费** LA2 的 8 个未证兄弟件，
而是用 `DETERMINE_FV2` + `order_p2` 最小性 + `CARD_V_TWO_HAFL_CIRCLE` 等**本地重推**切片恒等式）。
W16 报告「依赖 8 个 LA2 未证兄弟件 ⇒ BLOCKED」在**LA2 原位路线**上成立，但**不是唯一路线**，
我当时未全树检索 `pB_EJRCFJD_ALT2` 这个新名 ⇒ 判定错误。**账本续656 的「ALT2 BLOCKED」应改判为
「ALT2 已证（`pB_EJRCFJD_ALT2`，std3，`64892e87`）；LA2/LA9 的 3 个桩仍可退休」**。

**W16b 因此与既有件部分重叠**（如实报）：本文件 8 件中的
`p16b_vPrime_eq` / `p16b_ePrime_eq` / `p16b_fv_eq` 与 `LocalFanNkezbfcAlt2` 的
**private** 件 `pB_vprime_eq_slicev` / `pB_eprime_eq_slicee` / `pB_face_eq_slicef` 内容重叠。
**但重叠件是 private，不可跨模块引用** ⇒ 本批仍有两处**新增公开价值**（见 §F16b.1 的 (a)(b)）。

## F16b.1 件表（8 件全 public，239 行）

| # | 件 | 行（声明块） | 行数 | 陈述 | 新增价值 |
|---|---|---|---|---|---|
| 1 | `p16b_order_iff` | 34–58 | 25 | `(∀ m < n, ρ^[m] v ≠ w) ↔ n ≤ order ρ v w` | 公开（对照 `pB_order_eq` 为 private） |
| 2 | `p16b_vPrime_eq` | 62–82 | 21 | `vPrime_p2 V fv = slicev_p2 E FF v w` | 公开桥（重叠 private） |
| 3 | `p16b_fv_eq` | 85–115 | 31 | `fv = slicef_p2 E FF v w` | 公开桥（重叠 private） |
| 4 | `p16b_ePrime_eq` | 119–148 | 30 | `ePrime_p2 (E ∪ {{v,w}}) fv = slicee_p2 E FF v w` | 公开桥（重叠 private） |
| 5 | **`p16b_compatible`** | 152–164 | 13 | **HOL `COMPATIBLE_BW_TWO_LEMMAS` 三合取（p2 正序）** | **(a) 全树首个公开的该形状** |
| 6 | **`p16b_compatible2`** | 168–196 | 29 | **HOL `COMPATIBLE_BW_TWO_LEMMAS2`（双边 + `INSERT_COMM`）** | **(a)** |
| 7 | `p16b_compatible_p9form` | 199–212 | 14 | 同 5，`hfv` 取 p9 反序 | **DIFFERS 桥** |
| 8 | **`p16b_compatible_p9`** | 216–231 | 16 | **LA9 `COMPATIBLE_BW_TWO_LEMMAS_p9` 桩（`:3200`）的陈述，已证** | **(b) 一行退休该 sorryAx 桩** |

声明块合计 **179** 行；其余 60 行 = 文件头 30 + docstring 20 + 探针 8 + `end` 1 + 空行 1。

**(b) 的意义**：LA9 的 `COMPATIBLE_BW_TWO_LEMMAS_p9` 是 `sorryAx`，而 `LocalFanNkezbfcAlt2`
把切片恒等式做成 **private** ⇒ 下游**无法**退休该桩。本件提供公开形后：
`p16b_compatible_p9` 的证明 = `p16b_compatible_p9form (CVX_LO_IMP_LO h) hv hw hvw
(fun z t hz ht => PROVE_THE_SLICE_ASSUMPTION h hv hw hvw hsub z t hz ht) hsub HS hHS hfv`
（p9 桩缺 `hcol`，由 `PROVE_THE_SLICE_ASSUMPTION`（LA6，std3）补足）。

## F16b.2 验收（唯一语言 `#print axioms`）

### F16b.2.1 岛编译（单文件，RC=0，4.18 s，0 error / 0 warning）

```
'Kepler.Text.p16b_order_iff' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p16b_vPrime_eq' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p16b_fv_eq' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p16b_ePrime_eq' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p16b_compatible' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p16b_compatible2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p16b_compatible_p9form' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p16b_compatible_p9' depends on axioms: [propext, choice, Quot.sound]
```

（`logs/compile_w16b.log`；`/usr/bin/time -l`：4.18 s、峰值 RSS 5.61 GB、0 swaps，`logs/time_w16b.log`。）
**8/8 标准三，零 `sorryAx`。**

### F16b.2.2 独立 olean 审计（symlink farm 新环境，RC=0）

独立 olean（`-R island -o …/LocalAuto7W16b.olean`，RC=0，3.80 s）+ farm6
（`Kepler/Text/` 符号链接，LEAN_PATH 剔除主仓 build 目录）：**8/8 标准三**（`logs/audit_w16b.log`）。

## F16b.3 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0（注释亦无）。
- **comment-depth**：`blocks_opened=15 / blocks_closed=15`、max **1**、final **0**、无负深度。
- **起编并发**：5 次起编前均读到 2（其它车道），本车道每次只跑 1 个编译。
- **规模**：**239 行 ≤ 550**（亦低于 350–550 估）；单件最长 31 行。
- **陈述改动**：零（全新增）。
- 编译迭代 5 轮（error 计数 **1 → 6 → 2 → 0 → 0**：`heq.symm` 方向 → `DETERMINE_FV2` 的
  `iterate_succ_apply'` 形状 + pair `subst` + `IsHyp_p2` 换序 → 两处修好；随后加件 7/8 一次通过）。

## F16b.4 **DIFFERS：p2 正序 vs p9 反序**（工单第 1 条）

| | `hfv` 形 | 件 |
|---|---|---|
| HOL / LA6 / 本件 | `fv = HS.face (v, ρv)`（**正序**） | `p16b_compatible` / `p16b_compatible2` |
| LA9 `COMPATIBLE_BW_TWO_LEMMAS_p9` 桩 | `HS.face (v, ρv) = fv`（**反序**） | — |

**p9 桩未改**；换序桥 = `p16b_compatible_p9form`（证明 = `p16b_compatible … hfv.symm`，1 行），
并在其上给出 `p16b_compatible_p9`（p9 桩的完整陈述）。

## F16b.5 **ALT2 合取 1–2 的解锁对表**（工单要求）

> 前提修正（§F16b.0）：ALT2 已由 `pB_EJRCFJD_ALT2` 全证，故「解锁」的**实际用途**不是 ALT2 本体，
> 而是 **(i) 退休 LA2/LA9 的 3 个桩、(ii) 给后续 `COMPATIBLE_BW_TWO_LEMMAS` 消费者提供公开形**。

| ALT2 合取 | 需要 | 现状 |
|---|---|---|
| 1 `convexLocalFan_p2 (slicev/e/f v w)` | `EJRCFJD` 合取 1 + `vPrime/ePrime/fv = slice*` | **已闭**：`pB_EJRCFJD_ALT2`（std3）；公开桥 = `p16b_compatible` |
| 2 同（`w v` 侧） | `EJRCFJD` 合取 2 + 桥 | **已闭**：同上；公开桥 = `p16b_compatible2` |
| 3 `tauFun ≥ tau₁+tau₂` | `ejr_sum` + `CARD_SLICEF` | **已闭**（`pB_EJRCFJD_ALT2` 内部重推） |
| 4 `solLocal = sol₁+sol₂` | `ejr_sum` | **已闭**（同上） |
| 5–6 `ncard <` | `CARD_SLICEV_LT` | **已闭**（`pB_card_slicev` 系） |
| 7 `generic` 传递 | `ejr_generic` | **已闭**（`pB_generic_slice` 系） |

**可退休的桩（3 个，均 `sorryAx`）**：
`COMPATIBLE_BW_TWO_LEMMAS_p9`（LA9:3200，本批 `p16b_compatible_p9` 已给内容）、
`COMPATIBLE_BW_TWO_LEMMAS2_ALT`（LA2:1434）、`EJRCFJD_ALT2`（LA2:1589，内容 = `pB_EJRCFJD_ALT2`）。
退休方式：LA9/LA2 不能 import 下游 ⇒ 与 W13c/W15 同法（**下游新名 + 落库时对齐陈述**，不改陈述）。

## F16b.6 patch / 落库建议

`patch_w16b.diff`：new file **+239 / −0**。`git apply --check` **PASS（RC=0）**：
工单基线 **`7556c4b6`**（`git archive` 解包后）与当前 HEAD **`f8e4e8c1`**。
sha256：源 `dec0bb8c…`、patch `a65df64e…`。

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w16b.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w16b.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W16b.lean p16b_compatible2
```

建议 commit message：
`LocalAuto7W16b 落库: W16b 切片↔vPrime 桥 239 行 8 件 (8/8 标准三) — 公开 COMPATIBLE_BW_TWO_LEMMAS(p2 正序)/...2(双边) + p9 反序桥 + p9 桩陈述已证; **ERRATA: ALT2 已由 pB_EJRCFJD_ALT2 (64892e87, std3) 证出, W16 的 BLOCKED 撤回**`

## F16b.7 UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**（8 件全绿）；**但含一条 ERRATA**（§F16b.0），请账本改判。
- **建议编排者裁决**：本文件与 `LocalFanNkezbfcAlt2` 的 private 件重叠（3 件），
  若不愿留重复，可选「把 `pB_vprime_eq_slicev` 等 3 件改 public（3 行可见性）」替代本批；
  但那样**仍缺** `COMPATIBLE_BW_TWO_LEMMAS` 的公开合取形与 p9 反序桥 ⇒ 本批仍建议落库。
- **下一步（若继续 NKEZBFC 链）**：ALT2 已闭 ⇒ 只剩 `NKEZBFC_PREP` 的 stepB
  （`nkezbfc-scout` 在飞 W6-K3②/W7）+ `NKEZBFC` 一行装配；
  `EJRCFJD_concl_p9` 由 W16 的 `p16_concl_p9_of_ALT2` 与 `pB_EJRCFJD_ALT2` 合成
  （`p16_concl_p9_of_ALT2 (fun _ _ _ _ _ => pB_EJRCFJD_ALT2 …)`）。

---

# 续：W18 — NKEZBFC 链四桩的下游重证（新文件 `LocalAuto7W17` 115 行，4 件 + LA9 两行可见性）—— 2026-11-10

- 基线 HEAD **`04c38fbe`**（W17 路线图已入账）；W16/W16b/W13A–F 零改动。
- **patch 含两个文件**：
  1. `lean/Kepler/Text/LocalAuto9.lean`：**2 行可见性**（`p9_chord_case`(3106) /
     `p9_main_induction`(3163)：`private theorem` → `theorem`，**陈述零改**）；
  2. `lean/Kepler/Text/LocalAuto7W17.lean`（**新增 115 行**），
     `import Kepler.Text.LocalAuto7W16b` + `import Kepler.Text.LocalFanNkezbfcAlt2`。
- 主仓 tracked 零改动。

## G1. 件表（4 件全 public，115 行）

| # | 件 | 行（声明块） | 行数 | = 哪个桩 | 证明 |
|---|---|---|---|---|---|
| 1 | `p17_EJRCFJD_ALT2` | 34–57 | 24 | `LocalAuto2.lean:1589`（七合取陈述逐字） | `pB_EJRCFJD_ALT2 hcl hv hw hcol hsub`（`LocalFanNkezbfcAlt2:575`，std3） |
| 2 | `p17_compatible_p9` | 59–73 | 15 | `LocalAuto9.lean:3200`（`_p9` 名 + 反序 `hfv` + 无 `hcol`，逐字） | `p16b_compatible_p9 h hv hw hvw hsub HS hHS hfv`（W16b，std3） |
| 3 | `p17_compatible2_alt` | 75–97 | 23 | `LocalAuto2.lean:1434`（三垃圾槽 + 无 `hcol` + **扁平 6 元**，逐字） | `hcol := PROVE_THE_SLICE_ASSUMPTION …` + `p16b_compatible2` + 扁平重结合 `⟨h1, h2.1, h2.2.1, h2.2.2⟩` |
| 4 | `p17_EJRCFJD_concl_p9` | 99–110 | 12 | `LocalAuto9.lean:3080`（`EJRCFJD_concl_p9 : Prop`） | `p16_concl_p9_of_ALT2 (fun … => pB_EJRCFJD_ALT2 …)` |

声明块合计 **74** 行；其余 41 行 = 文件头 30 + docstring 5 + 探针 5 + `end` 1。

## G2. 验收（唯一语言 `#print axioms`）

### G2.1 组合补丁岛协议（改后 LA9 → 新文件；RC=0，0 error / 0 warning）

1. LA9 两行改 `theorem` 后 island 编译：**RC=0，8.40 s**（`logs/olean_build_la9vis.log`）；
2. 以其 olean 为上游（farm7，`Kepler/Text/` 963 链接，LEAN_PATH 剔除主仓 build 目录）
   编译 `LocalAuto7W17`：**RC=0，3.74 s，4/4 标准三**（`logs/compile_w17.log`）：

```
'Kepler.Text.p17_EJRCFJD_ALT2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p17_compatible_p9' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p17_compatible2_alt' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p17_EJRCFJD_concl_p9' depends on axioms: [propext, choice, Quot.sound]
```

### G2.2 独立 olean 审计 + **LA9 可见性生效验证**（`logs/audit_w17.log`）

```
'Kepler.Text.p17_EJRCFJD_ALT2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p17_compatible_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p17_compatible2_alt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p17_EJRCFJD_concl_p9' depends on axioms: [propext, Classical.choice, Quot.sound]
Kepler.Text.p9_main_induction : Kepler.Text.EJRCFJD_concl_p9 → (∀ V E FF, convexLocalFan_p2 V E FF →
  generic_p2 V E → (¬∃ v w, …) → 0 ≤ solLocal_p9 E FF) → ∀ (N : ℕ) V E FF, … → 0 ≤ solLocal_p9 E FF
Kepler.Text.p9_chord_case : Kepler.Text.EJRCFJD_concl_p9 → ∀ (N : ℕ), (∀ V E FF, … V.ncard < N → …) → …
```

⇒ **W19 需要的 LA9 两件可见性已生效**（下游 `#check` 解析成功，签名完整）。

## G3. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0（注释亦无）。
- **comment-depth**：`blocks_opened=10 / blocks_closed=10`、max **1**、final **0**。
- **起编并发**：4 次起编前均读到 2（其它车道），本车道每次只跑 1 个编译。
- **规模**：**115 行 ≤ 120**；单件最长 24 行。
- **陈述改动**：LA9 仅两处 `private` 关键字删除（**陈述零改**）；LA2 的 5 个原位桩**未动**。
- 编译迭代 3 轮（error 计数 **5 → 5 → 0**：`convexLocalFan_p2 → localFan_p2` 需 `CVX_LO_IMP_LO`；
  扁平重结合的正确形状是 `⟨h1, h2.1, h2.2.1, h2.2.2⟩`（LA2 的 `(A∧B∧C) ∧ D ∧ E ∧ F` 是
  `(A∧B∧C) ∧ (D ∧ (E∧F))`，首个分量是**嵌套组**而非 `A`））。

## G4. **NKEZBFC 链除 stepB 外全部就绪 —— 对表**

| 环节 | 件 | import 面 | 状态 |
|---|---|---|---|
| `EJRCFJD_concl_p9`（`NKEZBFC_PREP_p9` 前提） | **`p17_EJRCFJD_concl_p9`** | `LocalAuto7W16b` + `LocalFanNkezbfcAlt2` | ✅ std3 |
| ALT2 内容（LA2:1589 桩） | **`p17_EJRCFJD_ALT2`** | 同上 | ✅ std3 |
| `COMPATIBLE_BW_TWO_LEMMAS2_ALT`（LA2:1434 桩） | **`p17_compatible2_alt`** | 同上 + `PROVE_THE_SLICE_ASSUMPTION`(LA6) | ✅ std3 |
| `COMPATIBLE_BW_TWO_LEMMAS_p9`（LA9:3200 桩） | **`p17_compatible_p9`** | `LocalAuto7W16b` | ✅ std3 |
| 强归纳骨架 | `p9_main_induction` / `p9_chord_case` | LA9（本批转 public） | ✅ 可见性已生效 |
| 基例 | `SOL_LOCAL_FAN_POS_CASE3_p9` | LA9 | ✅ std3（既有） |
| **`stepB`（no-chord 支）** | — | `LocalFanStepB`/`BW2`/`BW3c` 分情形件 + `nkezbfc-scout` **W6-K3②/W7 在飞** | ❌ **唯一未闭** |
| `NKEZBFC_PREP_p9` 本体 | W19（骨架 + stepB） | LA9 骨架（已 public） | 待 stepB |
| `NKEZBFC` 本体 | W19 | 上行 + p2/p9 rfl | 待 stepB |

**W19 的可开工形状**（stepB 落地后 ~25 行）：

```
p17_NKEZBFC_PREP_p9 := p9_main_induction p17_EJRCFJD_concl_p9 stepB_provider
p17_NKEZBFC        := p17_NKEZBFC_PREP_p9   -- solLocal_p9 = solLocal_p2 rfl
```

## G5. patch / 落库建议

`patch_w17.diff`：**2 文件，+117 / −2**（`LocalAuto9.lean | 4 +`、`LocalAuto7W17.lean | 115 +++`）。
`git apply --check` **PASS（RC=0）**：工单基线 **`04c38fbe`**（`git archive` 解包后）与当前 HEAD。
sha256：源 `9883ec1d…`、patch `9748db56…`。

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w17.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w17.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W17.lean p17_EJRCFJD_concl_p9
```

建议 commit message：
`LocalAuto7W17 落库: W18 NKEZBFC 链四桩下游重证 115 行 4 件 (ALT2/compatible2_alt/compatible_p9/concl_p9; 4/4 标准三) + LA9 两件可见性 (p9_main_induction/p9_chord_case, 陈述零改, 下游 #check 已验); NKEZBFC 链除 stepB 外全部就绪`

## G6. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**：4 件全绿 + LA9 可见性生效。
- **唯一未闭 = `stepB`**（`nkezbfc-scout` 的 W6-K3②/W7）；W19 只需 ~25 行装配（形状见 §G4）。
- LA2/LA9 的 **5 个原位桩保留**（孤儿；内容已由 `pB_*`/`p16b_*`/`p17_*` 下游固化）。
- 根面真缺口仍为 `fully_surrounded_perimeter_bound`（`TameLp.lean:925`）+ 其 ②③ 两桥
  （`Local_lemmas` 章未移植）——已按 W17 §P4 建议另派侦察。

---

# 续：W21 — ③ 固化 + `fully_surrounded_perimeter_bound` 条件形（新文件 `LocalAuto7W21` 88 行，2 件 + TameLp 两行可见性）—— 2026-11-10

- 基线 HEAD **`21db1224`**；W16/W16b/W17/W13A–F、LA2/LA9 零改动。
- **patch 含两个文件**：
  1. `lean/Kepler/Text/TameLp.lean`：**2 行可见性**（`perimFaceEqImageRhoNode1`(871) /
     `perimSumFaceArc`(903)：`private theorem` → `theorem`，**陈述零改**；TameLp **不加新证明**）；
  2. `lean/Kepler/Text/LocalAuto7W21.lean`（**新增 88 行**），
     `import LocalAuto7W13F` + `LocalAuto7W17` + `TameLp`。
- 主仓 tracked 零改动。

## H1. 件表（2 件，88 行）

| # | 件 | 行（声明块） | 行数 | 陈述 | axioms |
|---|---|---|---|---|---|
| 1 | `p20_face_representation` | 40–47 | 8 | `u ∈ H.faceSet → ∃ x ∈ H.darts, u = H.face x`（HOL hypermap.hl:2737） | `[propext, Quot.sound]` |
| 2 | **`p21_fully_surrounded_perimeter_bound`** | 51–83 | 33 | **`PerimeterBound V E hfan`**，唯一显式前提 `hL` = ② | `[propext, choice, Quot.sound]` |

声明块合计 **41** 行；其余 47 行 = 文件头 30 + docstring 14 + 探针 2 + `end` 1。

**② 槽的形状**（比 HOL 更易供给）：`hL : ∀ d ∈ (hypermapOfFanTl V E hfan).darts,
ConvexLocalFan (vPrime_p2 V (H.face d)) (ePrime_p2 E (H.face d)) (H.face d)`；
HOL 的 `dart_of_fan` 形可实例化它（`dart1OfFan ⊆ dartOfFan`，Fan.lean:90 定义即 `… ∪ dart1OfFan`）。

## H2. 验收（唯一语言 `#print axioms`）

### H2.1 组合补丁岛协议（改后 TameLp → 新文件）

1. TameLp 两行改 `theorem` 后 island 编译：**RC=0，13.82 s，0 error / 63 warning**
   （63 条全部为**原文件既有** linter 提示——`unusedSimpArgs`/deprecated 等；本批 2 行只删
   `private` 关键字，**新增 warning = 0**；`logs/olean_build_tamelp_vis.log`）；
2. 以其 olean 为上游（farm8，LEAN_PATH 剔除主仓 build 目录）编译 `LocalAuto7W21`：
   **RC=0，3.74 s，0 error / 0 warning，2/2 标准三**（`logs/compile_w21.log`）：

```
'Kepler.Text.p20_face_representation' depends on axioms: [propext, Quot.sound]
'Kepler.Text.p21_fully_surrounded_perimeter_bound' depends on axioms: [propext, choice, Quot.sound]
```

### H2.2 独立 olean 审计 + TameLp 可见性验证（`logs/audit_w21.log`）

```
'Kepler.Text.p20_face_representation' depends on axioms: [propext, Quot.sound]
'Kepler.Text.p21_fully_surrounded_perimeter_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Kepler.Text.TameLp.perimFaceEqImageRhoNode1 : … (公开，签名完整)
Kepler.Text.TameLp.perimSumFaceArc : … (公开，签名完整)
```

## H3. 自查

- **禁词**：`sorry` = 0、`admit` = 0、`native_decide` = 0。
- **comment-depth**：`blocks_opened=6 / blocks_closed=6`、max **1**、final **0**。
- **起编并发**：3 次起编前均读到 2（其它车道），本车道每次只跑 1 个编译。
- **规模**：88 行 ≤ 120。
- **陈述改动**：TameLp 仅两处 `private` 关键字删除（陈述零改）。
- 编译迭代 2 轮（error 计数 **3 → 0**：`hhedge` 原打算从 `(v,w) ∈ F` 取边成员性，
  实际**由 `LOCAL_FAN_IMP_HEDGE hcl.1` 直接可得**（`LocalFan` 自带无孤立点），删掉 5 行）。

## H4. **核销表：③ + WSEWPCH 侧已固化，根面只差 ②**

| 环节 | 件 | 状态 |
|---|---|---|
| ③a 面表示 `lemma_face_representation` | **`p20_face_representation`** | ✅ 本批 std3 |
| ③b 面和↔点重索引 `sum_face_rho_node1` | **`TameLp.perimSumFaceArc`**（+ `perimFaceEqImageRhoNode1`） | ✅ 已有，本批转 public |
| `FAN_PERIMETER` 桥 | `FAN_PERIMETER`（LA7） | ✅ std3 |
| 周长界 | **`WSEWPCH_final`**（W15，`hNKE` 槽） | ✅ std3（槽由 `p17_NKEZBFC` 填） |
| 装配 | **`p21_fully_surrounded_perimeter_bound`** | ✅ 本批 std3，**唯一槽 = ②** |
| **② `f_surr_localization_convex_local`** | — | ❌ **根面唯一剩余**（W22） |

## H5. patch / 落库建议

`patch_w21.diff`：**2 文件，+90 / −2**。`git apply --check` **PASS（RC=0）**：
工单基线 **`21db1224`**（`git archive` 解包后）与当前 HEAD。
sha256：源 `b6195976…`、patch `4fead65d…`。

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check ~/c17_backup/lane_snapshots/w13-rev/patch_w21.diff   # RC=0
git apply        ~/c17_backup/lane_snapshots/w13-rev/patch_w21.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W21.lean p21_fully_surrounded_perimeter_bound
```

建议 commit message：
`LocalAuto7W21 落库: W21 ③ 固化 + fully_surrounded_perimeter_bound 条件形 88 行 2 件 (2/2 标准三) + TameLp 两行可见性 (perimFaceEqImageRhoNode1/perimSumFaceArc, 陈述零改, 新增 warning=0); 根面只差 ② f_surr_localization_convex_local`

## H6. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**：③ + WSEWPCH 侧全部固化，根面**只差 ②**。
- ② 的真量级见 `W22_PLAN.md`（**含一条对 W20 的 ERRATA**：conforming 章**已移植**）。

---

# 续：W22a — `fully_surrounded_imp_conforming` 条件形（新文件 `LocalAuto7W22a` 82 行，3 件 + TameLp 一行可见性）—— 2026-11-10

- 基线 HEAD **`76aadb19`**；W21 / W13A–F / LA2 / LA9 / Conforming* 零改动。
- **patch 两个文件**：`TameLp.lean` **1 行可见性**（`yk6_fs_ncard_gt1`(7727) `private theorem`→`theorem`，
  陈述零改）+ `LocalAuto7W22a.lean`（**新增 82 行**，`import LocalAuto7W21` + `ConformingDefs` + `ConformingAuto21`）。

## I1. 件表（3 件，82 行）

| # | 件 | 行 | 陈述 | axioms |
|---|---|---|---|---|
| 1 | `p22a_fs_has_edge` | 26–43（18） | `FullySurrounded V E → ∀ v ∈ V, ∃ w, {v,w} ∈ E` | std3 |
| 2 | `p22a_fs_ncard_gt1` | 45–52（8） | **HOL `fully_surrounded_card_set_of_edge1` 逐点形**：`∀ v ∈ V, 1 < (setOfEdge v V E).ncard` | std3 |
| 3 | **`p22a_fully_surrounded_imp_conforming`** | 54–59（6） | **`FAN → FullySurrounded → fan80 → conformingFan`**（唯一槽 `fan80`） | std3 |

**件 3 的证明 = `PIIJBJK 0 V E hfan ⟨hfan, p22a_fs_ncard_gt1 hfan hfs, h80⟩`** ——
`PIIJBJK`（ConformingAuto21:903，std3）**一次给出 `conformingFan` 的全部五合取**（含
`conformingBijectionFan`/`HalfSpace`/`SolidAngle`/`Diagonal`），故 `imp_conforming` 的其余内容**全部免证** ✓
（工单第 1 条「若 `PIIJBJK` 能直接消掉某个合取，优先用」—— 它消掉了**全部四个**）。

**件 1 的独立价值**：HOL 的 `fully_surrounded_card_set_of_edge1` 是**逐点**形，
而树内 `yk6_fs_ncard_gt1` 只是**逐 dart** 形；本件补的「每点有邻居」由 `FullySurrounded`
在 `dartOfFan` 的**自环分支**上排除孤立点（`azimDart (v,v) = 2π` 撞 `< π`）⇒ 逐点提升成立。

## I2. 验收

- **组合补丁岛协议**：改后 TameLp 编译 **RC=0，13.83 s，0 error / 63 warning**（63 条全为**存量**；
  本批 1 行只删 `private`，**新增 warning = 0**）→ 新文件 **RC=0，5.13 s，0 error / 0 warning**：

```
'Kepler.Text.p22a_fs_has_edge' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22a_fs_ncard_gt1' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22a_fully_surrounded_imp_conforming' depends on axioms: [propext, choice, Quot.sound]
```

- 独立 farm9 审计 3/3 标准三；`#check @Kepler.Text.TameLp.yk6_fs_ncard_gt1` 从下游解析成功（可见性生效）。
- 禁词 0；comment-depth 5/5、max 1、final 0；82 行。
- 编译迭代 3 轮（error 计数 **2 → 1 → 0**：`setOfEdge = ∅` 的 ext 写法 + `dart1OfFan` 定义同一性）。

## I3. patch

`patch_w22a.diff`：**2 文件，+83 / −1**；`git apply --check` **PASS** 于 `76aadb19`（`git archive`）与当前 HEAD。
sha256：源 `589307ca…`、patch `aeac4667…`。

## I4. 进度：perimeter lane 到根面只剩 **3 件**

| 段 | 件 | 状态 |
|---|---|---|
| ③a/③b + WSEWPCH + 装配 | W21 | ✅ `b69ec63c` |
| `fully_surrounded_card_set_of_edge1`（逐点） | **`p22a_fs_ncard_gt1`** | ✅ 本批 |
| `fully_surrounded_imp_conforming` | **`p22a_fully_surrounded_imp_conforming`** | ✅ 本批（槽 `fan80`） |
| `fully_surrounded_imp_fan80` | — | ❌ **W22b** |
| `f_surr_localization` | — | ❌ W22c |
| `f_surr_localization_convex_local`（② 本体） | — | ❌ W22d |

**W22b 实测修正**：HOL 证明体仅 3 行（其 267 行区间是 ~10 个嵌套 `let` 兄弟件），真工作是其
**5 个未移植依赖**（`inE_imp_in_dart` / `azim_dart1_eq_azim` / `fully_surrounded_dart_of_fan_eq` /
`fully_surrounded_azim_dart_eq_azim` / `AZIM_DART_POS`(~52 HOL)）⇒ **Lean ~115–180 行，
不需要拆 b1/b2**（远低于 W22_PLAN 估的 320–480）。

## I5. UNRESOLVED / 交班

- **本批 UNRESOLVED = 0**。
- W22b 件目已核（见 §I4 末段 + 本批报告），下一步直接施工。

---

# 续：W22b — `fully_surrounded_imp_fan80` 及其 5 个依赖（新文件 `LocalAuto7W22b` 153 行，6 件）—— 2026-11-10

- 基线 HEAD **`79531bd5`**；单文件 patch（**无可见性改动**）；W22a / W21 / W13A–F / LA2 / LA9 零改动。
- `LocalAuto7W22b.lean`（**153 行**），`import Kepler.Text.LocalAuto7W22a`。主仓 tracked 零改动。

## J1. 件表（6 件，153 行）

| # | 件 | 行（声明块） | 行数 | = HOL | axioms |
|---|---|---|---|---|---|
| 1 | `p22b_inE_imp_in_dart` | 42–45 | 4 | `inE_imp_in_dart` | std3 |
| 2 | `p22b_azimDart_dart1` | 51–58 | 8 | `azim_dart1_eq_azim` | std3 |
| 3 | `p22b_fs_dartOfFan_eq` | 63–80 | 18 | `fully_surrounded_dart_of_fan_eq` | std3 |
| 4 | `p22b_fs_azimDart_eq` | 85–96 | 12 | `fully_surrounded_azim_dart_eq_azim` | std3 |
| 5 | **`p22b_azimDart_pos`** | 102–134 | 33 | **`AZIM_DART_POS`**（`0 < azimDart`） | std3 |
| 6 | **`p22b_fully_surrounded_imp_fan80`** | 139–147 | 9 | **`fully_surrounded_imp_fan80`** | std3 |

声明块合计 **84** 行；其余 69 行 = 文件头 55 + docstring 6 + 探针 6 + `end` 1 + 空行 1。

## J2. **`AZIM_DART_POS` 陈述核实（工单第 2 条探针）——不需要度前提**

**裁决 1 的触发条件不成立**：HOL 原形（只带 `FAN`）在 Lean 下**为真**，故本件**按 HOL 原形**落体，
**不加**度 ≥2 前提（若加了反而**弱于** HOL，且是多余假设）。

**1 价顶点探针（`#print` 原文，`logs/probe_w22b2.log`）**：

```
def Kepler.Text.Fan.azimDart : Set V3 → Set (Set V3) → V3 × V3 → ℝ :=
fun V E d => if d.1 = d.2 then 2 * Real.pi else Fan.azimFan 0 V E d.1 d.2
def Kepler.Text.azimFan : V3 → Set V3 → Set (Set V3) → V3 → V3 → ℝ :=
fun x V E v w => if 1 < (setOfEdge v V E).ncard then azim x v w (sigmaFan x V E v w) else 2 * Real.pi
```

⇒ **1 价顶点**（`setOfEdge v V E = {w}`，`ncard = 1`）处 `1 < ncard` 为假 ⇒ `azimFan = 2π`，
`azimDart = 2π ≠ 0`（`azim` **根本不被求值**）；孤立点自环（`d.1 = d.2`）亦 `2π`。
故「1 价 ⇒ azimDart = 0」的担心**不成立**。

**HOL `AZIM_DART_POS` 的 else 分支原文**（`hypermap_and_fan.hl:2640-2678`）也印证：

```
ASM_CASES_TAC `CARD (set_of_edge (v:real^3) V E) > 1` THEN ASM_REWRITE_TAC[] THENL
 [ MATCH_MP_TAC (REAL_ARITH `&0 <= a /\ ~(a = &0) ==> &0 < a`) THEN ...   -- ncard > 1：azim 支
   ...
   ALL_TAC
 ] THEN
 MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS] THEN REAL_ARITH_TAC;   -- ncard ≤ 1：2π > 0
```

即 **`ncard ≤ 1` 支走 `2π > 0`（`REAL_LT_MUL` + `PI_POS`），不是矛盾支**。

**`1 < ncard` 支的证明**（本件）：`0 ≤ azim`（`azim_nonneg`）+ `azim ≠ 0`（若 `= 0`，则
**`unique_azim0_point_fan`（Fan.lean:456）** 给 `d.2 = sigmaFan …`，撞 `SIGMA_FAN` 的
`sigmaFan … ≠ d.2`）。

## J3. 验收

- 岛编译 **RC=0，3.84 s，0 error / 0 warning，6/6 标准三**：

```
'Kepler.Text.p22b_inE_imp_in_dart' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22b_azimDart_dart1' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22b_fs_dartOfFan_eq' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22b_fs_azimDart_eq' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22b_azimDart_pos' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22b_fully_surrounded_imp_fan80' depends on axioms: [propext, choice, Quot.sound]
```

- 独立 farm10 审计 6/6 标准三（`logs/audit_w22b.log`）。
- 禁词 0；comment-depth 14/14、max 1、final 0；153 行 ≤ 200。
- 编译迭代 4 轮（error 计数 **3 → 2 → 1 → 0**：`Fan.azimFan` 命名空间（`Kepler.Text.azimFan` 是
  另一件，须 `unfold Fan.azimFan`）、`Set.notMem_empty`、`Set.mem_union` 不存在（改 `unfold dartOfFan at hu`
  后 `rcases`）、`lt_of_le_of_ne` 的 `h0` 方向需 `.symm`）。

## J4. patch

`patch_w22b.diff`：new file **+153 / −0**；`git apply --check` **PASS** 于 `79531bd5`（`git archive`）
与当前 HEAD `207137fb`。sha256：源 `06f1bdf7…`、patch `3f243848…`。

## J5. 进度：perimeter lane 到根面只剩 **2 件**

| 段 | 件 | 状态 |
|---|---|---|
| ③ + WSEWPCH + 装配（W21） | `p20`/`p21` | ✅ |
| `card_set_of_edge1`（逐点）+ `imp_conforming`（W22a） | `p22a_*` | ✅ |
| **`imp_fan80`（W22b）** | **`p22b_fully_surrounded_imp_fan80`** | ✅ **本批** |
| `f_surr_localization` | — | ❌ W22c |
| `f_surr_localization_convex_local`（② 本体） | — | ❌ W22d |

⇒ `p22a_fully_surrounded_imp_conforming` 的 `fan80` 槽现由 **`p22b_fully_surrounded_imp_fan80`** 填
⇒ `conformingFan` **无条件可得**（FAN + FullySurrounded）。剩 W22c/W22d 两件即到根面。

---

# 续：W22c — `azimDart ↔ azimInFan` 桥（新文件 `LocalAuto7W22c` 59 行，1 件；W22c-ii 边界已定）—— 2026-11-10

- 基线 HEAD **`f0895470`**；单文件 patch；W22b / W22a / W21 / LA2 / LA9 零改动。
- **本批只交件 1**（工单第 5 条预案触发：件 2/3 的真证依赖未移植件，见 §K2）。

## K1. 件（1 件，59 行）

| 件 | 行（声明块） | 行数 | 陈述 | axioms |
|---|---|---|---|---|
| **`p22c_azimDart_eq_azimInFan`** | 34–52 | 19 | `FAN 0 V E → {x.1,x.2} ∈ E → azimDart V E x = azimInFan_p3 x E` | `[propext, choice, Quot.sound]` |

**= LA2:1616 `azim_dart_azim_in_fan`（第 6 个未证桩）的下游重证**，陈述逐字对齐；
**DIFFERS**：LA2 不能 import 下游 ⇒ 原位桩保留，本件为下游新名。

**桥**：`EE_p3 x.1 E = setOfEdge x.1 V E`（FAN 的 `⋃₀E ⊆ V`，本件 6 行）+ `AZIM_CYCLE_EQ_SIGMA_FAN_ALT`
（LA2:1212，std3）+ `edge_ne_of_fan`；两个 `if` 条件经 `hEE` 对齐。

## K2. W22c-ii 边界（件 2/3/4 的精确依赖，机器核实）

| # | 缺件 | HOL | 卡在哪 |
|---|---|---|---|
| a | `2 < FF.ncard` | `FULLY_SURROUNDED_IMP_CARD_FACE_GE_3`（hypermap_and_fan.hl:2342） | 需 `CARD_SET_OF_EDGE_GT_1_IMP_CARD_FACE_GE_3`（**未移植**） |
| b | `H2.Simple` | `fully_surrounded_simple_hypermap` | **未移植** |
| c | ✅ 已交 | `azim_dart_azim_in_fan` | 本件 |
| d | `x ∈ dartsOfHyp_p3 E V`（面 ⊆ darts） | `in_face_imp_in_dart` / `inE_eq_in_dart1` | 未移植（小） |
| 4 | 装配 | `f_surr_localization` | `LVDUCXU`（std3）已给 5 合取，只差 a/b/c/d + `localFan_p3 → LocalFan` 桥（`LocalFan.of_localFan_p3` 需 `hno`） |

**W22c-ii 建议**：先落 **条件形** `p22c_f_surr_localization_cond`（`hcard : 2 < FF.ncard` /
`hsimple : H2.Simple` 显式槽 + 本件件 1 + 面⊆darts），估 **60–90 行**；a/b 两件另立波
（`CARD_SET_OF_EDGE_GT_1_IMP_CARD_FACE_GE_3` 与 `fully_surrounded_simple_hypermap` 的 Lean 折算，
估 80–140）。W22d 可先用条件形接上（`hL` 槽吃 `hcard`/`hsimple` 两个额外前提）。

## K3. 验收

- 岛编译 **RC=0，0 error / 0 warning**，1/1 标准三（`logs/compile_w22c.log`）。
- 禁词 0；comment-depth 4/4、max 1、final 0；59 行。
- 编译迭代 3 轮（error 计数 **1 → 1 → 0**：`AZIM_CYCLE_EQ_SIGMA_FAN_ALT` 是等式不是目标 ⇒
  须 `rw`；其 LHS 是 `azimCycle_p2` 而目标是 `_p3` ⇒ 须 `show` 成 `_p3` 形）。

## K4. patch

`patch_w22c.diff`：new file **+59 / −0**；`git apply --check` **PASS** 于 `f0895470`（`git archive`）
与当前 HEAD。sha256：源 `be2ca8ee…`、patch `5d3cb0a1…`。

## K5. UNRESOLVED / 交班

- 件 1 已交；**W22c-ii（件 2/3/4）= 条件形装配 + a/b 两件**，边界与估行见 §K2。
- 本轮按 §7 止损：本车道上下文已耗尽，未做第三轮结构性尝试（未触发「3 轮卡死」，是预算止损）。

---

# 续：W22c-ii — 件 d（面 ⊆ darts）（新文件 `LocalAuto7W22cii` 31 行，1 件；条件形剩余步骤已钉死）—— 2026-11-10

- 基线 HEAD **`bc0cf76c`**；单文件 patch；W22c / W22b / W22a / W21 / LA2 / LA9 零改动。
- **本波只交件 d**（§7 止损：本车道上下文耗尽；条件形本体的**精确剩余步骤**见 §L2，可直接派下一波）。

## L1. 件（1 件，31 行）

| 件 | 行 | 陈述 | axioms |
|---|---|---|---|
| **`p22c2_face_subset_darts`** | 24–27 | `x ∈ H.darts → H.face x ⊆ ↑H.darts` | `[propext, choice, Quot.sound]` |

**= HOL `in_face_imp_in_dart` 的 Lean 形**：面是 `faceMap` 的轨道，`faceMap` 在 `darts` 上
`PermutesOn` ⇒ 轨道 ⊆ darts（`orbitMap_subset_of_permutesOn` + `Hypermap.faceMap_permutes`）。

验收：岛编译 RC=0，0 error / 0 warning，1/1 标准三；禁词 0；comment-depth 3/3、max 1、final 0；31 行。
`patch_w22cii.diff`：**+31 / −0**；`apply --check` **PASS** 于 `bc0cf76c`（`git archive`）与当前 HEAD。
sha256：源 `aa5b563d…`、patch `fadc2a08…`。

## L2. `p22c2_f_surr_localization_cond` 的**精确剩余步骤**（机器已核签名）

**已核签名**（`logs/probe_w22c2.log`）：

```
LocalFan.of_localFan_p3 : localFan_p3 V E FF → dartsOfHyp_p3 E V = dart1OfFan V E → LocalFan V E FF
IsHypOn_p10 x V E HS = (↑HS.darts = dartsOfHyp_p3 E V ∧ edgeMap = eeOfHyp_p3 x V E ∧
                        nodeMap = nnOfHyp_p3 x V E ∧ faceMap = ffOfHyp_p3 x V E)
orbitMap_subset_of_permutesOn : PermutesOn f s → x ∈ s → orbitMap f x ⊆ ↑s
```

**剩余 5 步**（估 60–85 行）：

1. **面⊆darts 两侧**：`hH1.1 : ↑H1.darts = dartsOfHyp_p3 E V` + `hFF : FF = H1.face x` + `hx` ⇒
   `FF ⊆ ↑H1.darts`（用件 d）；同法对 `H2`（`hH2.1`）⇒ `FF ⊆ ↑H2.darts`。
2. **边成员性提取**：由 `y ∈ FF ⊆ ↑H1.darts = dartsOfHyp_p3 E V` 得 `{y.1,y.2} ∈ E`；
   需一条 `dartsOfHyp_p3 E V ⊆ {d | {d.1,d.2} ∈ E}`（`dart1OfFan` 同体；先 `#print dartsOfHyp_p3` 定形）。
   同法对切片扇得 `{y.1,y.2} ∈ ePrime_p3 E FF`。
3. **azim 合取**：`LVDUCXU` 给 `azimInFan_p3 y E = azimInFan_p3 y (ePrime_p3 E FF)`；
   用 **W22c 的 `p22c_azimDart_eq_azimInFan`** 双向换成
   `azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y`（各需第 2 步的边成员性）。
4. **wedge 合取**：`LVDUCXU` 给 `_p3` 形，`wedgeInFanGt_p3 = wedgeInFanGt_p2`（定义同体 ⇒ `rfl`）。
5. **local_fan 合取**：`LVDUCXU` 的第三合取（`2 < FF.ncard ∧ H2.Simple → localFan_p3 …`）
   + `LocalFan.of_localFan_p3` ⇒ 需 **`hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
   = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)`** 作显式槽（先试 `rfl`/`ext`，不行就作槽）。

**槽**：`hcard : 2 < FF.ncard` / `hsimple : H2.Simple` / （可能）`hno`。

## L3. **W22d 的消费形状**（`p21` 的 `hL` 槽）

W22d（`f_surr_localization_convex_local`）落地后，`p21_fully_surrounded_perimeter_bound` 的 `hL` 需
`∀ d ∈ (hypermapOfFanTl V E hfan).darts, ConvexLocalFan (vPrime_p2 V (H.face d)) (ePrime_p2 E (H.face d)) (H.face d)`。
条件形接法：

* 若 a/b 已证（W22c-iii）：`hL := fun d hd => …`（`f_surr_localization` 的 `LocalFan` + 凸半）；
* 若 a/b 仍是槽：`p21` 的调用方多传 `hcard`/`hsimple` 两个前提（对每个 `d` 实例化），
  W22d 的陈述也随之带这两个槽 —— **形状不需改，只多两个前件**。

## L4. W22c-iii 边界（a/b 两件，80–140）

| 件 | HOL | Lean 估 | 卡点 |
|---|---|---|---|
| `CARD_SET_OF_EDGE_GT_1_IMP_CARD_FACE_GE_3` | ~25 | 40–70 | 需 hypermap 面-轨道基数与度的关系（树内 `orbitMap`/`faceMap` 的计数件） |
| `fully_surrounded_simple_hypermap` | ~10 | 40–70 | `Simple` 谓词（`H.Simple` 的定义 + fan 的 `fan6`/`graph`） |

⇒ W22c-iii 落 a/b 后，L2 的两个槽消除，W22d 即可无条件收口。

---

# 续：W22c-ii-b — `dartsOfHyp_p3` 边成员性（新文件 `LocalAuto7W22ciib` 44 行，1 件；条件形剩余已缩到 4 步）—— 2026-11-10

- 基线 HEAD **`864bb27f`**；单文件 patch；W22c-ii / W22c / W22b / W22a / W21 / LA2 / LA9 零改动。
- **本波只交件 1**（§7 止损：本车道上下文耗尽）。条件形本体已写但**未过编译**（3 处机械 error），
  其剩余步骤已缩到 4 步（§M2），交下一波。

## M1. 件（1 件，44 行）

| 件 | 行 | 陈述 | axioms |
|---|---|---|---|
| **`p22c2_dartsOfHyp_subset`** | 34–41 | `FullySurrounded V E → dartsOfHyp_p3 E V ⊆ {d | {d.1,d.2} ∈ E}` | `[propext, choice, Quot.sound]` |

**机器已核定义**（`logs/probe_w22c2b.log`）：

```
dartsOfHyp_p3 E V = ordPairs_p3 E ∪ selfPairs_p3 E V
ordPairs_p3 E      = {p | {p.1, p.2} ∈ E}                          -- 定义即边
selfPairs_p3 E V   = {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p3 p.1 E = ∅}   -- 孤立点自环
```

⇒ 只需 `FullySurrounded`（无孤立点，`p22a_fs_has_edge`）排除自环支：自环支给
`EE_p3 d.1 E = ∅`，而 `d.1 ∈ V` 有邻居 `w`（`{d.1,w} ∈ E`）⇒ `w ∈ EE_p3 d.1 E` 矛盾。

**注意**：本件需 `hfs : FullySurrounded V E`（HOL RNSYJXM 整节假设）——条件形也必须带它
（否则 `dartsOfHyp_p3` 的自环支无法排除）。这是 §L2 未列的第 6 个前提，已补入。

验收：岛编译 RC=0，0 error / 0 warning，1/1 标准三；禁词 0；comment-depth 4/4、max 1、final 0。
`patch_w22ciib.diff`：**+44 / −0**；`apply --check` **PASS** 于 `864bb27f`（`git archive`）与当前 HEAD。
sha256：源 `453c38a5…`、patch `58ed1b6f…`。

## M2. 条件形本体的**剩余 4 步**（已写一版，3 处机械 error 已定位）

| # | 步 | 状态 | 修法 |
|---|---|---|---|
| 1 | 面⊆darts 两侧 | ✅ 已写 | `hFF, hH1.1` + `p22c2_face_subset_darts H1 (hH1.1 ▸ hx)`；`H2` 侧同法（`h1 ▸ hx` 链） |
| 2 | 边成员性 | ✅ 本件 | `p22c2_dartsOfHyp_subset hfs (hsub1 hy)`；切片侧 `hsub2 hy` 直接给 |
| 3 | azim 合取 | ⚠ error | `p22c_azimDart_eq_azimInFan` 双向 + `h2.1 y hy`；**error 在 `rw` 的 pattern**（`h2.1` 是 `∀`-函数，须 `h2.1 y hy` 先取成等式再 `rw`） |
| 4 | wedge 合取 | ⚠ error | `h2.2.1 y hy` / `h2.2.2 y hy`（同 3 的取法）；`_p3 = _p2` 用 `rfl` |
| 5 | local_fan 合取 | ⚠ error | `LocalFan.of_localFan_p3 (h3 ⟨hcard, hsimple⟩) hno`；`h3` 是 `→` 命题，`h3 ⟨…⟩` 取法需 `exact` 而非投影 |

**估**：剩余 **25–40 行**（纯机械修正，无新数学）。**槽**：`hfs`（新）、`hcard`、`hsimple`、`hno`。

## M3. W22d 调用形状（更新）

`p21` 的 `hL` 槽在条件形下需多传 **4 个前提**：`hfs`（每个 `d` 处的 `FullySurrounded V E`，
全局可得）、`hcard`（`2 < (H.face d).ncard`，a 件消）、`hsimple`（`H2.Simple`，b 件消）、
`hno`（切片扇 darts 等式）。

**消槽对表**：
| 槽 | 由谁消 |
|---|---|
| `hfs` | 全局假设（`fully_surrounded_perimeter_bound` 的前件 `FullySurrounded`）✅ 免费 |
| `hcard` | W22c-iii 的 a（`CARD_SET_OF_EDGE_GT_1_IMP_CARD_FACE_GE_3`，40–70） |
| `hsimple` | W22c-iii 的 b（`fully_surrounded_simple_hypermap`，40–70） |
| `hno` | W22c-iii（切片扇的 `FullySurrounded` ⇒ 无孤立点；或 `rfl`/`ext` 直接证） |

⇒ W22c-iii 落地后 W22d 无条件；否则 W22d 带 4 槽（`hfs` 免费，实质 3 槽）。

---

# 续：W22d 战役 wave 1 — 两件小件（`DART1_NOT_COLLINEAR_2` + `CLOSURE_MINIMAL_EQ`）—— 2026-11-10

- 基线 HEAD **`14d06edc`**；**两个独立 patch**（各自可单独落库）；主仓 tracked 零改动
  （`git status` 的 `LocalAuto7W22ciino.lean` 属另一车道）。

## N1. 件 1：`LocalAuto7W22dA.lean`（54 行，1 件）

| 件 | 行 | 陈述 | axioms |
|---|---|---|---|
| **`p22d_dart1NotCollinear2`** | 41–52 | `FAN 0 V E → (v,w) ∈ dart1OfFan → ¬Collinear3 0 v w ∧ ¬Collinear3 0 v (sigmaFan 0 V E v w)` | `[propext, choice, Quot.sound]` |

**= HOL `DART1_NOT_COLLINEAR_2`**（`fan/hypermap_and_fan.hl:2693`）。对照表：

| HOL | Lean |
|---|---|
| `~collinear {vec 0,v,w}` | `¬ Collinear3 0 v w` |
| `sigma_fan (vec 0) V E v w` | `sigmaFan 0 V E v w` |
| `(v,w) IN dart1_of_fan` | `(v,w) ∈ dart1OfFan V E`（`= {d | {d.1,d.2} ∈ E}`） |

**证明路线（比 HOL 短得多）**：两半都走 **`fan6`**（`FAN` 第五合取 `∀ e ∈ E, ¬Collinear ℝ (insert 0 e)`）；
第二半先证 `sigmaFan … ∈ setOfEdge v V E`（`sigmaFan` 单点支 `if_pos` / 否则 `SIGMA_FAN` 的
`if_neg` 支），再由 `properties_of_setOfEdge_fan` 换成 `{v, sigmaFan …} ∈ E` 交 `fan6`。
**不需要 HOL 用的 `node (hypermap_of_fan …)` 路线**（那是为了绕 `sigma_fan ∈ dart1` 的
hypermap 层，我们有 `properties_of_setOfEdge_fan` 直取）。

## N2. 件 2：`LocalAuto7W22dB.lean`（39 行，1 件）

| 件 | 行 | 陈述 | axioms |
|---|---|---|---|
| **`p22d_closureMinimalEq`** | 36–38 | `IsClosed t → (closure s ⊆ t ↔ s ⊆ t)`（任意拓扑空间） | `[propext, choice, Quot.sound]` |

**= HOL Light `CLOSURE_MINIMAL_EQ`**（`Multivariate/topology1.ml:1758`，**通用拓扑件**）。
对照表：`closed t` ↦ `IsClosed t`；`closure s SUBSET t` ↦ `closure s ⊆ t`；`s SUBSET t` ↦ `s ⊆ t`。
证明 2 行：`→` `Set.Subset.trans subset_closure`；`←` `closure_minimal h ht`。

## N3. 验收（唯一语言 `#print axioms`）

```
'Kepler.Text.p22d_dart1NotCollinear2' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22d_closureMinimalEq' depends on axioms: [propext, choice, Quot.sound]
```

- 两件岛编译均 RC=0，**0 error / 0 warning**，2/2 标准三、零 `sorryAx`（`logs/compile_w22dA.log` /
  `logs/compile_w22dB.log`）。
- 禁词 0；comment-depth 各 3/3、max 1、final 0；54 / 39 行。
- 件 1 编译迭代 2 轮（**1 → 0**：`sigmaFan` 单点支的 `if_pos` 只改 sigmaFan，须再用 `hne ▸` 把
  `setOfEdge` 换成 `{w}`）；件 2 一次通过。

## N4. patch

| patch | 内容 | apply-check |
|---|---|---|
| `patch_w22dA.diff` | new file **+54 / −0** | **PASS** @ `14d06edc`（`git archive`）与当前 HEAD |
| `patch_w22dB.diff` | new file **+39 / −0** | 同上 |

sha256：A `ae1c779a…`、B `2ee1db8c…`。

## N5. 战役进度（wave 1 后）

| 件 | 状态 |
|---|---|
| `DART1_NOT_COLLINEAR_2` | ✅ **本波** |
| `CLOSURE_MINIMAL_EQ` | ✅ **本波** |
| `LINEAR_FACE_2` / `IN_DART1_OF_FAN_IMP_CARD_FACE_GT_1` / `fan_hypermaps_iso` / `iso_simple` / `wedge_in_fan_gt_eq_w_dart_fan` | ❌ 下一波（按编排者裁决不碰） |

⇒ 战役剩 **5 件**（原估 470–770，本波 93 行已核销两件小件；剩余估 ~420–690）。

---

# 续：W22d wave 2 — `fan_hypermaps_iso` 坍缩判定 + 件 1（`LocalAuto7W22dC` 55 行）—— 2026-11-10

- 基线 HEAD **`955181fd`**；单文件 patch；主仓 tracked 零改动。

## O0. **接单判定：`fan_hypermaps_iso` + `iso_simple` 在 Lean 下坍缩（短版成立）**

| HOL | Lean 判定 |
|---|---|
| `fan_hypermaps_iso`（`hypermap_iso-compiled.hl:1092`）：`(hypermap1_of_fanx (vec 0,V,E)) iso (hypermap_of_fan (V,E))` | **坍缩为「映射相等」**：`hypermap1OfFanx`/`hypermap1OfFan` **全树零命中**（本批 `grep`），Lean 只有一个扇超映射 `hypermapOfFan`（`Fan.lean:1189`）⇒ HOL 的「两扇超映射同构」**无对象**，实质内容退化为：同一 `(V,E)` 上两个 `IsHypOn_p10` 超映射四条映射相等 |
| `iso_simple_imp`（`hypermap_iso-compiled.hl:699`）：`simple_hypermap G ==> simple_hypermap H` | **坍缩为 `Simple` 的映射相等传输**：`Simple H := ∀ x ∈ H.darts, H.node x ∩ H.face x = {x}`（`Hypermap.lean:1058`），只依赖四条映射 ⇒ **不需要 iso 定义层** |

**⇒ `IsHypOn_p10` 已含 iso 的全部实质内容**（四条映射等式），件**坍缩到 ~20–30 行**（不是 120–200）。

## O1. 件 1（已交，55 行）

| 件 | 行 | 陈述 | axioms |
|---|---|---|---|
| **`p22d_isHypOn_maps_eq`** | 41–49 | `IsHypOn_p10 0 V E H1 → IsHypOn_p10 0 V E H2 → H1.darts = H2.darts ∧ edgeMap 相等 ∧ nodeMap 相等 ∧ faceMap 相等` | `[propext, choice, Quot.sound]` |

`darts` 取 **Finset 等式**（`IsHypOn_p10` 给的是 Set 等式，经 `Finset.coe_injective` 转）。
验收：岛编译 RC=0，0 error / 0 warning，1/1 标准三；禁词 0；comment-depth 4/4；55 行。
`patch_w22dC.diff`：**+55 / −0**；`apply --check` **PASS** 于 `955181fd`（`git archive`）与当前 HEAD。
sha256 `6641a896…`。

## O2. 件 2/3 的**机械边界**（1 轮可收）

`p22d_simple_congr` / `p22d_simple_of_isHypOn` 已写但未过编译：`simp only [Hypermap.Simple]` 后
目标里是 `H.node x`（**定义名**，非 `orbitMap H.nodeMap x`）⇒ `rw [hn]`（`hn : H1.nodeMap = H2.nodeMap`）
命中不到。修法：`simp only [Hypermap.Simple, Hypermap.node, Hypermap.face]`（把 `H.node`/`H.face`
一并展开成 `orbitMap H.nodeMap x`）后再 `rw [hd]`/`rw [hn]`/`rw [hf]`。
（本批已试 3 轮，第 4 轮未及执行——上下文耗尽；**估 10–15 行**。）

## O3. **重要限制（DIFFERS，如实报）：本件不消 `hsimple`**

`SRPRNPL` 给的是**原扇** `hypermapOfFan 0 V E` 的 `Simple`；切片扇 `H2` 的 `IsHypOn_p10` 是
**不同 `(V,E)`**（`vPrime_p3 V FF` / `ePrime_p3 E FF`）⇒ 映射不等 ⇒ `p22d_simple_of_isHypOn`
**不能跨 `(V,E)` 用**。切片扇的 `Simple` 仍缺 HOL `localization_simple_hypermap`
（**全树零命中**，几何命题，非 iso 传输）⇒ **W22c-iii 的 `hsimple` 仍是永久槽**（本件不消它）。

⇒ 编排者给的两项用途中：**① 不成立**（iso 转移不跨 V,E）；**② 部分成立**（同 `(V,E)` 内的
conforming→Simple 传输可用，但切片扇的 conforming 仍需 `localization_conforming`，同为零命中）。

## O4. 战役进度

✅ `DART1_NOT_COLLINEAR_2`｜✅ `CLOSURE_MINIMAL_EQ`｜✅ `fan_hypermaps_iso`（坍缩，件 1）｜
⚠ `iso_simple`（坍缩，件 2/3 剩 10–15 行机械）｜❌ `LINEAR_FACE_2` / `IN_DART1_OF_FAN_IMP_CARD_FACE_GT_1` /
`wedge_in_fan_gt_eq_w_dart_fan`（下一波）。

---

# 续：W22d wave 3 — `localization_simple_hypermap` 展开/桥（`LocalAuto7W22dF` 42 行，1 件；主体交班）—— 2026-11-10

- 基线 HEAD **`d5f19872`**；单文件 patch；主仓 tracked 零改动。
- 按工单「上下文将尽 ⇒ 优先交可独立编译的部分（展开/桥 一个 patch），主体留清晰交班」。

## P1. 件（1 件，42 行）

| 件 | 行 | 陈述 | axioms |
|---|---|---|---|
| **`p22d_simple_expand`** | 35–39 | `H.Simple ↔ ∀ x ∈ H.darts, orbitMap H.nodeMap x ∩ orbitMap H.faceMap x = {x}` | `[propext, Quot.sound]` |

**DIFFERS（绕法，按编排者确认）**：HOL `dartH` ⇒ `p22c2_face_subset_darts`（W22c-ii，已落）；
HOL `hypermap_HYP_elim` ⇒ `IsHypOn_p10` 的四映射等式（Lean 侧同一内容）；**不新造同义件**。

验收：岛编译 RC=0，0 error / 0 warning，1/1 标准三；禁词 0；comment-depth 3/3、max 1、final 0。
`patch_w22dF.diff`：**+42 / −0**；`apply --check` **PASS** 于 `d5f19872`（`git archive`）与当前 HEAD。
sha256 `1c1390de…`。

## P2. 主体交班（**陈述 + 分支表 + 已证子步**）

### P2.1 目标陈述（HOL → Lean 对表）

| HOL（RNSYJXM:182-186） | Lean |
|---|---|
| `f ∈ face_set (hypermap_of_fan (V,E))` | `FF ∈ (hypermapOfFanTl V E hfan).faceSet`（或 `FF = H1.face x`，`x ∈ dartsOfHyp_p3 E V`） |
| `2 ≤ CARD f` | `2 ≤ FF.ncard` |
| `simple_hypermap (hypermap_of_fan (V,E))` | `H1.Simple`（`IsHypOn_p10 0 V E H1`） |
| `simple_hypermap (hypermap_of_fan (v_prime V f, e_prime E f))` | **`H2.Simple`**（`IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2`） |

即：`FAN 0 V E → IsHypOn_p10 0 V E H1 → x ∈ dartsOfHyp_p3 E V → FF = H1.face x →
IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2 → 2 ≤ FF.ncard → H1.Simple → H2.Simple`。

### P2.2 分支表（HOL 76 行 dense 的三段）

| # | HOL 段 | Lean 内容 | 状态 |
|---|---|---|---|
| 1 | `simple_hypermap` 展开 + `dartH` | **`p22d_simple_expand`（本件）+ `p22c2_face_subset_darts`** | ✅ |
| 2 | `lemma_face_representation` + `LVDUCXU` | **`p20_face_representation` + `LVDUCXU`**（均 std3）⇒ 取 `x` 与 `H2.face x = FF` | ✅ 材料齐 |
| 3 | **`nnOfHyp_p3 ∩ ffOfHyp_p3 = {x}` 的逐点证明** | 切片扇的 `nodeMap`/`faceMap` 在 `x` 处的交集——需 `nnOfHyp_p3`/`ffOfHyp_p3` 的**轨道展开**（`Simple` 的实质） | ❌ **主体，未证** |

### P2.3 已证子步（可直接消费）

* `p22d_simple_expand`（本件）：`Simple` 的轨道形；
* `p22c2_face_subset_darts`（W22c-ii）：`x ∈ H.darts → H.face x ⊆ ↑H.darts`；
* `p22d_simple_congr` / `p22d_simple_of_isHypOn`（wave 2，`8c717a72`）：**同 `(V,E)`** 内
  `Simple` 的映射相等传输（**不跨 `(V,E)`**，见 ERRATA）；
* `LVDUCXU`（LA10:1708，std3）：切片扇 5 合取 + `FF = H2.face x`；
* `IMP_FAN_V_PRIME_E_PRIME`（LA3:2247）：切片扇 `FAN`。

### P2.4 第 2 件（`IsHypOn_p10` 形）的 1 处机械残留

`p22d_simple_dart_form`：`H.Simple ↔ ∀ x ∈ dartsOfHyp_p3 E V, orbitMap H.nodeMap x ∩
orbitMap H.faceMap x = {x}`。`hH.1 : ↑H.darts = dartsOfHyp_p3 E V`（**Set** 等式）与
`x ∈ H.darts`（**Finset** 成员）不直接 `rw` ⇒ 须 `rw [← hH.1] at hx` 前先
`show x ∈ (↑H.darts : Set _)`（或 `Finset.mem_coe`）。**估 5 行**。

### P2.5 §7 止损声明

主体（P2.2 第 3 段）需切片扇 `nodeMap`/`faceMap` 的轨道展开，**未证**；本波上下文耗尽，
按 §7 交边界。**不宣称 `hsimple` 已消**。
