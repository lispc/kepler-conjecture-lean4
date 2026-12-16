# DELIVERY — wave C-W4b-i-2：`hstep` 闭环判定探针（结论：不可行，止损）

- 车道：`nkezbfc-scout`（stepB 指定车道，W4b-i-2 批）；主仓 HEAD **`413849f3`**；
  **主仓零改动**（`git status --porcelain` 空），只交 patch。
- 产物（本目录）：
  - 源文件：`LocalFanStepBW4bI2.lean`（lane 工作副本 `/tmp/nkezbfc-w4bi2/Kepler/Text/`）
  - Patch：`patch_w4b_i2.diff`（新增 `lean/Kepler/Text/LocalFanStepBW4bI2.lean`；
    `git apply --check` OK；空树应用与 lane 源文件逐字节相同）
  - 日志：`logs/probe.log`（岛编译 + 内嵌 `#check`/`#print axioms`）

## 0. 结论（先读）

**探针判定：`hstep` 的第二析取不能由索引互异 / 现有件闭合；`hstep` 需要一条新的
平面径向序引理，且该引理与 `hstep` 本身几乎等价（见 §3 的手推代数）。**
按工单第 3 条（判定不可行 → 交探针输出 + 缺口清单）止损，未硬凑 `hstep`。

## 1. 探针件（3 件，全标准三 / RC=0）

| 件 | 内容 | axioms |
|---|---|---|
| `pW4bI2_probe_witness` | 第二析取 + telescope ⇒ `∃ j1 ≤ j, vv(j+2) ∈ affGe{0}{vv j1, vv(j1+1)}` | 标准三 |
| `pW4bI2_probe_no_index_contradiction` | `j1 ≤ j → ¬(j1 = j+2)`（`omega`） | `[propext, Quot.sound]` |
| `pW4bI2_iter_card_eq` | `ρ^[V.ncard] v = v`（= 公开 `LOFA_IMP_ITER_RHO_NODE_ID`，LA5:7706） | 标准三 |

岛编译 RC=0，0 error / 0 warning；禁词零；comment depth max=1 final=0；
import 仅 `LocalFanStepBW4`。

## 2. 探针结论（`#check`/`#print axioms` 原文）

```
@Kepler.Text.pW4bI2_probe_witness : ∀ {V : Set Kepler.Geom.V3} {E : Set (Set Kepler.Geom.V3)}
  {FF : Set (Kepler.Geom.V3 × Kepler.Geom.V3)},
  Kepler.Text.convexLocalFan_p2 V E FF → ... →
    vv (j + 2) ∈ Kepler.Geom.affGe {0} {v, vv (j + 1)} →
      ∃ j1, j1 ≤ j ∧ vv (j + 2) ∈ Kepler.Geom.affGe {0} {vv j1, vv (j1 + 1)}
'Kepler.Text.pW4bI2_probe_witness' depends on axioms: [propext, Classical.choice, Quot.sound]

@Kepler.Text.pW4bI2_probe_no_index_contradiction : ∀ {j1 j : ℕ}, j1 ≤ j → ¬j1 = j + 2
'Kepler.Text.pW4bI2_probe_no_index_contradiction' depends on axioms: [propext, Quot.sound]

@Kepler.Text.pW4bI2_iter_card_eq : ∀ {V E FF}, localFan_p2 V E FF → v ∈ V → ρ^[V.ncard] v = v
'Kepler.Text.pW4bI2_iter_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**解读**：
1. 第二析取在 telescope 指标下只能变成「某个 `j1 ≤ j` 的 union witness」，
   **没有任何假设把 `j1` 与 `j+2` 联系起来**（探针 2 机器验证 `j1 ≤ j ⟹ ¬(j1 = j+2)`）。
   因此 `LOFA_IMP_DIS_ELMS`（要 `a ≠ b` 且都 `< ncard`）**无法触发**——
   索引互异路线闭合不能。
2. 周期件 **已在库且公开**：`LOFA_IMP_ITER_RHO_NODE_ID`（LA5:7706，
   `ρ^[V.ncard] v = v`）。W5a 的基例 `vv k = v` 由 `hiter` + 此件直接得，
   **无需本地重造**（按指示「别双造」）。

## 3. 缺口清单（`hstep` 的真正阻塞）

**手推代数（不是机器验证，仅作为缺口定位）**：在平面 `span{v, ρv}` 内
（`g, ρg ∈ affGt{0,v}{ρv}` ⇒ 共面），写
`g = a•v + b•ρv`（`b>0`）、`ρg = c•v + d•ρv`（`d>0`）。
若第二析取 `ρg ∈ affGe{0}{v,g}` 即 `ρg = s•v + t•g`（`s,t ≥ 0`），则
`g = -s/t•v + (1/t)•ρg`：**`ρg` 的系数 `1/t > 0`，但 `v` 的系数 `-s/t ≤ 0`**。
即第二析取与 `hstep` 的锥形（两端系数均正）**不相容**；`s = 0` 时 v 系数为 0，
仍不严格。⇒ 第二析取必须由**扇几何**排除，而不是索引。

**缺的引理（新件，建议名）**：

> `pW5_flat_cone_order`：在凸局部扇中，若 `vv n, vv(n+1) ∈ affGt{0,v}{ρv}`
> （flat-run 半平面）且 `0 < n`，则 `vv n ∈ affGt {0}{v, vv(n+1)}`。

它与 `hstep` 几乎同义（只是把前提从 EGHNAVX 摘出来），所以闭它需要 HOL
2184-2242 的完整 AZIM_EQ + `decomposition_planar_by_angle_fan` + union 排除链，
**不是 20-30 行能补的**。建议单独立项（估 80-150），或改路线：
从 `azim 0 v ρv (vv n)` 的单调性（`MONO_AZIM_AS_BTA_I` / `bta` 递增）+
`sum4_azim_fan` 直接推锥形序（也需 decode）。

**已排除的错误路线**：
- 索引互异（探针 2 机器否定）；
- 直接用 `decomposition_planar_by_angle_fan` 的第一析取（它给出的是**析取**，
  第二析取不可省）；
- 用 `pW4b_iter_ee_mem` 的边成员（它属于下一步的 dart 级包含，不是 hstep 的
  排除手段——W4b 交班时怀疑过，本波已核明）。

## 4. 闸门自查

- 禁词（code lines，块注释/行注释已剥）：`sorry`/`admit`/`native_decide` **NONE**；
  `axiom` 声明 **NONE**。
- comment depth：**max=1 final=0**。
- 主仓 tracked 零改动；新文件未写入主仓（只交 patch）。
- 编译前 `ps` 显示 3 个 `bin/lean`（其它车道；本车道单文件；全池上限 3 内）。
- import 面：`import Kepler.Text.LocalFanStepBW4`（传递 BW3c/…/LA14），无直接 LA7。
- patch 对 HEAD `413849f3`：`git apply --check` OK；空树应用逐字节相同。

## 5. 账本建议

- `hstep` 挂起（UNRESOLVED-W4b-i-A：需新引理 `pW5_flat_cone_order`，
  估 80-150 或改 azim 单调路线）；W4b-ii（dart 级）的边成员片段已落，
  其余部分可先推进（不依赖 hstep 的件优先）。
- W5a 的周期件已确认在库（`LOFA_IMP_ITER_RHO_NODE_ID`），基例无阻塞；
  w 侧 telescope 的步进 `h4` 与 `hstep` 同类，需同一条缺口件。
