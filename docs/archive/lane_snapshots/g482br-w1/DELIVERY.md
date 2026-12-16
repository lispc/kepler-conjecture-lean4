# DELIVERY — 车道 `g482br-w1`（`general_482` 两桥件）

- 主仓 `~/repos/kepler-conjecture-lean4`。
  **开工 HEAD `a2401513`，交付对表 HEAD `5c77350a`**（2026-11-12 03:22，编排者 docs 续1002 落库）。
  两目标文件在 `a2401513..5c77350a` 间零改动（`git diff a2401513..5c77350a -- lean/Kepler/Text/LocalAuto18.lean lean/Kepler/Text/LocalAuto21Kit.lean` 输出 0 行），
  故 patch 对当前 HEAD 有效。
- 工作副本 `/tmp/g482br-w1/`；交付 `~/c17_backup/lane_snapshots/g482br-w1/`。
- **判词：A DONE（1/1）；B DONE（可行性成立且已落地 private 引理，1/1）。零 BLOCKED。**
- 主仓 tracked 零改动（车道收工时 `git status --porcelain` 为空；patch 未 apply、未 commit）。
- `patch.diff`：2 文件，**+136 / −4**；`git apply --check` **PASS（RC=0）**。

---

## 0. 一段话结论

**A**：`coplanar_delta_y_zero_p18`（`lean/Kepler/Text/LocalAuto18.lean:436`，旧 body `sorry`）已按 HOL
`IUNBUIG.hl:144` 的 `ASM_MESON_TAC[Terminal.DELTA_Y_POS_4POINTS; Oxlzlez.coplanar_delta_y; arith …]`
正形真证；陈述逐字未动。上游四件在 HEAD 全部 **标准三**（探针实测，见 §1），不构成 `sorryAx` 阻塞。
新 olean 探针：`'Kepler.Text.coplanar_delta_y_zero_p18' depends on axioms: [propext, Classical.choice, Quot.sound]`。
岛编 `declaration uses 'sorry'` 11 → **10**（恰 −1，即本件；文件其余 10 条任务外 sorry 未动）。

**B**：HOL `Collect_geom2.NOT_COL_EQ_UPS_X_POS`（`reference/flyspeck/text_formalization/leg/collect_geom2.hl:1420`）
的 Lean 孪生不在 LA21/LA18 任一侧 import 闭包（`EulerSimplexGeom.ea2_upsX_pos_iff` 在 :294，`#check` unknown）。
`ea2` 的证明是**自包含可移植**的：只需 4 个私有标量/坐标助手，其余复用 kit 既有私有件
（`w2_dist_sq` / `w2_smul_coe` / `w2_lagrangeP`），**零新增 import**。
已在 `lean/Kepler/Text/LocalAuto21Kit.lean` 末尾新增 private 引理 `g482_not_col_eq_upsX_pos`
（陈述按 HOL 原文方向：`¬ Collinear3 a b c ↔ 0 < upsX (dist a b ^ 2) (dist a c ^ 2) (dist b c ^ 2)`）。
新 olean 跨模块探针：`_private.Kepler.Text.LocalAuto21Kit.0.Kepler.Text.g482_not_col_eq_upsX_pos:
[propext, Classical.choice, Quot.sound]`；同文件内探针同结果。kit 岛编 0 error / 0 warning（基线也是 0）。

---

## 1. A 段：`coplanar_delta_y_zero_p18`

### 1.1 上游证词（HEAD 实测，均非 sorryAx）

| Lean 件 | 位置 | `#print axioms`（基线 olean 探针） |
|---|---|---|
| `DELTA_Y_POS_4POINTS_B`（= HOL `Terminal.DELTA_Y_POS_4POINTS`） | `LocalAuto38Bridge:503`，LA18 闭包可达 | `[propext, Classical.choice, Quot.sound]` |
| `POS_EQ_NOT_COPLANANR`（= HOL `Oxlzlez.coplanar_delta_y` 的 Lean 形式） | `PackingAuto18:3621` | 标准三 |
| `coplanar_eq_coplanar_alt` | `PackingAuto18:1654` | 标准三 |
| `delta_delta_x` | `PackingAuto18:3539` | 标准三 |
| 目标件（基线） | `LocalAuto18:436` | `[propext, sorryAx, Classical.choice, Quot.sound]` |

结论：上游无一 `sorryAx`，A 不判 BLOCKED。

### 1.2 证明路线（与 HOL 逐指令对应）

HOL：

```
REPEAT WEAKER_STRIP_TAC;
BY(ASM_MESON_TAC[Terminal.DELTA_Y_POS_4POINTS; Oxlzlez.coplanar_delta_y;
                 arith `&0 <= x ==> (~(&0 < x) <=> (x = &0))`])
```

Lean 同链：
1. `coplanar_eq_coplanar_alt`：`Coplanar S ↔ CoplanarAlt S`；
2. `deltaY …` 展开为 `deltaX` 的平方长度形，用 `delta_delta_x` 换成 `deltaP`（参数序
   `(d01²,d02²,d03²,d12²,d13²,d23²)`，与 `POS_EQ_NOT_COPLANANR u₀ u₁ u₂ u₃` 对齐）；
3. `POS_EQ_NOT_COPLANANR`：`0 < deltaP ↔ ¬ CoplanarAlt`；
4. `DELTA_Y_POS_4POINTS_B`：`0 ≤ deltaP`（HOL `DELTA_Y_POS_4POINTS`）；
5. `0 ≤ P` + `¬(0 < P)` ⇒ `P = 0`（`linarith`），反方向 `P = 0` ⇒ `¬(0 < P)` ⇒ `CoplanarAlt`。

### 1.3 验收（本车道自测）

- 岛编：`nice -n 19 lake env lean -o /tmp/g482br-w1/out/Kepler/Text/LocalAuto18.olean Kepler/Text/LocalAuto18.lean`，**RC=0 / 0 error**（`logs/isleA1.log`）。
- `declaration uses 'sorry'`：基线 **11** → 新 **10**（`logs/isleA1_base.log` vs `logs/isleA1.log`）；
  其余 warning 类别与计数逐项相同（67×unused simp arg、3×push_neg deprecation、2×simpa、2×`<;>`、1×Finset deprecation、1×unused variable），**无新增警告类型**。
- 新 olean 探针（shadow 前置 fresh olean，防 stale 假绿）：**标准三**（`logs/probeA1.log`）。
- 语句逐字未动（base/新文件同 4 行，仅行号平移）。
- 无新增 `axiom`/`sorry`/`admit`/`native_decide`（`grep '^+' patch.diff` 实测 NONE）。

---

## 2. B 段：`NOT_COL_EQ_UPS_X_POS`

### 2.1 可行性判定：**成立，已落地**

- HOL 正本：`collect_geom2.hl:1420`
  `!v1 v2 v3. ~ collinear {v1,v2,v3} <=> 0 < ups_x (dist(v1,v2)^2) (dist(v1,v3)^2) (dist(v2,v3)^2)`。
- Lean 既有真证：`EulerSimplexGeom.ea2_upsX_pos_iff`（:294）——但 `EulerSimplexGeom` 不在
  `LocalAuto18` 闭包、也不在 `LocalAuto21Kit`/`LocalAuto21` 闭包（探针 `#check` unknown，见 `logs/probe_baselineB.log`）。
- 移植成本实测：`ea2` 主证明只消费
  `ea2_dist_sq`、`ea2_dmix`、`ea2_ups_atoms`、`ea2_norm_cross_sq`、`ea2_collinear3_iff_cross`。
  kit 已有 `w2_dist_sq`、`w2_smul_coe`、`w2_lagrangeP`（= `norm_cross_sq` 的等价方向），
  故只补 4 个私有件：`g482_coe_sub`、`g482_dmix`、`g482_ups_atoms`、`g482_collinear3_iff_cross`。
  **零新增 import**（`upsX`/`deltaX` 经 `SphereKit`，`Collinear3`/`collinear3_iff_smul` 经 `Geom.Azim`，均在闭包）。
- 声明：`private theorem g482_not_col_eq_upsX_pos (a b c : V3) :
  ¬ Collinear3 a b c ↔ 0 < upsX (dist a b ^ 2) (dist a c ^ 2) (dist b c ^ 2)`。
  方向按 HOL 原文（`¬collinear` 左、`0 < ups_x` 右）；`ea2` 的 `Iff.symm` 即为本陈述。

### 2.2 验收（本车道自测）

- kit 岛编：**RC=0 / 0 error / 0 warning**；基线 pristine kit 同样 0/0（`logs/isleB5.log`、`logs/isleB1_base.log`）。
- 同文件内探针（fresh 精化，private 名可见）：主件与 4 个助手全部 **标准三**（`logs/probe_kit_self.log`）。
- 跨模块探针（shadow 前置 fresh `LocalAuto21Kit.olean`；`Lean.collectAxioms` 扫 `g482*`）：
  `g482_not_col_eq_upsX_pos` = `[propext, Classical.choice, Quot.sound]`（`logs/probeB2.log`）。
- fresh olean 与仓内旧 olean md5 不同（防 stale）：`out/LocalAuto21Kit.olean 1c7cec79…` vs
  `lean/.lake/build/lib/lean/…/LocalAuto21Kit.olean 17d165d2…`。

### 2.3 残余/交接

- 本件按工单要求是 **private**，因此 `LocalAuto21` 本体（另一模块）**不能**按名调用它。若 T1
  （`LEMMA_4828966562_p22`）的 Lean 证明要在 LA21 内使用 `NOT_COL_EQ_UPS_X_POS`，需再开一条
  **public wrapper**（一行 `theorem … := g482_not_col_eq_upsX_pos`）——属后续工单，本车道未擅自扩面。
- `LocalAuto21Kit` 头部声明的 import 纪律未被触碰（未增删任何 import；LA21 在 HEAD 本就 import 该 kit）。
- 本车道未编译 `LocalAuto21` 下游（岛协议只要求单文件）；private-only 增件不改公开 API，预期无影响。

---

## 3. 硬约束合规

| 约束 | 状态 |
|---|---|
| 不新增 `axiom`/`sorry`/`admit`/`native_decide` | ✅（patch 新增行 grep NONE；A 是替换 sorry，B 全真证） |
| 不改任何既有陈述 | ✅（A 语句 4 行逐字相同；B 只追加新声明） |
| 不删任务外 sorry | ✅（LA18 仅目标件 −1，其余 10 条原样） |
| 主仓 tracked 零改动 / 不 apply / 不 commit | ✅（`git status --porcelain` 空；patch 仅交付） |
| 只跑单文件 `nice -n 19 lake env lean`；并发 ≤3 | ✅（并发峰值 1；开工/各编译前 `ps` 均 0 占用） |
| 不跑 `lake build` / `auto_gate.sh` / 地图仪器 | ✅ |
| 产物落 `~/c17_backup/lane_snapshots/g482br-w1/` | ✅（`patch.diff`/`DELIVERY.md`/`Evidence.md`/`logs/`） |

## 4. 落库建议

1. 在 HEAD `5c77350a` 上 `git apply` 本 patch（`--check` 已 PASS）。
2. 闸：`cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto18.lean coplanar_delta_y_zero_p18`
   （B 的 private 引理无独立闸名；如编排者要闸，可加临时 public 探针文件，勿入库）。
3. 预期对表：LA18 该文件 sorry 11 → 10；B 只增 private 件，无 sorry 变化。
