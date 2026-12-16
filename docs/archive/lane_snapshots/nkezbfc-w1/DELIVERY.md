# DELIVERY — `nkezbfc-scout` → 施工 wave 1（WSEWPCH generic 支，先补桩）

- 车道：`nkezbfc-scout`（施工 wave 1）；主仓 HEAD 侦察/施工开始 `9147c4ec`，施工期间 HEAD 推进到
  `e4843930`（与本件 import 闭包无关；见 `logs/` 中 olean 新鲜度检查）。
- 产物路径（主仓新文件，**untracked**）：`lean/Kepler/Text/LocalFanPerimeterGeneric.lean`
- Patch：`~/c17_backup/lane_snapshots/nkezbfc-w1/patch.diff`（`git apply --check` RC=0，
  应用到空树后与主仓文件逐字节相同）。
- 日志：`logs/compile1.log`（第 1 轮失败，见 §5）、`logs/compile2.log`（岛编译）、
  `logs/compile_inplace.log` / `compile_inplace2.log`（主仓原位岛编译）、`logs/probe_axioms.log`。

## 1. 件数 / 行数

| 类别 | 内容 |
|---|---|
| 文件 | 1 个新文件（`LocalFanPerimeterGeneric.lean`） |
| 行数 | **191**（≤220 预算） |
| 公开声明 | **2**：`p13w_convexLocalFan_p2_of_clf`（LA1→LA2 桥）、`p13w_generic_perimeter`（generic 支主件） |
| private 声明 | **3**：`p13w_setSum_congr` / `p13w_setSum_neg` / `p13w_setSum_image` |
| example | **1**：接线探针（`hNKE` 直接写在 `polarFan` 三元组投影上） |
| 探针 | 文件末尾 2 条 `#print axioms` |

## 2. 岛编译 RC

- 主仓原位：`cd lean && nice -n 19 lake env lean -o /tmp/nkezbfc-w1/build/Kepler/Text/LocalFanPerimeterGeneric.olean Kepler/Text/LocalFanPerimeterGeneric.lean`
- **RC=0**；无 error / 无 warning（`logs/compile_inplace2.log` 只有两条 `#print axioms` 输出）。
- 编译前池内并发 `bin/lean` 进程数 = 0（按用户要求先查 `ps aux`）。

## 3. `#print axioms` 输出（逐字）

```
'Kepler.Text.p13w_convexLocalFan_p2_of_clf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.p13w_generic_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
```

→ 两件均 **标准三**（无 `sorryAx` / 无新增公理）。

## 4. 与 LA7 `WSEWPCH` 的接线说明（W11 总装可直接消费）

主件签名（完整）：

```lean
theorem p13w_generic_perimeter
    {V' : Set V3} {E' : Set (Set V3)} {FF' : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF)
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hg : Generic V E)
    (hia : ∀ v ∈ V, interiorAngle1 (0 : V3) FF v < Real.pi)
    (hp : polarFan V E FF = (V', E', FF'))
    (hNKE : 0 ≤ solLocal_p2 E' FF') :
    fanPerimeter V E FF ≤ 2 * Real.pi
```

W11 总装车道要做的三件事：

1. **取 `hp`**：HOL 的 `SUBGOAL_THEN \`?vef. vef = polar_fan(V,E,FF)\`` 对应 Lean 的
   `refine ⟨polarFan V E FF, rfl⟩`（V'/E'/FF' 由 rfl 绑定）。
2. **填 `hNKE`**：后续波 B/C/D 产出的 NKEZBFC 收口件，形如
   `0 ≤ solLocal_p2 E' FF'`（树内 `LocalAuto2.lean:1606` 的陈述；p2 词汇）。
   本文件末尾的 `example` 已验证「`hNKE` 直接写在 `(polarFan V E FF).2.1/.2.2` 投影上」
   的调用形也编译通过。
3. **拼总装**：本件 + `FAN_PERIMETER_LE_2PI_OF_CIRCULAR`（LA7:7134）+
   `…_OF_LUNAR`（LA7:4838）+ `…_OF_CARD_LE`（LA7:4014）+ W12 straight 支，
   按 CIZMRRH 三分 + `hia` 分叉拼成 **`WSEWPCH_final`（新名）**。
   **不能**原位填 `LocalAuto7.lean:7335-7337` 的 `WSEWPCH`：LA7 与 LA14 成环
   （LA14:69 → XivphksKit:30 → LA7），而本件所需的一切都在 LA7 的 import 闭包内，
   最终件应落在 LA14 与 LA7 的共同下游新文件（见 `SCOUT.md` §0 第 5 条）。

主件的证明结构（与 HOL `polar_fan.hl:2553-2623` 一一对应）：

| 步 | HOL | 本件 |
|---|---|---|
| 1 | `BGMIFTE` | `BGMIFTE hcl hedge hg hia hp`（五合取） |
| 2 | `NKEZBFC`（参数槽） | `hNKE` |
| 3 | `SOL_LOFA_EQ_SUM_INANGLE` | `SOL_LOFA_EQ_SUM_INANGLE_p9 hcl2`（先过本文件 §1 的 LA1→LA2 桥） |
| 4 | `--s = t` 算术收口 | `set S` + `hSeq`/`hper`/`hperS` + `linarith` |
| 5 | `JNVXCRC` + `SUM_IMAGE` + prime 单射 | `hV'` + `p13w_setSum_image` + `P11W_PRIME_INJ` |
| 6 | BGMIFTE 第二弧半 | `harc2` |
| 7 | `LOFA_IMP_CARD_FF_V_EQ` + `SUM_EQ_GENERAL` | `FAN_PERIMETER hcl.1 hedge` + `p13w_setSum_congr` |

## 5. 施工记录（关键发现 / 止损边界）

- **关键发现 1（import 约束的实质）**：唯一现成的公开桥 `w15_clf2` 在 **LA14:6117**，
  被「不许 import LA14」挡住。本件用 AzimBridge 的公开件重建了
  `p13w_convexLocalFan_p2_of_clf`（`localFan_data` + `localFan_p2.of_LocalFan_noIso` +
  `azimInFan_eq_azimInFan_p3` + `wedgeInFanGe_eq_wedgeInFanGe_p3` + p2/p3 的 rfl 相等），
  证明模式与 LA37 的私有 `la37g5_clf2` 相同，**std3**。
- **关键发现 2（假 sorryAx）**：第 1 轮编译时 `p13w_generic_perimeter` 报 `sorryAx`，
  根因不是证明用了未完成件，而是 private helper `p13w_setSum_image` 的
  `Finset.sum_nbij` 方向写反（第 1 轮 error），Lean 为失败的声明合成 sorry 占位并污染下游。
  修正后（image 重索引改为 `setSum s (f ∘ p) = setSum (p '' s) f` 方向）两件均 std3。
- **未越界**：没有碰 `NKEZBFC` 本体（LA2:1606）、`EJRCFJD_ALT2`（LA2:1589）、stepB
  （LA9:3163 槽）、LA7/LA2 任何一行。没有新增 `sorry`/`admit`/`native_decide`/`axiom` 声明
  （文件末尾只有 `#print axioms` 探针）。
- **闸门自查**：禁词扫描（code lines）NONE；`axiom` 声明 NONE；comment depth max=1 final=0；
  `git status --porcelain` 只有 `?? lean/Kepler/Text/LocalFanPerimeterGeneric.lean`
  （tracked 零改动）；patch `git apply --check` RC=0。

## 6. import 闭包（实测）

单条 `import Kepler.Text.LocalAuto7`，传递闭包：

- `LocalAuto7` 直接：`Geom.Aff`、`Geom.LuneVolume`、`Text.Fan`、`Text.LocalAuto1`、
  `Text.PackingAuto5`、`Text.AzimBridge`、`Text.LocalAuto5`、`Text.LocalAuto9`、
  `Text.LocalAuto35`、`Text.LocalAuto37`、`Mathlib`。
- 名字来源：`BGMIFTE`/`polarFan`/`fanPerimeter`/`FAN_PERIMETER`/`P11W_PRIME_INJ`/
  `LOCAL_FAN_IMP_HEDGE`（LA7）；`SOL_LOFA_EQ_SUM_INANGLE_p9`/`solLocal_p2/p9`/
  `convexLocalFan_p2`（LA9/LA2）；`localFan_data`/`localFan_p2.of_LocalFan_p3`/
  `azimInFan_eq_azimInFan_p3`/`wedgeInFanGe_eq_wedgeInFanGe_p3`/`localFanEquiv_p35`
  （AzimBridge）；`ConvexLocalFan`/`Generic`/`interiorAngle1`（LA1）；`V3`/`cross3`/`arcV`
  （Geom）。
- **不含 `LocalAuto14`**（`EGHNAVX` / `w15_clf2` 只在 stepB / 后续波需要）。

## 7. 验收命令（可直接复制）

```bash
cd lean
nice -n 19 lake env lean -o /tmp/nkezbfc-w1/build/Kepler/Text/LocalFanPerimeterGeneric.olean \
  Kepler/Text/LocalFanPerimeterGeneric.lean
# 期望：RC=0，两条 #print axioms 均为 [propext, Classical.choice, Quot.sound]
```
