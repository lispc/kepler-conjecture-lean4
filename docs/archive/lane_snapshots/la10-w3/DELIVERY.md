# la10-w3 DELIVERY

## 一句话结论

**LA10 收尾完成**：`lean/Kepler/Text/LocalAuto10.lean` 剩余 3 件（`FF_DISJOINT_ITS_IMAGE_CARD_EQ` / `DIH_K_HYP_E_PRIME` / `LVDUCXU`）全部真证，文件 `:= sorry` / 裸 `sorry` 行 / `\bsorry\b` token 由 **3 / 3 / 5 → 0 / 0 / 0**；3 件 `#print axioms` 均恰为 `[propext, Classical.choice, Quot.sound]`。LA10 的 12 件原始 sorry 至此全闭。

## 开工/收工基准

- 开工 HEAD：`91d9b029951bac0535c44f41145bb94872c421d3`（工作树仅车外 `lean/Kepler/Text/LocalAuto3.lean` 有未提交改动；LA10 干净）。
- 收工 HEAD：`91d9b029951bac0535c44f41145bb94872c421d3`（本波期间 HEAD 未推进）。
- kit base = 开工 HEAD；`git apply --check kit.diff` 于收工 HEAD 通过（`logs/apply_check.log`）。
- LA10 全程无车外 diff；主仓未写入任何 tracked/untracked 文件。

## 闭件表（3 件，statement 逐字冻结）

| # | 件 | HOL 锚 | `#print axioms` | 证明口径 |
|---|---|---|---|---|
| 1 | `FF_DISJOINT_ITS_IMAGE_CARD_EQ` | `LVDUCXU.hl:1423` | `[propext, Classical.choice, Quot.sound]` | 归约为「`nodeMap` 在 `FF` 上无不动点」，用 H2 的通用 hypermap 恒等式（`inverse2_hypermap_maps` + edge 对合 + `Simple`）把不动点逼成 `faceMap² = id`，再由 `card_orbit_le` 得 `ncard FF ≤ 2` 反证；像的基数用 `Set.ncard_image_of_injective`。 |
| 2 | `DIH_K_HYP_E_PRIME` | `LVDUCXU.hl:2088` | 同上 | `HAS_ORD2_INTERPRET` 证 `hasOrders edgeMap 2`（`e²=1` + `e≠id`）；不交性用 #1；覆盖用 `FAN_FACE_GT1_IMAGE_EE_OF_HYP` + `CARD_GT1_EE_OF_HYP_E_PRIME_EQ` + `n∘f=e`、`f '' FF = FF`（`ENF_IMAGE_ITSELF`）改写；最后 `DIH2K_FACE_SIMPLIZED.mp`。 |
| 3 | `LVDUCXU` | `LVDUCXU.hl:2249` | 同上 | 三合取纯装配：`LOCALIZE_PRESERVE_FACE`；`AZIM_IN_FAN_EQ_IZIM_E_PRIME` + `WEDGE_IN_FAN_EQ_WITH_E_PRIME`；`localFan_p3` 用 H2 直接作载体（`IsHypOn_p10` 四分量 + `lvd_fan_vPrime_ePrime` + `IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME` + #2）。 |

## 几何核路线与坑（`FF_DISJOINT_ITS_IMAGE_CARD_EQ`）

w2 已把目标归约为「`nodeMap` 在 `FF` 上无不动点」。本波发现**完全不需要** w2 卡点里那条 `EE = {b}` + `ivsAzimCycle` + 前驱的显式计算（HOL 原文 ~200 行走的是这条），改用 H2 自身的通用 hypermap 恒等式，把几何全部消掉：

1. 记 `e/n/f = H2.edgeMap/nodeMap/faceMap`，`x0=(a,b) ∈ FF`，`n x0 = x0`，`y := f x0`。
2. `n = e⁻¹ ∘ f⁻¹`（`inverse2_hypermap_maps.2.1`）；`e² = 1`（`eeOfHyp_p3` 在 dart 上交换、dart 外恒等，`EE_OF_HYP_PERMUTES_DARTS` 提供交换后仍在 dart 集）。故 `e = e⁻¹`。
3. 由 `n x0 = x0` 得 `f⁻¹ x0 = e x0`，再作用 `f`：`f (e x0) = x0`。
4. `n y = e⁻¹ (f⁻¹ (f x0)) = e⁻¹ x0 = e x0`。
5. `e x0 = f⁻¹ x0 ∈ face x0 = FF`，`y = f x0 ∈ face x0`，故 `e x0 ∈ node y ∩ face y`；`Simple` 在 `y`（`y ∈ darts`）给出 `e x0 = y`。
6. 于是 `f x0 = e x0` 且 `f (e x0) = x0`，即 `f² x0 = x0`；`card_orbit_le` 得 `ncard (face x0) ≤ 2`，与 `2 < ncard FF` 矛盾。
7. 不交性：若 `y ∈ FF ∩ n '' FF`，取 `z ∈ FF` 使 `n z = y`；`Simple` 在 `z` 给出 `y ∈ node z ∩ face z = {z}`，故 `y = z`、`n z = z`，与无不动点矛盾。
8. 基数等式：`Set.ncard_image_of_injective FF H2.nodeMap.injective`。

**坑**：
- `Simple` 只对 dart 生效；必须先 `FF = H2.face x`（`LOCALIZE_PRESERVE_FACE`）把 `z` 落进 `H2.face x` 再 `face_subset_darts`。
- `e²=1` 没有现成实例，必须从 `eeOfHyp_p3` 展开证（dart 上 swap、dart 外恒等；swap 后仍是 dart 用 `EE_OF_HYP_PERMUTES_DARTS`）。
- `eq_inv_of_mul_eq_one_left/right` 的方向容易搞反（本波踩过一次）；`face_eq_of_mem` 的方向同理。
- 一旦走「`EE = {b}` + 前驱」路线就会陷入 w2 记录的卡点；**通用恒等式路线 ~120 行、一次通过**，是本波的关键。

## LA10 清零状态

| 指标 | base（HEAD） | kit |
|---|---|---|
| `:= sorry` | 3 | **0** |
| 裸 `sorry` 行 | 3 | **0** |
| `\bsorry\b` token（含注释） | 5 | **0**（顺带更新了头注释里 4 行过时的 DISCHARGES 描述） |
| `declaration uses 'sorry'` warning | 3 | **0** |

- 17 个曾 sorry 的 decl（12 原始 + 5 前波）statement 逐字一致：`statement_identical=True`（`logs/verify.log`）。
- 其余 49 个 decl 无 statement 漂移；decl 总数 base 66 → kit 66，无缺失。
- 编译：`cd lean && nice -n 19 lake env lean /tmp/la10-w3/LocalAuto10.lean` → **exit 0**，仅 2 条既存 linter warning（`CARD_GT1_EE_OF_HYP_E_PRIME_EQ` 的 `h2`/`hcard` 未用，statement 冻结保留），无 sorry warning。
- axioms：3 件 + 抽查 3 件均 `[propext, Classical.choice, Quot.sound]`（`logs/axioms_final.log`）。

## 接线清单（LA10 休眠 kit）

1. **导入图未变**：`grep -rn "import Kepler.Text.LocalAuto10" lean/` = **0**；`LocalConcl`/root 仍不 import。LA10 对 `Kepler` 构建零影响。
2. **现在可安全接线**：LA10 文件已无任何 `sorryAx`，不再需要 w2 接线清单里「等 3 件闭后再接」的前置条件。建议下一波处理 w2 记录的 dedup 项后接线：`IsHypOn_p10` vs LA2 `IsHyp_p2`；`BIJ_p10`；`lvd_hypCarrier` vs LA3 `ELMS_OF_HYPERMAP_HYP` 的载体构造。
3. **LA6 消费路径**：LA10 侧 `LVDUCXU` 已闭，LA6 `HAFL_CIRCLE_FORM_LOCAL_FAN` 的 5 件上游全部就位；剩余缺口只在 LA6/LA2 侧：`p2 ↔ p3` 桥 + `import Kepler.Text.LocalAuto10`（w2 DELIVERY 已记录，本波未施工）。
4. **LA3 依赖**：LA10 import LA3；本波消费的 LA3 件（`IMP_FAN_V_PRIME_E_PRIME` / `ELMS_OF_HYPERMAP_HYP` / `W_SUBSET_SINGLETON_IMP_IDE` 等）均为已闭件，olean 与源一致（本波重新 standalone 编译 LA10 验证）。

## kit 删除面核对

- `kit.diff`：4 个 hunk，**删除 10 行 / 新增 240 行**。
- 删除面逐条：**3 条被闭件的 `sorry` 行 + 3 条 statement 末行（`:=` 改 `:= by`，纯语法）+ 4 行过时头注释**（DISCHARGES 段：原「nothing yet / sorried giants ... a later wave」改为「complete」）。
- **无** statement 文本改动、**无** helper/其它 decl 改动、**无**新 sorry、**无** sorry 搬移。
- statement 冻结：`verify.py`（词法规范化到首个 `:=`）对 17 个闭件全 `True`，`ALL_STATEMENTS_FROZEN`，`NO_SORRY_IN_CLOSED_DECLS`。
- `git apply --check kit.diff` 于 `91d9b029` 通过（`logs/apply_check.log`）。

## 预算自报

- 工具调用约 **60** 次；墙钟约 **21 分钟**（03:50:52 建目录 → 04:12 收工）。
- 自有 lean 并发 **1**（峰值 1，≤3）；未用 `lake build`、未用 `auto_gate.sh`、未用官方地图仪器；全程 standalone `nice -n 19 lake env lean`。
- 2-strike 纪律：几何核一次路线成型（通用恒等式），仅在同一轮内做过 2 处方向性小修（`eq_inv_of_mul_eq_one_*` 方向、`rw [← hface2]` 方向），无单件连续失败后硬攻。

## 风险

1. **头注释改动**：kit 含 4 行头注释更新（DISCHARGES 段），属规则允许的「过时注释」；若审阅要严格只允许 sorry 行删除，可从 `kit.diff` 第一 hunk 单独回退这 4 行（不影响任何证明）。
2. **HEAD 飞行**：本波期间 HEAD 未推进（`91d9b029` 开工=收工）。合并前建议再跑一次 `git apply --check`；若 LA10 被其它车道改动需重放 `kit.diff`。
3. **LA3 olean 一致性**：本波 standalone 编译 LA10 时使用的是 `.lake` 中 LA3 olean；若 LA3 再被改动（LA6/LA14/LA37/AzimBridge 广泛 import），建议重编 LA10 复验 axioms。
4. **Mathlib 名称依赖**（新增使用）：`Equiv.inverse2_hypermap_maps` 系 Hypermap 层；`eq_inv_of_mul_eq_one_left`、`inv_eq_of_mul_eq_one_left`、`Set.image_comp`、`Set.ncard_image_of_injective`、`card_orbit_le`、`ENF_IMAGE_ITSELF`、`DIH2K_FACE_SIMPLIZED`、`CARD_GT1_EE_OF_HYP_E_PRIME_EQ`。Mathlib 升级需重验。
5. **linter warning 保留**：`CARD_GT1_EE_OF_HYP_E_PRIME_EQ` 的 `h2`/`hcard` 未用（statement 冻结，不改）；不影响 exit 0。
6. **LA6 `_p2 ↔ _p3` 桥仍缺**：LA10 清零不自动解锁 LA6；需 LA2 车道补 `_p2` 双子或建桥（w2 记录，本波未动）。

## 产物清单

```
~/c17_backup/lane_snapshots/la10-w3/
├── DELIVERY.md
├── Evidence.md
├── kit.diff                    # a/lean/Kepler/Text/LocalAuto10.lean → b/…
├── Work.lean                   # 完整 patched LocalAuto10（= /tmp/la10-w3/LocalAuto10.lean）
├── LocalAuto10.base.lean       # kit base（开工 HEAD 91d9b029 版本）
├── verify.py                   # statement 冻结 + sorry 计账 + decl 完整性
└── logs/
    ├── build_final.log         # exit 0，无 sorry warning
    ├── axioms_final.log        # 6 条 #print axioms 均恰好三条
    ├── AxiomsCheck.lean        # kit + 6 条 #print axioms 的完整源
    ├── apply_check.log         # APPLY_CHECK_OK @ 91d9b029
    └── verify.log              # ALL_STATEMENTS_FROZEN / NO_SORRY_IN_CLOSED_DECLS
```
