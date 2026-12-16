# DELIVERY — la7gen-w1：`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE` 真证

- 车道：`la7gen-w1`
- 日期：2026-11-12
- 基准 HEAD：`1e7ee4212199d3597a74799e3ba878e46c3e6371`（开道时 `git log -1`，2026-11-12 06:03:31 +0800）
- 交付时 HEAD：`75ed6d07`（2026-11-12 06:32:18 +0800，另一车道落库）。`75ed6d07` 未触
  `LocalAuto7.lean`（新 HEAD 上该文件 md5 仍 = `e2ce9f1f…`，与本道基线一致）；
  `git apply --check -p1` 已在 **两个 HEAD 上分别验证 RC=0**。
- 目标件：`lean/Kepler/Text/LocalAuto7.lean:958` `Kepler.Text.GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`
- 状态：**DONE**（可落库）

## 1. 结论

`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE` 的 `:= sorry` 已换成真证：

```
#print axioms Kepler.Text.GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE
  = [propext, Classical.choice, Quot.sound]
```

基线同一命令（HEAD 的 olean）为 `[propext, sorryAx, Classical.choice, Quot.sound]`。
整文件岛编 RC=0 / 0 error；`declaration uses sorry` 2 → 1（恰少 1，剩余那条是
`WSEWPCH`，不在本件范围）。

## 2. 改动摘要

只改一个文件：`lean/Kepler/Text/LocalAuto7.lean`（+265 / −1）。

修法（采信 tfitskcv1-w1 2026-11-12 判词）：W12A（`LocalAuto7W12A.lean`，落库
`96f67663`）的 `p12a_straight_aff_ge` 与本件陈述逐字相同，但 W12A 正向 import
`LocalAuto7`，不能反向 import。故把证明体与其私有 kit **复制进 LA7**：

| 复制件（W12A 行号） | LA7 新位置 | 可见性 |
|---|---|---|
| `p12a_affsign_single`（24-43） | 957-1172 块内 | `private` |
| `p12a_smul_mem_affLt`（46-50） | 同上 | `private`（源为 public） |
| `p12a_affLt_coeffs`（53-71） | 同上 | `private`（源为 public） |
| `p12a_affLt_of_coeffs`（73-98） | 同上 | `private`（源为 public） |
| `p12a_azim_pi_alt`（104-210） | 同上 | `private`（源为 public） |
| `p12a_ne_zero_of_ncol`（215-230） | 同上 | `private` |

证明体（W12A 242-290，49 行）直接内联进本件（仅把源引理绑定名
`hnc1/hnc2/haz` 改成本件既有签名名 `h1/h2/hπ`，陈述未动）。W12A 的 public
`p12a_*` 名在 LA7 一律以 `private` 影子重声明，私有名按模块 hash 变形，两边同名
不冲突；已实测 W12A 在打补丁后的 LA7 上重编 RC=0（见 Evidence §E7）。

行区间（新文件）：
- 957-1172：216 行 kit 块（含 provenance 注释与 W12A 原 docstring）
- 1173：本件原 docstring（**逐字未动**）
- 1174-1178：本件原签名（**逐字未动**）
- 1179-1227：49 行证明体，替换原 963 行的 `sorry`

## 3. 依赖清单与信任检查（AGENTS §2）

复制件消费、但**不在复制块内**的引理，逐个确认（全部命中 LA7 import 闭包，且
被目标的 `#print axioms` 传递覆盖 —— 目标只报标准三，故整条锥无 `sorryAx`）：

| 引理 | 位置 | 可达路径 | 信任 |
|---|---|---|---|
| `AFF_GE_1_2_0_p17` | `LocalAuto17.lean:1305` | LA7 `import LocalAuto37` → `LocalAuto37` `import LocalAuto17` | 标准三（锥内） |
| `collinear3_of_eq` / `collinear_pair` | `Kepler/Geom/Azim.lean` | LA7 `import Kepler.Geom.Aff` 闭包 | 标准三（锥内） |
| `exists_on3_eq_smul` / `azim_master` / `azim_frame_spec` / `zOf*` / `azim_self` / `azim_nonneg` / `azim_lt_two_pi` | `Kepler/Geom/Azim.lean` / `AzimLemmas.lean` | 同上 | 标准三（锥内） |
| Mathlib（`Complex.exp` 等、`field_simp`/`nlinarith`/`interval_cases`） | `.lake` packages | LA7 `import Mathlib` | 标准三 |

无 BLOCKED 项：不存在带 `sorryAx` 的依赖（否则目标的 axioms 里会出现
`sorryAx`；实测没有）。未新增任何 `axiom` / `sorry` / `admit` /
`native_decide`（见 Evidence §E8）。

## 4. 验证记录（本车道自做）

| 项 | 命令 | 结果 |
|---|---|---|
| 基线岛编 | `lake env lean <HEAD 副本>` | RC=0，2 × `declaration uses sorry`（958:8、7412:8），240 warning 行 |
| 打补丁岛编 | `lean -R /tmp/la7gen-w1/new -o .../LocalAuto7.olean <副本>` | RC=0，**0 error**，1 × `declaration uses sorry`（7676:8 = `WSEWPCH`），348 warning 行 |
| 警告类型 | 直方图 A/B | **类型集合完全相同**；仅 `simp argument is unused` 10→22、`push_neg deprecated` 8→10、`declaration uses sorry` 2→1；新增警告全部落在插入块内（976/980/987/1038/1118/1128/1129/1140/1145），系 W12A 证明体逐字继承 |
| 目标 axioms | `#print axioms`（补丁 olean） | `[propext, Classical.choice, Quot.sound]` |
| 目标 axioms 基线 | 同上（HEAD olean） | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| 回归探针 | 8 个已绿件 A/B | 全部两态相同（均标准三），列表见 Evidence §E4 |
| 未动件 | `WSEWPCH` | 两态均含 `sorryAx`（本车道未触碰） |
| 陈述一致性 | `#print` 类型对比 LA7 vs W12A | 除 explicit/implicit 绑定形式（本件原签名 `(u v w : V3)`，不改）外逐字相同 |
| 下游共存 | W12A 在补丁 LA7 上重编 | RC=0；其 public `p12a_*` 仍标准三（6 件探针） |
| patch 可应用 | `git apply --check -p1 patch.diff`（repo 根） | **RC=0**；`--stat`：1 file，+265/−1 |
| olean 自证 | md5 | 补丁 olean `60f51fa48ea616f0503f6617268e5e4f`（8,082,880 B）；补丁源码 `28cb24b96213f4584c69655997262af2`；HEAD 源码 `e2ce9f1f2f8073af4584f2b83e1e0e82` |

## 5. 删除面 / 新增面

- 删除面：**恰一行** `  sorry`（原 963 行）。零声明删除、零 docstring 删除。
- 新增面：216 行 kit（6 个 `private` 声明 + provenance/原 docstring）+ 49 行证明体。
- 未改本件陈述/签名/docstring（patch 里这三段是 context 行）。

## 6. 给编排者

```bash
cd ~/repos/kepler-conjecture-lean4
git apply --check -p1 ~/c17_backup/lane_snapshots/la7gen-w1/patch.diff   # 已验证 RC=0
git apply -p1 ~/c17_backup/lane_snapshots/la7gen-w1/patch.diff
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto7.lean GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE
```

闸前自查（按 `auto_gate.sh` 规则 2/3 人工过一遍）：
- 规则 2：唯一删除行 `  sorry` 命中纯 sorry 豁免；`hard` 为空。
- 规则 3：sorry 净 **−1**（2→1），`admit`/`native_decide` 新增 0。
- 规则 4/5 由编排者跑（本车道按 AGENTS §3 不跑 `lake build`）。

**闸前提醒**：交付时仓库有一处**非本车道**的脏文件
`docs/e2e-reachability-map.tsv`（地图仪器产物，另一道/编排者所有；本车道在
`lean/` 下零改动）。`auto_gate.sh` 规则 1 会把它当 "tracked changes outside
lane" —— 请先处理该文件（commit/revert）或把它加进 `LANE_FILES` 再跑闸。

## 7. 备注 / 下游

- 本件即 `TFITSKC_p27`（锥内直源）的 LA7 缺口；本件绿后，其 13 行路线 demo
  （`~/c17_backup/lane_snapshots/la27wire-w1/demo/`，NOT FOR LANDING）可解封。
- 磁盘：只用 /tmp 单文件副本 + olean（8 MB）+ 仓库 `.lake` 只读 + 符号链接树；
  未做全量 shadow，未写仓库 `.lake`。
- 主仓 tracked 零改动（交付时 `git status --porcelain` 为空；见 Evidence §E9）。
