# g482kit-w1 交付 — LocalAuto21 Section A 两件 kit（simplex_unique / mk_simplex_uniq）

- 车道：`g482kit-w1`；主仓 HEAD `fb89790e462b67736cc272feb729a85ef0db0a20`；
  工作区 `/tmp/g482kit-w1/`；交付 `$S=~/c17_backup/lane_snapshots/g482kit-w1/`
- 目标：`lean/Kepler/Text/LocalAuto21.lean` HEAD:199 `simplex_unique_p21`、
  HEAD:218 `mk_simplex_uniq_p21`（HOL `CUXVZOZ.hl:113` / `:232`）
- **一句话结论：两件全闭，零新数学。** 所需的真证早已在 `lean/Kepler/Text/LocalAuto21Kit.lean`
  （落库 `09b60f09`）——`simplex_unique_w2`(:259) / `mk_simplex_uniq_w2`(:564) 与两件
  **陈述逐字相同**，且 `LocalAuto21.lean:103` 已经 import 该模块。本波只把两个 `sorry`
  换成一行 `exact`，整文件岛编 RC=0/0 error，sorry 警告 19→17（恰少 2，无其它警告），
  两件 `#print axioms` = `[propext, Classical.choice, Quot.sound]`。

## 0. 为什么是「换证明体」而不是重证

`LocalAuto21Kit.lean` 文件头自述其存在意义就是这个：

> `at integration LocalAuto21 will import THIS module (one-way edge, no cycle) and its
> simplex_unique_p21 / mk_simplex_uniq_p21 stubs close by one-line exact to the theorems below.`

核对：两件签名与 kit 件**逐字一致**（binder 名、类型、`reEqvl`/`Coplanar` 形状全同），
且 kit 两件探针为**标准三零 sorryAx**（`Evidence.md` §2）。因此不存在需要新写的
basis-expansion；HOL 的 `NONCOPLANAR_3_BASIS` / `NORM_ADD_PYTHAGOREAN` / `homog_2x2`
论证在 kit 里已经完成。

## 1. 交付物

| 文件 | 说明 |
|---|---|
| `$S/patch.diff` | 改 `lean/Kepler/Text/LocalAuto21.lean`，1 file changed, **9 insertions(+), 12 deletions(-)**，对 HEAD `git apply --check` **RC=0 PASS** |
| `$S/LocalAuto21.patched.lean` | 改后文件全文（便于复核；与 patch blob `04e6b915…` 一致） |
| `$S/Evidence.md` | 探针/岛编/删除面对账的命令与原文 |
| `$S/logs/` | `baseline.out`（RC=0/19 warn）、`after_final.out`（RC=0/17 warn）、`probe_kit_axioms.out`、`probe_axioms3.out`（9 件探针）、失败样本 `probe_axioms.out`/`probe_axioms2.out` |

## 2. 两处改动（正文）

```lean
theorem simplex_unique_p21 ... : v3 = v3' := by
  -- PROVED: HOL `NONCOPLANAR_3_BASIS` basis-expansion ported verbatim (same
  -- statement) in `LocalAuto21Kit.simplex_unique_w2`.
  exact simplex_unique_w2 v0 v1 v2 v3 v3' hnc d0 d1 d2 hre
```

```lean
theorem mk_simplex_uniq_p21 ... = v3 := by
  -- PROVED: HOL proof ported verbatim (same statement) in
  -- `LocalAuto21Kit.mk_simplex_uniq_w2` (the `coplanar_delta_y` step is
  -- replaced there by the `Coplanar` hypothesis).
  exact mk_simplex_uniq_w2 v0 v1 v2 v3 hnc hpos
```

外加 FILE MAP 三行状态（`(sorry)` → `(proved)`，纯注释）。**陈述、`NEEDS` 之外的一切
未动；同文件其它 17 个 `sorry` 件一行未碰。**

## 3. 验收点自查

| 验收点 | 结果 | 证据 |
|---|---|---|
| 整文件岛编 RC=0 / 0 error | ✅ RC=0, error=0（12.04s user / 6.71s wall） | `Evidence.md` §4 |
| sorry 警告恰少 2、无新增警告 | ✅ 19 → 17；两轮 warning 总数分别 = 19 / 17（全为 sorry 警告） | §3/§4 |
| 警告谱逐项对账 | ✅ 基线去 `{199,218}` 后逐项 −3（patch 净删 3 行）与改后 17 行号**完全一致** | §4 |
| 两件 `#print axioms` = 标准三 | ✅ 均 `[propext, Classical.choice, Quot.sound]` | §5 |
| g482 已绿四件不回归 | ✅ `deform_simplex_decrease_edge23_p21` / `deformation_BBs_p21` / `deformation_BBs_ALT_p21` / `tau3_azim_p21` 仍标准三；Section A 邻居 `PQCSXWG1_SYM_p21` / `homog_2x2_p21` / `re_eqvl_pos_pos_p21` 亦标准三 | §5 |
| 删除面 | ✅ `-` 面 12 行 = **2 行 `sorry`** + 8 行注释 + 2 行 FILE MAP；零声明删除（两件签名在所有 hunk 中均为上下文行） | §6 |
| `git apply --check` | ✅ RC=0 | §6 |
| 主仓 tracked 零改动 | ✅ 本车道未写主仓任何路径；pool olean 探针后恢复原 md5。收尾时工作树里的 3 份 `docs/` 改动是**编排者并发记账**（基线 V→W），非本车道 | §7 |
| 预算 | 约 20 次调用 / <0.5h（远低于 120 / 3h） | — |

## 4. 给下一波（#4 `deform_simplex_684_pent_p21`）的接口

- `LocalAuto21.mk_simplex_uniq_p21` 现在可直接当**真定理**调用（标准三）。
  HOL 侧 `mk_simplex_uniq` 的全部消费点（`CUXVZOZ.hl:447`；`:663`、`:768`；`:1181`；`:1557`）
  落在 `deform_simplex_decrease_edge23`(322-507) / `deform_simplex_684_pent`(533-804)
  / `deform_planar`(1030-1372) / `deform_planar_second_version`(1413-1761) 四个证明体内；
  其中 `deform_simplex_684_pent` **正是两次调用**（:663、:768），下一波不再需要绕开。
- 同时可用的还有 `simplex_unique_p21`（HOL `simplex_unique` 的唯一消费点是
  `mk_simplex_uniq` 自己的证明体 `CUXVZOZ.hl:241`）。若 #4 的 HOL 证明走
  `mk_simplex_uniq → simplex_unique` 的组合，两件都已在池里干净。
- 观察（供登记，本波不动）：kit 的 `mk_simplex_uniq_w2` 并没有落 `Oxlzlez.coplanar_delta_y`
  （`delta_y > 0` 的非共面判据），而是直接用 `¬ Coplanar` 假设 + `PQCSXWG1` 的
  定向三积；也就是说 `delta_y` 判据这一侧的 `atn2` 分裂**对该件不构成阻塞**。
  原 `mk_simplex_uniq_p21` 的 NEEDS 注释（「coplanar delta_y criterion is not on this
  side of the atn2 split」）判断过强，已随证明体替换为准确表述。

## 5. 未做 / 边界

- 未碰 `PQCSXWG1_SYM_p21`（仍 sorry）、`deform_*`、`general_482_deformation_p21`
  等 17 件（本波范围外）。
- 未改陈述、未发 SF、未动 DEF-FIX。
- 未跑 `auto_gate.sh` / `lake build` / 地图仪器；未 apply、未 commit。
