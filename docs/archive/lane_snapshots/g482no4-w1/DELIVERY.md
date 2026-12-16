# DELIVERY — g482no4-w1: `deform_simplex_684_pent_p21` 真证替换

- 日期: 2026-11-12
- 车道: `g482no4-w1`（工作区 `/tmp/g482no4-w1/`，主仓 tracked 零改动）
- 交付: `patch.diff`（相对当前 HEAD `a2401513`）+ 本文件 + `Evidence.md` + `logs/`

## 0. 结论

`lean/Kepler/Text/LocalAuto21.lean` 的 `deform_simplex_684_pent_p21`
（HOL `CUXVZOZ.hl:533`，270 行）已由 `sorry` 换成真证：HOL 证明逐步移植，
无新公理、无 `native_decide`、陈述逐字未动、只改本件证明体。

| 验收点 | 结果 |
|---|---|
| 整文件岛编 | RC=0，0 error（`logs/patched-newhead-a2401513.log`） |
| `declaration uses sorry` | **13**（当前 HEAD `a2401513` 基线 **14**，恰 −1） |
| 任务书基线 `38d64102` 复验 | 17 → **16**（恰 −1，`logs/patched-oldhead-38d64102.log`） |
| 其它警告类型 | 无；两个基线的 warning 全部是 `declaration uses \`sorry\`` |
| 探针 `#print axioms Kepler.Text.deform_simplex_684_pent_p21` | `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`） |
| kit / 相邻件回归 | `mk_simplex_uniq_p21`、`simplex_unique_p21`、`deformation_BBs_p21`、`PQCSXWG1_SYM_p21`、`deform_simplex_decrease_edge23_p21`、`deform_684_pent_exists_p21`、#1–#3（`mk_planar_unique_p21`/`mk_planar2_continuous_p21`/`collinear_expand_p21`）全部 = 标准三 |
| `git apply --check` | PASS（对 `a2401513`；`logs/apply_check.log`） |
| 删除面 | 恰 4 行（3 行 `DISCHARGES`/`NEEDS` 注释 + 1 行 `sorry`），零声明删除 |

## 1. HEAD 漂移与重基说明

任务书基线为 `38d64102`（LA21 Section A 两件 kit 落库）。工作期间编排者于
2026-11-12 02:41 落了 `66e70eb4`（LA21 general_482 战役 #1–#3 真证替换），
随后是 docs 提交；当前 HEAD 为 **`a2401513`**。

处理：先在 `38d64102` 上完成证明并通过全部验收（17→16、探针、patch）；
发现漂移后把**同一个证明块原样拼接**到 `a2401513` 的 `LocalAuto21.lean`。
两版的目标区域（语句 + `DISCHARGES`/`NEEDS` 注释 + `sorry`）逐字一致；
拼接后完整重跑了岛编与探针（14→13）。两套基线的日志都保留在 `logs/`。

`patch.diff` 只对 **当前 HEAD `a2401513`** 有效。

## 2. 改动面

```
lean/Kepler/Text/LocalAuto21.lean | 357 ++++++++++++++++++++++++++++++++++++++++--------
1 file changed, 353 insertions(+), 4 deletions(-)
1 hunk: @@ -650,10 +650,359 @@
```

删除面（patch 中全部 `-` 行，恰为本件的注释 + `sorry`）：

```
-  -- DISCHARGES: HOL `deform_simplex_684_pent` (270 lines): two stacked
-  -- `mk_simplex1` decreases plus coplanarity/continuity management.
-  -- NEEDS: same PQCSXWG/NONPLANAR_OPEN kit as the edge23 giant.
-  sorry
```

无其它 hunk、零声明删除。补丁在临时副本上 apply 后与车道文件 **byte-identical**
（`cmp` 通过）。

## 3. 验证命令（摘录）

```sh
# 岛编（基线 / 补丁后同一手法；cwd = 各自 lane root）
cd <lean 主仓>/lean
lake env bash -c 'cd <root> && exec nice -n 19 lean -o <root>/Kepler/Text/LocalAuto21.olean Kepler/Text/LocalAuto21.lean'

# 探针：在补丁文件的副本尾部追加 #print axioms 后同一手法编译
# apply 检查
cd <主仓> && git apply --check ~/c17_backup/lane_snapshots/g482no4-w1/patch.diff
```

oleans：

| 构建 | md5 |
|---|---|
| `a2401513` 基线（= 编排者 `66e70eb4` 验收池） | `94446e5daba1db5e2c9efb70761a6396` |
| 本件补丁后 | `006e7bb9288abd800c7d6f30ddba9de7` |
| （`38d64102` 基线，任务书口径） | `a8290ab3b2987be01c9f6773924c8e63` |

基线 olean 与编排者验收池 md5 一致 ⇒ 岛编复现基线 byte-identical，补丁后的差异
只来自本件的证明替换。

## 4. 证明结构（HOL 移植对照）

- **f1 阶段（移动 `v2`）**：`PQCSXWG1_SYM_p21` 实例化在 `(0, v0, v3)` 上，
  `deltaX` 在 `t` 方向的取值由 `continuous_nbd_pos_p21` 在 `0` 邻域保号
  （`t = 0` 的正性经 `w2b_deltaX_pos_of_ncop` + `h1` 得到）；连续性用
  `PQCSXWG2_ATREAL_p11`；`NONPLANAR_OPEN_p14` 保证 `{0, v0, f1 v2 t, v3}`
  在 `0` 附近保持非共面。
- **f 阶段（移动 `v1`）**：`PQCSXWG1_SYM_p21` 实例化在 `(0, v0, f1 v2 t)` 上；
  `deltaX` 为常数，由 `h2` 的非共面性经 `w2b_deltaX_pos_of_ncop` 得到；
  连续性再用一次 `PQCSXWG2_ATREAL_p11`。
- **`t = 0` 定点**：两次 `mk_simplex_uniq_p21`（`f1 v2 0 = v2`、`f v1 0 = v1`）。
- **距离/范数结论**：全部由 `PQCSXWG1_SYM` 的平方等式经
  `w2b_sq_eq_of_nonneg`（两边非负）消去平方；`cross` 符号项无需使用。
- 只复用文件内既有的 private `w2b_*` kit；证明体内只有 `have`/`obtain`，
  **未新增任何 helper 声明**。证明块约 353 行（< 450 行止损线）。

## 5. 产物

| 文件 | md5 |
|---|---|
| `patch.diff` | `9d90c1d0ba217ff2007e02f4f64e7133` |
| `DELIVERY.md` | 见目录 |
| `Evidence.md` | 见目录 |
| `logs/` | 见 `Evidence.md` 清单 |

## 6. 注意 / 未做

- 未 apply 主仓、未 commit、未跑 `auto_gate.sh` / `lake build` / 地图仪器；
  主仓 `git status --porcelain` 为空。
- 未改动 FILE MAP（第 20 行仍写 `(sorry giant)`）：按"只改本件证明体"的约束
  保持最小 diff；`66e70eb4` 对 #1–#3 也未更新 FILE MAP，口径一致。
  编排者如需要可单独一趟更新。
- 未新增/删除任何声明；未触碰 #1–#3、`general_482_deformation_p21`、
  `CUXVZOZ_p21`、`CJBDXXN_p21` 及 Section C 其余 sorry giant。
