# DELIVERY — lane `la22aux-w1`

- 日期: 2026-11-12
- 车道: `la22aux-w1`（工作区 `/tmp/la22aux-w1/`；主仓 tracked 零改动；主仓现有外部车道
  dirty 的 `docs/handoff-2026-11-06.md` / `lean/Kepler/Text/LocalAuto21.lean`，未触碰）
- 开工/交付 HEAD: `4db35f92648a589881b9fe156b225b9990962e9d`
- 目标: `lean/Kepler/Text/LocalAuto22.lean` 四件真证替换
  - `xrr_simple_lower_bound_p22`（HEAD `:1289`，HOL `OCBICBY.hl:1897`）
  - `xrr_simple_upper_bound_p22`（HEAD `:1295`，HOL `OCBICBY.hl:1929`）
  - `LOCAL_FAN_AZIM_POS_p22`（HEAD `:1511`，HOL `OCBICBY.hl:2325`）
  - `dih_y_mono_p22`（HEAD `:2259`，HOL `OCBICBY.hl:3406`）

## 0. 结论

四件均 **PROVED**：`sorry` 换成真证，`#print axioms` 均为
`[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）。

| 验收点 | 结果 |
|---|---|
| 整文件岛编 | **RC=0，0 error**（`logs/patched.log`） |
| `declaration uses sorry` | **74 → 70**（恰 −4 = 闭 4 件；`logs/baseline.log` vs `logs/patched.log`） |
| 其它警告类型 | **无新增**（两侧 warning 类型直方图逐类相同；非 sorry 计数均 29，见 `Evidence.md` §3） |
| 探针四闭件 | 全部 `[propext, Classical.choice, Quot.sound]`（`logs/probe_axioms.log`） |
| 探针回归 `LEMMA_1834976363_p22` / `LEMMA_4828966562_p22` | 两 olean 上均标准三，**不回归**（`logs/probe_axioms_baseline.log` 对照） |
| 未动 sorry 件 | `NUM1_GENERIC_p22` / 两个 taum test / `LEMMA_6843920790_p22` / `xrr_decreasing_p22` / `vv_inj_lemma_p22` / `INTERIOR_ANGLE1_AZIM_p22` / `azim_in_fan_azim_p22` 仍含 `sorryAx`（未触碰） |
| 删除面 | **恰 4 行 `-  sorry`**；零声明删除、零注释删除、零其它 `-` 行 |
| 四件 docstring/签名/陈述 | **逐字未动**（机器对表 `logs/statement_check.log`；只按任务许可补了 `-- PROVED …` 注释） |
| `git apply --check patch.diff` | **PASS**（HEAD `4db35f92`） |
| patch 复现 | `patch -p1` 打到 `git show HEAD:` 副本后与车道文件 **byte-identical**（`cmp`） |
| 新增 import | **无** |

## 1. 证明路线（HOL → Lean）

### 1.1 `xrr_simple_lower_bound_p22` / `xrr_simple_upper_bound_p22`

与 HOL 完全同构：用 `xrr_decreasing` 把 `y1`/`y2` 推到盒端点
（下端 `2*h0`，上端 `2`），再用已证 `xrr_increasing_p22` 把 `y6` 推到
`y6inf`/`y6sup`，最后端点求值 `xrr (2*h0) (2*h0) y6inf = (y6inf/h0)^2`、
`xrr 2 2 y6sup = y6sup^2`（`field_simp; ring`）。

`xrr_decreasing`/`xrr_simple_lower`/`xrr_simple_upper` 的私有证明在
`La22TaumMonoKit`（`la22mono-w1`，HEAD `:2767` 起）里已存在，但 Lean
声明顺序要求先声明后使用，故在四件之前新增 `section La22XrrSimpleKit`
（HEAD `:1282`）放三份**同体早拷贝** `la22aux_xrr_*`；`La22TaumMonoKit`
里的原 `la22_xrr_*` 一字未动（仍供 `LEMMA_4828966562_p22` 消费）。

### 1.2 `dih_y_mono_p22`

HOL 原证 = `Tame_inequalities.DIH_X_MONO_LT_4`（`delta_x4 ≤ 0` 退化支用
`delta_diff4`）+ `dih_x` 展开。Lean 侧采用 `PackingAuto25` 已证的
`p25w_dihXf_mono_x4`/`p25w_dihY_mono_y4` kit（HOL 同一数学内容；两者在那里
是 `private`，无法跨模块引用），在 `section La22DihYMonokit`
（HEAD `:2379`）复制为 `la22dy_*` 十件之七：

- `la22dy_atn2_eq_arctan`：右半平面 `atn2 A B = arctan (B/A)`；
- `la22dy_delta_inv` / `la22dy_dX4_sub` / `la22dy_dX_mid`：`deltaX` 的
  判别式不变量、`deltaX4` 仿射性、中点恒等式（纯 `ring`）；
- `la22dy_ratio_le`：`-P/√(4 x1 Δ)` 沿第 4 槽的比值单调（判别式消平方）；
- `la22dy_dihXf_mono_x4`：`dihXf` 沿第 4 槽单调（含 `Δ' = 0` 退化支）；
- `la22dy_dihY_mono_y4`：平方长度代入，即 HOL `dih_y_mono`。

`dih_y_mono_p22` 本体一行：`exact la22dy_dihY_mono_y4 hy1 hy4.le hle hd hd'`。
无微积分、无 `native_decide`、无新 import。

### 1.3 `LOCAL_FAN_AZIM_POS_p22`

HOL 链：`azim_in_fan_azim` + `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM` +
`vv_rho_node1` + `vv_inj_lemma` + `INTERIOR_ANGLE1_POS`。
Lean 侧走与已证 `RRCWNS_WEAK_p22` 相同的定义展开路线（不消费本文件的
sorried `azim_in_fan_azim_p22` / `vv_inj_lemma_p22`）：

1. `ConvexLocalFan → LocalFan → localFan_p3 → localFan_p2`
   （`localFanEquiv_p35`、`localFan_p2.of_localFan_p3`）；
2. `rhoNode1 FF (vv i) = vv (i+1)`：`DETER_RHO_NODE`（LA5）；
3. `ivsRhoNode1 FF (vv i) = vv (i + (s.k-1))`：`PRE_IVS_RHO_NODE1_DETE`
   （LA5），前驱 dart 由 `Periodic vv s.k`（`h2.2.1`）给出；
4. `interiorAngle1 0 FF (vv i) = azim 0 (vv i) (vv (i+1)) (vv (i+(s.k-1)))`
   为 `rfl` 展开 + 两条改写；
5. `INTERIOR_ANGLE1_POS`（LA5，已证）给正性。

`s.k ≥ 3` 由 `isScsV39 s` 第二字段取得（陈述里没有 `3 < s.k`，不能靠它）。

## 2. 改动面

```
lean/Kepler/Text/LocalAuto22.lean | 344 +++++++++++++++++++++++++++++++++++++-
1 file changed, 340 insertions(+), 4 deletions(-)
```

- 4 个 hunk，**无新 import、无新公开声明、无声明删除**。
- 新增 10 条 `private theorem`：
  - `La22XrrSimpleKit`：`la22aux_xrr_decreasing`、`la22aux_xrr_simple_lower`、
    `la22aux_xrr_simple_upper`；
  - `La22DihYMonokit`：`la22dy_atn2_eq_arctan`、`la22dy_delta_inv`、
    `la22dy_dX4_sub`、`la22dy_dX_mid`、`la22dy_ratio_le`、
    `la22dy_dihXf_mono_x4`、`la22dy_dihY_mono_y4`。
- 删除面恰 4 行 `  sorry`（四个目标各一行）。三处 `:=` 风格保持
  `:= by`，因此签名行不动。
- 陈述/docstring 逐字不动；仅新增 `-- PROVED 2026-11-12 (lane la22aux-w1) …`
  注释（任务许可）。

## 3. 验证手法（新 olean 纪律）

`.lake` hardlink shadow（主仓 `.lake` 未写入）：

```sh
cp -al lean/.lake/build/lib/lean /tmp/la22aux-w1/lib
rm -f /tmp/la22aux-w1/lib/Kepler/Text/LocalAuto22.{olean,ilean,olean.hash,ilean.hash,trace}
cd lean && LP="$(lake env printenv LEAN_PATH)"
LEAN_PATH="/tmp/la22aux-w1/lib:$LP" \
  nice -n 19 lean -R /tmp/la22aux-w1/shadow \
  -o /tmp/la22aux-w1/lib/Kepler/Text/LocalAuto22.olean \
  /tmp/la22aux-w1/shadow/Kepler/Text/LocalAuto22.lean
```

- 基线 / 补丁后同一 shadow 根、同一 LEAN_PATH 前缀；基线 olean 另存
  `/tmp/la22aux-w1/baseline_LA22.olean`（md5 `07fe9f82…`）供对照探针。
- 探针 `#print axioms` 读的是新 olean（四件由 `sorryAx` 变标准三即为自证）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；只 `nice -n 19 lean` 单文件，
  并发 ≤2（本车道 1 + 外部车道 1）。

## 4. 给编排者的注意点

1. 四件本身零 `sorryAx`；`LEMMA_1834976363_p22`/`LEMMA_4828966562_p22`
   不回归。`NUM1_GENERIC_p22`、两个 taum test、`LEMMA_6843920790_p22`
   仍 `sorryAx`（任务禁改，未动）。
2. `LOCAL_FAN_AZIM_POS_p22` 现在可被 `INTERIOR_ANGLE1_AZIM_p22` 等下游
   直接使用；它不依赖同文件任何 sorry 件。
3. 新增 10 条 helper 均为 `private theorem`（沿用本文件私有 kit 先例）。
   若编排者要求"零新增 helper 声明"的严格口径，需要另行裁决；本次四件
   无法在不新增 helper 的前提下避开声明顺序/sorried 依赖。
4. `La22XrrSimpleKit` 与 `La22TaumMonoKit` 存在三份同体 `xrr` helper
   （早拷贝 + 原 kit 拷贝）；这是为保持删除面恰 4 行 `sorry` 而做的取舍。
   若编排者更愿意接受"搬移"型 diff，可后续合并去重。
5. 主仓当前 dirty 的 `docs/handoff-2026-11-06.md` / `LocalAuto21.lean`
   属外部车道，本 lane 未触碰；`patch.diff` 只含 `LocalAuto22.lean`。

## 5. 预算

工具调用 ~55 / 120；墙钟 ~1h25m / 3h；新增代码 340 行（两个 kit 区块 +
四件本体/注释）。单件均 < 450 行。

## 6. 产物

```
~/c17_backup/lane_snapshots/la22aux-w1/
  patch.diff                        (md5 034cce2ec70ba0378bbe9c14c09b1192, 397 行, +340/−4)
  DELIVERY.md
  Evidence.md
  logs/baseline.log                 (RC=0, 74 sorry, 103 warn)
  logs/patched.log                  (RC=0, 70 sorry, 99 warn)
  logs/probe_axioms.log             (patched olean)
  logs/probe_axioms_baseline.log    (baseline olean 对照)
  logs/statement_check.log          (docstring/签名逐字 + 删除面 + helper 名单)
  logs/ProbeAxioms.lean             (探针源)
  logs/kit_section_source.lean      (dihY kit 源文本)
```
