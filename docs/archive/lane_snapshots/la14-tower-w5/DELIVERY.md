# DELIVERY — lane `la14-tower-w5`（LA14 塔波 5：V3Coe 工具收口四连续性目标）

- 基线 HEAD：`4c5a19a8d3c3b66e9b479537f7bde036a7cc5c0c`（V3Coe 工具层落库提交）
- 工作区 `/tmp/la14-tower-w5/`；主仓 **tracked 零改动**（`git status --porcelain` 空）。
- 全程 standalone `lean`（禁 `lake build` / `auto_gate.sh` / 官方地图）；`nice -n 19`；
  自有 lean 并发 = 1。LEAN_PATH 取自 `lake env printenv LEAN_PATH`（含 Mathlib 缓存 +
  `V3Coe.olean` 构建产物）。
- 交付物落 `~/c17_backup/lane_snapshots/la14-tower-w5/`。

## 0. 一句话结论

**四目标全闭（own-sorry 33 → 29）**：工具车道遗留的 5 条草稿算术债按 Evidence §5 逐条修清
（`935→…→0` 错，3 目标闭合），**第 4 目标 `azim_cycle_neg_p14`（kit 无草稿）本波从零建成**
（轴反向 `w5cA5_azim_axis_neg` + 三点角加法 `w5cA5_sum3_azim` + 无 `cyclicSet` 版
`w5cA5_identify` 三件私有理论）；四目标 `#print axioms` 均恰标准三
`[propext, Classical.choice, Quot.sound]`；kit = 纯插入 +904/−4（−4 仅四目标的原
`sorry` 行），`git apply --check` 对收工 HEAD **PASS**。

## 1. 交付物

`$S=~/c17_backup/lane_snapshots/la14-tower-w5/`

| 件 | 说明 |
|---|---|
| `kit-w5.diff` | kit 正本（对 `lean/Kepler/Text/LocalAuto14.lean`；+904/−4；7 hunk：import ×1、w5cA3 私助件块 ×1、三目标证明体 ×3、w5cA5 私助件块+第 4 目标证明体 ×2） |
| `Work.lean` | = HEAD + kit（standalone RC=0 / 0 error / 29 sorry） |
| `Head.lean` | HEAD 原文快照（对照用） |
| `DELIVERY.md` / `Evidence.md` | 本件 / 证据档 |
| `logs/` | r0 基线（5 错）+ r1..r7 逐轮整文件编译 + 公理探针（r3/r6/r7）+ h1..h5 私助件探针 |
| `kit.sha256` | kit/Work 的 sha256 |

- `kit-w5.diff` sha256：`a1ac6e8bf7123fa1a614d1f4830d9a163c7b9d82e9eaa41153a4091ee82a42ab`
- `Work.lean` sha256：`70f2f23ccfb1c7096672e52d287a8a11c9d75fdc647d0f63dc2aecaac524e0d9`

## 2. 四目标逐件状态（四件全闭）

| # | 目标（HEAD 行号 / Work 行号） | 状态 | 根因/说明 |
|---|---|---|---|
| 1 | `azim_0_as_closed_p14`（HEAD:1501 / Work:1844） | **闭** | 草稿体 + 5 条算术债修清（见 §5）；`#print axioms` 标准三 |
| 2 | `azim_pos_open_p14`（HEAD:1518 / Work:2024） | **闭** | 草稿体（其 5 错收敛后即绿，未再动） |
| 3 | `azim_real_continuous_on_p14`（HEAD:1539 / Work:2060） | **闭** | 草稿体（同上） |
| 4 | `azim_cycle_neg_p14`（HEAD:2111 / Work:2923） | **闭（本波从零建成）** | kit 无草稿（w3/w4 只留路线注记）；本波新证：轴反向 `azim 0 (-e) x u = azim 0 e u x` + 三点角加法（`azim_sum_core`/`sum3` 私孪生）+ `IDENTIFY_AZIM_CYCLE_SIMPLE` 的无 `cyclicSet` 版；同射线退化支由 h4 推出 `cycle(w)` 的 `azim = 0` 再与 h4 矛盾（见 Evidence §4） |

- own-sorry：HEAD 33 → **29**（=`grep -cE "^ *sorry *$"`；四目标体内零 sorry，未搬移任何 sorry）。
- 四目标陈述行逐字冻结（4 行签名/结论哈希逐件相同；diff 中均为 context，不在 ± 行）。
- 唯一未动的既有文字：`azim_cycle_neg` 上方 docstring 仍写 "NEEDS: azimuth-cycle negation
  theory ..."（属既有注释；按「零删除」保留，实际由 `w5cA5_*` 私助件兑现，路线即该注记
  所述 sum2/azim_compl 路线）。

## 3. 公理面原文（`logs/r7_axioms_final.log`）

```
'Kepler.Text.azim_0_as_closed_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.azim_pos_open_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.azim_real_continuous_on_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.azim_cycle_neg_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`axioms_final.lean` = Work.lean + 四行 `#print axioms`；RC=0 / 0 error。）

## 4. 工具（V3Coe）接入点清单

`Work.lean` 行号：

| 行 | 接入 |
|---|---|
| 61 | `import Kepler.Text.V3Coe` |
| 68 | `open Kepler.Text.V3Coe` |
| 1642 | `simp only [v3coe, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, o11, o12, o21, o22, mul_one, mul_zero, zero_mul, zero_add]`（`hAB`：inner→Pi-dot 展开） |
| 1677 | `canonicalize`（`w5cA3_azim_cos_sin` 第 1 合取支：`rw [hp,hq,hpn,hqn,hcos]` 后由它收口） |
| 1678 | `canonicalGoal`（第 2 合取支：`hsin/hss` 双步枪前，工具车道"关键解锁"） |
| 1680 | `canonicalize`（第 2 合取支尾部归一 + `ring`） |
| 1808 / 1898 / 1907 | `simpa only [v3coe] using (w5cA2_coplanar_triple).mp hcop`（×3：`w5cA3_azim_0_or_pi` 1 处 + `azim_0_as_closed` 反方向 2 处） |
| 1872 / 1875 / 1878 / 1978 / 1982 / 1986 / 1993 / 2001 | `simp only [v3coe, …]`（×8；`hBAC`/`hv3d4`/`hv2d3`/`hv3d4`/`hv2d4`/`hp0`/`hid` 等） |

合计：`canonicalGoal` ×1、`canonicalize` ×2、`simpa only [v3coe] using …` ×3、
`simp only [v3coe, …]` ×9。

与工具车道配方的一处**有意偏离**：`w5cA3_azim_cos_sin` 第 1 合取支**不**放
`canonicalGoal`——它会把目标里的 `p ⬝ᵥ q`（经 `.ofLp` 投影）压成 Pi 层形，反而使
`rw [hp, hq]` 失配（工具车道 r2-r4 的同一病灶，Evidence §5-4）。改为把该合取的
*陈述*用 `inner ℝ p q`（V3 层、无 coe 争用）表述，`rw [hp,hq]` 稳定命中；对唯一消费者
`w5cA3_continuousAt_azim` 的 `hident` 补一行 `rw [← inner_eq_dot]` 过桥。

## 5. 陷阱档复用记录（工具车道 Evidence §5 → 本波）

| 工具车道余 5 错 | 本波落点 | 修法 |
|---|---|---|
| `1633` hcos 三角收尾（缺 sin²+cos²） | `w5cA3_azim_cos_sin` `hA'` | `ring` → `nlinarith [Real.sin_sq_add_cos_sq psi, Real.sin_sq_add_cos_sq (psi + theta)]`；并把 `hcos` 收尾改为 `rw [hcs]; linarith [h1]`（h1 已含 inner 项） |
| `1676` refine_1 `⬝ᵥ` 双实例路径 | `w5cA3_azim_cos_sin` 第 1 合取 | 合取陈述改 `inner ℝ p q`；支内 `rw [hp,hq,hpn,hqn,hcos]; canonicalize`；消费者 `hident` 补 `rw [← inner_eq_dot]; exact hc` |
| `1836` `↑n*π` 乘法原子 linarith | `w5cA3_azim_0_or_pi` n>0 支 | `lt_of_mul_lt_mul_right h1x (le_of_lt hpi)` 得 `↑n < 2`，`exact_mod_cast (show (n:ℤ) ≤ 1 from by … omega)` |
| `1933` 同上 | `azim_0_as_closed` 反方向 n>0 支 | 同上（第二处） |
| `1991` hid 除法收尾 | `azim_0_as_closed` θ=π 支 | 补 `have hv22ne' := ne_of_gt (dot3_self_pos_p14 hv2n)`，`field_simp [hv22ne']` 后用 `rw [dotProduct_comm (v3.ofLp) (v2.ofLp)]; ring`（`/`→`*⁻¹` 后点积方向差） |

工具车道 §5 的其余判据同样复用：dot 引理名方向（`add_dotProduct`/`dotProduct_add` 等，见
上述 9 处 `simp only [v3coe, …]`）；`Real.sin_eq_zero_iff` 给 `↑n*π = azim` 的乘法原子
（上面第 3/4 条）；`canonicalGoal` per-hyp try/catch 语义（唯一一处即 1678）；只
`import Kepler.Text.V3Coe`、不直接 import `V3CoeAttr`。

## 6. 验证底线

| 项 | 值 |
|---|---|
| `Work.lean` standalone（logs/r7_final.log） | **RC=0 / 0 error / 29 sorry**（29 条 sorry warning 均为既有接口债） |
| 修复前基线（logs/r0_baseline.log） | RC=1 / **5 error**：1633:69、1676:2、1836:6、1933:10、1991:70（与工具车道终态逐行一致） |
| 逐轮 | r1 2 错 → r2 2 错 → **r3 0 错（三目标闭）** → r4 4 错（第 4 目标语法/参数序） → r5 1 错 → **r6/r7 0 错（四目标闭）** |
| 四目标 `#print axioms` | 均 `[propext, Classical.choice, Quot.sound]`（§3 原文） |
| `git apply --check`（对 HEAD `4c5a19a8`） | **PASS**（`Checking patch …`，无 fuzz/reject） |
| patch 复现 | HEAD 原文 + `kit-w5.diff`（`patch -p1`）与 `Work.lean` **逐字节相同** |
| 主仓 | `git status --porcelain` **空**（零 tracked 改动；无新增未跟踪文件） |
| 陈述冻结 | 四目标 4 行签名/结论逐件哈希相同；diff 仅 +904/−4（−4 = 四目标 `sorry`） |

## 7. 预算自报

- 工具调用 ≈ 60/120；wall ≈ 1h10m/3h；编译批次 16（la14 整文件 r0-r7+2 公理探针 = 10；
  私助件探针 h1-h5 = 5；Kit-draft 对照 1 次重跑基线含在 r0）。
- 自有 lean 并发 1，全部 `nice -n 19`；零 `lake build`、零 `auto_gate.sh`、零官方地图。
- 主仓零写入（`V3Coe*.olean` 为工具车道既有未跟踪构建产物，本波未新增）。

## 8. 风险 / 边界

1. `azim_cycle_neg_p14` 的既有 docstring 仍写 "NEEDS: …"（按零删除保留）；实际证明体
   即该注记路线（`sum2` 结构 + `azim_compl` + `azim_cycle_distinct` 思想），但本波用
   `w5cA5_identify`（等价于 `IDENTIFY_AZIM_CYCLE_SIMPLE_p14` 去 `cyclicSet` 假设）落地，
   未构造 `cyclicSet U 0 (-e)`（该假设在原证明体中未被消费）。
2. 新增私有理论三件（`w5cA5_azim_axis_neg` / `w5cA5_sum3_azim` / `w5cA5_identify`）与
   `azim_sum_core`/`sum3_azim_fan`、`AZIM_COMPL_NEG_fb` 为**同构私孪生**（未新增/未改动
   公开 API，未加 import）；后续若上游把 FanBaseKit/TopologyFan 的公开件下沉到 `Kepler.Geom`，
   本块可去重（纯删除私有件 + 换名）。
3. `canonicalGoal` 在第 1 合取支被有意省略（见 §4）；后续塔若照抄配方需注意
   "`inner` 形陈述 + 支内 canonicalize" 这一变体，而不是无脑在双步枪前放 `canonicalGoal`。
4. 本次 standalone 编译依赖 `lean/.lake/build/lib/lean/Kepler/Text/V3Coe.olean`（工具车道
   既有未跟踪构建产物）；正式 `lake build` 会由已落库的 `V3Coe.lean`/`V3CoeAttr.lean`
   源文件重建，无需额外交付。
