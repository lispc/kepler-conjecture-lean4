# DELIVERY — 车道 `g482-482-w4`（`general_482_deformation_p21` 本体，接续 w3）

- 主仓 `~/repos/kepler-conjecture-lean4`；开工 HEAD `75ed6d07`，
  收工 HEAD **`d73bc595`**（纯 docs）。**Lean 面 blob 不变**：
  `git rev-parse HEAD:lean/Kepler/Text/LocalAuto21.lean` = `cc481c7a…`，
  `git show HEAD:… | cmp` 与 patch 基底报告 **IDENTICAL** ⇒ patch 对当前 HEAD 精确。
- 工作副本 `/tmp/g482-482-w4/`；交付 `~/c17_backup/lane_snapshots/g482-482-w4/`。
- **判词：DONE（1/1）。** `general_482_deformation_p21` 的 `sorry` 已由真证替换，
  根面 `declaration uses sorry` **3 → 2**（仅剩 `deform_planar_p21` :1583、
  `deform_planar_second_version_p21` :1628，两件按要求未碰）。
- 目标探针：**`[propext, Classical.choice, Quot.sound]`**（无 `sorryAx`）。
- `patch.diff` 对当前 HEAD **`git apply --check` PASS**；单 hunk；
  **删除面 = 恰 5 行**（1 行 `sorry` + 4 行 DISCHARGES 注释），零其他删除；
  新增 764 行（证明体 764 行，定理签名/docstring 未改）。

---

## 0. 一段话结论（机器证据）

打补丁后的整文件岛编（`/tmp/g482-482-w4/isle/Kepler/Text/LocalAuto21.lean`，5317 行）：

```
$ cd lean && nice -n 19 lake env lean /tmp/g482-482-w4/isle/Kepler/Text/LocalAuto21.lean
RC=0   0 error   wall 88s（另见 logs/isle_1.log）
   :1583:8: warning: declaration uses `sorry`
   :1628:8: warning: declaration uses `sorry`
```

即：**RC=0 / 0 error / 2 条 `declaration uses `sorry``（3→2，恰 −1）/ 无新增警告类型**。
探针协议（olean 回灌 + `LEAN_PATH` shadow，非假绿）：

```
$ lean -o /tmp/g482-482-w4/olean/Kepler/Text/LocalAuto21.olean isle/…/LocalAuto21.lean
RC=0（仅 1583/1628 两条 sorry 警告；olean md5 4f3d94ac906345905340bb92ebeacd44）
$ LEAN_PATH=/tmp/g482-482-w4/shadow:$LAKE_LEAN_PATH lean ProbeFinal.lean
'Kepler.Text.general_482_deformation_p21' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CUXVZOZ_p21'                 depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CJBDXXN_p21'                 depends on axioms: [propext, Classical.choice, Quot.sound]
（另 19/19 条 g482w3 kit + 24 条上游抽查全部标准三或更弱；见 Evidence §2/§2b）
```

## 1. 本波完成的内容（T2–T8，764 行）

接 w3 `Body2.lean` 的 511 行前缀（T0/T0b/T0c/T0d/T0e/T1，覆盖到 HOL :3887）之后：

| 段 | 内容 | 关键实现 |
|---|---|---|
| **T3a** | `dihV_obtuse_mono_p21 0 (v p0) (v p1) (v p2) hnc_412` → `eM` + 两条单调性（钝角支条件 `π/2 < dihV 0 (v p1) (v p2) (v p0)`） | 钝角条件由 `hazim_base` + `AZIM_DIHV_SAME_STRONG` + `hpairdih`（`hcases` 两支：`rw [hp0,hp2]` / `+DIHV_SYM_2`）给出 |
| **T3** | `g482w3_eps6 e1 e2 e' eM epsM epsM` → 统一 `e`（`epsM := min (y4-aM) (bM-y4)`） | 6 重 epsilon 交叉 |
| **T2** | 两条 azim 单调析取（`azim_assumption_reduction` 的 `h1/h2`） | 钝角支：4 组配对表全走 `hM1/hM2` + `azim↔dihV` 桥（`AZIM_DIHV_SAME_STRONG` + `haz_cycle` 给 ≤π）+ `DIHV_SYM_2`；非钝角支：一支取 `interior_angle1 (v p2) < π` 的**第一析取**（`hIA2` + 周期归约），另一支走 `hM2` |
| **T4** | `azim_assumption_reduction_p21`（9 合取） | 前置 `hpsort_eq`（`BBs_inj` 给 mod 等式 + `psort_mod_p21`/`g482w3_psort_swap`）供 a-reduction；`hA7`→`deformation_BBs_ALT` 的 `haz`，`hA8`→T8 拆分，`hA9`→四点冻结 |
| **T5** | `a_assumption_reduction` / `b_assumption_reduction` 的 `ha1/ha2/hb1/hb2` | 常量边（`= dist` 保持）与移动边（`= dist - |t|`，a 侧由 `2 = a p1 p2 < y4` **空前提**，b 侧上界保持）；`hy4gt2` 由 `hy4lo + hne` |
| **T6** | `deformation_BBs_ALT_p21` → `eBB` + `∀|t|<eBB, BBsV39 s (f·t)` | `deformation_restrict_p21` 把 `e'` 收到 `e` |
| **T7** | `MMs_minimize_tau_fun_p21` → `setSum` 最小性 | 重建 `hvBP : v ∈ BBprimeV39 s` |
| **T8** | 有限和手术 + 终局反证 | `g482w3_setSum_range` + `Finset.sum_sdiff` 切出 `T`；补集逐点冻结（`hA3` + `hfix`，三条 mod 条件由 `i ∉ T` 反证）；`g482w3_sum_T_G/_H` 三点展开；`hA2/hA1`（t=0 拆分）与 `hA8`（t 拆分）→ `g482w3_T_lt_alg` 型比较；严格降由 `hmono (y4-|t'|) y4` + `tau3_azim`/`tau3_taum_nonplanar`/`g482w3_taum4` 对接，`linarith` 收口 |

## 2. 本波踩到的坑（已修，写下来给后续车道）

1. **`tauto` 在大上下文下爆炸**（本波唯一一次 40M heartbeat / 10 GB RSS 的根因）：
   T8 里一处 `ext x; simp only […]; tauto` 的集合换序，在 100+ 条大假设（`hA1..hA9`、
   `haSkel`、`hbSkel`、`hsum`…）下把预算烧穿。改成显式 `rintro (rfl|rfl|rfl|rfl)` 两支后
   总耗时从 >22 min（未收敛）降到 **78 s**（5M heartbeat 以内）。**后续：大上下文内禁用 `tauto`。**
2. **`rw [rho_rho_fun]` 只重写第一处**（实测，见 probe）；多处 `rhoFun→rho` 要用
   `simp only [rho_rho_fun]`。
3. **`linarith` 默认吃整个局部上下文**；在本件的大上下文里既慢又易失败。全部改为
   `linarith only [所需 1–3 条]`。
4. `g482w3_taum4` 的 `p0 p2` 形参是 **V3（点）**，不是 `ℕ` 索引 —— 要传 `(v p0) (v p2)`。
5. `tau3_azim_p21` 的侧条件要 **`≤ π`**（传 `le_of_lt hltA`）。
6. `hSc` 里的反证：`h3i : ¬(i = …)` 直接吃 `hm`，不要 `hm.symm`。
7. `hmono` 的 `Ioo` 成员性：`hy4mem` 在 w2 前缀里已被 `obtain ⟨haM, hbM⟩ := hy4mem` 消费，
   后续只能用 `haM/hbM`（或 `⟨haM,hbM⟩`）。
8. `obtain … := hs` 会清掉 `hs`；要 `have hsK := hs` 留副本（本波 a-table 周期化用到）。

## 3. 验收自检（对照工单口径）

| 项 | 结果 | 证据 |
|---|---|---|
| 整文件岛编 | **RC=0 / 0 error / 88s** | `logs/isle_1.log` |
| `declaration uses sorry` 3→2 | **达成（2）**，位置 `:1583`/`:1628` | 同上 |
| 新增警告类型 | **0** | 同上（仅 2 条 sorry 警告） |
| 目标探针 | **`[propext, Classical.choice, Quot.sound]`** | `logs/probe_final.log` |
| 上游不回归 | **19/19 条 `g482w3_*` 全数** + 24 条上游抽查：全部标准三；`psort_mod_p21` 仅 `propext` | `logs/probe_kit.log` / `probe_final.log` |
| CUXVZOZ/CJBDXXN | 顺带升为标准三 | 同上 |
| 删除面 | **5 行 = 1 `sorry` + 4 注释**；零其他删除 | `patch.diff` 自查 |
| `patch.diff` | 单 hunk `@@ -4502,12 +4502,771 @@`；`git apply --check` **PASS**；`patch -p1` 后与岛编文件 **BYTE-IDENTICAL** | 收工实测 |
| 主仓 tracked | 零改动（`git status --porcelain` 空） | 收工实测 |
| olean 非假绿 | 岛编 olean md5 `4f3d94ac906345905340bb92ebeacd44`（由岛编 RC=0 产出）；shadow `LEAN_PATH` 前置 + 其余 `Kepler.Text/*.olean` 软链，探针读的就是这枚 | `Evidence.md §0` |
| 禁用项 | 未跑 `lake build` / `auto_gate.sh` / 地图仪器；只 `nice -n 19 lake env lean <单文件>`；并发 ≤3 | 本车道日志 |
| 预算 | ~66 次工具调用 / ~1h25m（限额 150 / 3.5h） | — |

## 4. 交付物清单

- `patch.diff`（779 行；+764 / −5；相对 HEAD `d73bc595`，LA21 blob `cc481c7a…`）
- `DELIVERY.md`（本文件）
- `Evidence.md`（探针原文、岛编日志、md5、patch 自查、推导要点）
- `Body4.lean`（791 行，**0 sorry**，独立单文件 **RC=0 / 0 error / 0 warning**，78s；
  = 19 条 `g482w3_*` 来自 import + 完整 `g482_body` 证明体；
  **不在 patch 里**，供复现/续用）
- `logs/{body4_4,isle_1,isle_olean,probe_final,body3_0}.log`

## 5. 落库提示（给编排者）

- `git apply /tmp/g482-482-w4/patch.diff`（或快照里的同名文件）应干净落盘；
  落盘后 `Kepler/Text/LocalAuto21.lean` 4558 → 5317 行。
- 闸后 `#print axioms Kepler.Text.general_482_deformation_p21` 预期为标准三；
  根面 SORRIED 预期 74 → 73（本件 + CUXVZOZ/CJBDXXN 的传递闭包同步转标准三）。
- 未改任何 option / import / docstring / 另两件 sorry 声明。
