# DELIVERY — lane `vaspwe1-w10` (VASYYAU V10)

**目标件**: `lean/Kepler/Text/LocalAuto23Vas.lean` 的 `Kepler.Text.LEMMA_PWE1_p23`
(HOL `reference/flyspeck/text_formalization/local/JOTSWIX.hl:2706-2993`, 288 行)。

**判词**: **PROVED（真证）**。目标件 axioms =
`[propext, Classical.choice, Quot.sound]`（标准三，零 `sorryAx`）。

- base: HEAD `7261f6e3`（主仓当前 HEAD 已前进到 `bfcaa309`，但
  `lean/Kepler/Text/LocalAuto23Vas.lean` 的 blob 在两处完全相同：
  `de5442a99c136869ac86b0079b265dc40beada96`，patch 在该 HEAD 上
  `git apply --check -p1` = OK）。
- diff: **+333 / −1**；删除面 **恰 = `LEMMA_PWE1_p23` 的一条 `sorry`**。
  原有 docstring 未改（未删任何旧行）；新增 39 行（2 个 `private` 辅助件
  含 docstring + 4 行 `--` 注记 + 空行）+ 294 行证明体。
- 岛编（单进程，`--root` 指 worktree）：
  `lake env lean --root=/tmp/vaspwe1-w10-wt/lean -o /tmp/.../LocalAuto23Vas.olean <file>`
  → **RC=0，error 计数 0**，`declaration uses sorry` **5 → 4**
  （剩 PWE2 / LINDIH_11 / PWE3 / PWE4；warning 报在声明行 3022/3041/3050/3068），
  峰值 RSS **7.98 GB**。
- 未加 import（无新 import 面）；未新增 `axiom`/`sorry`/`admit`/
  `native_decide`；14 条声明的陈述逐字未动（diff 只有插入 + 1 条 `sorry` 删除）。
- 其余 13 名 axioms 与 HEAD 基线逐行相同（见 `Evidence.md` §3）：
  9 条标准三；4 条仍 `sorryAx`（PWE2/LINDIH_11/PWE3/PWE4）。
- olean 回灌：`.lake/build/lib/lean/Kepler/Text/LocalAuto23Vas.olean` 现为
  V10 构建（md5 `d8b80981652d3f38939bc17d1572220b`；岛编 `-o` 产物同 md5）。

## HOL ↔ Lean 对照（JOTSWIX.hl:2706-2993）

| HOL 步骤 | Lean 实现 |
|---|---|
| `scs_basic` + `unadorned_MMs` ⇒ `BBprime2/BBprime/BBs` | `hMM : v ∈ MMsV39 s` 直接 destructure 得 `hBBs : BBsV39 s v`（`MMsV39` 首个合取即 `BBprime2V39`） |
| `Cuxvzoz.BBs_inj` | `BBs_inj_p21` (LA21) |
| `INTERIOR_ANGLE1_AZIM` + `LOCAL_FAN_AZIM_POS` | `LOCAL_FAN_AZIM_POS_p22`（本件不用 interiorAngle1；azim 正性直取） |
| `PROPERTIES_GENERIC_LOCAL_FAN_ALT` | `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` |
| `scs_lb_2`（`2 ≤ dist`） | 现场派生 `hlb`：`s.a (i%4) (j%4) ≤ dist ≤ …` + `isScsV39` 的 `2 ≤ s.a`（经 `periodic2_MOD_p21` 换模） |
| 长对角分支 `#3.3 ≤ dist(v(p+2),v p)`：`get_main_nonlinear "6184614449"` ⇒ `delta4_y < 0` | 同 id 取用（box: y1..y3,y5,y6∈[2,2h0]，y4∈[3.3,4h0]，上界由三角不等式+annulus 现场派生） |
| `Ocbicby.delta4_y_imp_obtuse` | LA22 的 `delta4_y_imp_obtuse_p22` 仍是未证债 ⇒ **文件内私有复证** `vas10_obtuse_of_delta4`：`dihY` 展开 = `π/2 + atn2 √(4y1²·deltaY) (−delta4Y)`，`ea1_atn2_pos`（HOL `ATN2_POS`）把 `π/2 < dihY` 归约为 `delta4Y < 0` |
| `Tame_lemmas.delta_y_pos` | `g482w3_deltaY_pos`（¬Coplanar ⇒ `0 < deltaY`，标准三） |
| `Merge_ineq.DIHV_EQ_DIH_Y` | `DIHV_EQ_DIH_Y_4PT_B`（LA38Bridge:600） |
| 短对角分支：`vv_split_azim_generic [v;4;p;2;3]` | `vv_split_azim_generic_p22` (LA22:2685) |
| `scs_is_str` at `p`（`azim(vp;v(p+1),v(p+3)) = π`） | `hs1` 展开（`s.k = 4`） |
| `AZIM_DIHV_SAME_STRONG` ×2 | 同名片 (LA7:592)，非共线前提由 `PROPERTIES_GENERIC_LOCAL_FAN_ALT` 给 |
| `coplanar_delta_y`（两处 `0 < deltaY`） | `g482w3_deltaY_pos` + 由 `¬scsIsStr` 推 `¬Coplanar`（`AZIM_COND_FOR_COPLANAR` + 正性；HOL 同型论证） |
| registry `1348932091 delta`/`1348932091`（y4=2h0=2.52）、`5557288534 delta`/`5557288534`（y4=cstab=3.01） | 同 id 取用；`dih_y_mono_p22` (LA22:4398) 沿第 4 槽从真实边长降到 box 常数 |
| `Nonlinear_lemma.dih_y_sym` | 私有 `vas10_dihY_swap23`（PA25 的 `dihY_sym23P25` 不在本模块闭包；同 `ring` 模板） |
| `#3.1 < pi`（`Flyspeck_constants.bounds`） | `Real.pi_gt_d2`（`3.14 < π`） |

短分支的收口与 HOL 一致：`π = A + B`（azim 分裂 + 两次 `AZIM_DIHV_SAME`
+ 两次 `DIHV_EQ_DIH_Y`），而 `A < 1.4`、`B < 1.7`（两 registry box +
`dih_y_mono`）⇒ `π ≤ 3.1 < π` 矛盾，`exfalso` 关闭该分支。

## 依赖件清单（全部 `#print axioms` = 标准三，逐条实测）

| 件 | 位置 | axioms |
|---|---|---|
| `DIHV_EQ_DIH_Y_4PT_B` | `Kepler/Text/LocalAuto38Bridge.lean:600` | propext, Classical.choice, Quot.sound |
| `dih_y_mono_p22` | `Kepler/Text/LocalAuto22.lean:4398` | 同 |
| `g482w3_deltaY_pos` | `Kepler/Text/LocalAuto21.lean:4999` | 同 |
| `vv_split_azim_generic_p22` | `Kepler/Text/LocalAuto22.lean:2685` | 同 |
| `AZIM_DIHV_SAME_STRONG` | `Kepler/Text/LocalAuto7.lean:592` | 同 |
| `AZIM_COND_FOR_COPLANAR` | `Kepler/Text/LocalAuto6.lean:6480` | 同 |
| `ea1_atn2_pos` | `Kepler/Text/EulerAtn2Kit.lean:162` | 同 |
| `azim_nonneg` | `Kepler/Geom`（azim 核心 kit） | 同（core） |
| `BBs_inj_p21` | LA21 | 同 |
| `LOCAL_FAN_AZIM_POS_p22` | LA22 | 同 |
| `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` | LA14 | 同 |
| `periodic2_MOD_p21` / `periodic_mod_eq_p23` | LA21 / 本文件 | 同（core/已证） |
| registry 五 id | `h "…" (by simp [mainNonlinearTerminalV11Ids_t11])` | `get_main_nonlinear_of_mem` 标准三；5 个 id 均在 109 条列表内 |

**registry 取用方式**（与 HOL `get_main_nonlinear` 逐字同）：
`6184614449`（long 分支 `delta4Y < 0`）、`1348932091 delta` + `1348932091`
（短分支 A 侧 `y4 = 2*h0`）、`5557288534 delta` + `5557288534`
（短分支 B 侧 `y4 = cstab`）。每条的 12 个 box 不等式全部现场派生，
未用任何未证引理。

## 行数与禁项

- 新增：`git diff --stat` = **+333 / −1**。其中 333 条新增 =
  39 行（2 个 `private theorem` 含 docstring + 4 行 `--` 注记 + 空行）
  + **294 行** `LEMMA_PWE1_p23` 证明体；−1 = 原 `sorry` 行。
- 禁项：零新增 `axiom`/`sorry`/`admit`/`native_decide`（新增行不含这些 token）；
  陈述逐字未动；未加 import；未跑 `lake build`/`auto_gate.sh`/地图仪器。

## UNRESOLVED

- 目标件无 UNRESOLVED。
- 增量观察（不进本件）：私有件 `vas10_obtuse_of_delta4` 是 `delta4_y_imp_obtuse`
  的干净替代（`delta4Y<0 ∧ deltaY>0 ∧ y1>0 ⇒ π/2 < dihY`），PWE2/3/4 车道可
  直接复用（复制或提公共件走 SF/DEF 通道，勿在本车道外引用私有名）。
