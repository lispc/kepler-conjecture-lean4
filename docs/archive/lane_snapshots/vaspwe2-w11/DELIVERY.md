# DELIVERY — lane `vaspwe2-w11` (VASYYAU V11)

**目标件**: `lean/Kepler/Text/LocalAuto23Vas.lean` 的 `Kepler.Text.LEMMA_PWE2_p23`
(HOL `reference/flyspeck/text_formalization/local/JOTSWIX.hl:2994-3290`, 297 行)。

**判词**: **PROVED（真证）**。目标件 axioms =
`[propext, Classical.choice, Quot.sound]`（标准三，零 `sorryAx`）。

- base: HEAD **`b8df6bcb`**；源文件 blob md5 `ff6ff18327a92e73d2853d0184418ffc`
  （与 worktree `/tmp/vaspwe2-w11-wt` 逐字节同）。
- diff: **+310 / −1**；删除面 **恰 = `LEMMA_PWE2_p23` 的一条 `sorry`**（`-  sorry`）。
  其余 13 条声明（含 LINDIH_11 / PWE3 / PWE4 三条 sorry、PWE1 已证体）**零改动**；
  新增 = 4 行 `-- PROVED` 注记（纯插入，docstring 未动）+ 306 行证明体。
- 岛编（单进程，`--root` 指 worktree，olex 落 `/tmp/vaspwe2-w11/build/` 并
  另拷一份进 worktree 的 `.lake/build/lib/lean/Kepler/Text/`，**主仓 `.lake` 未写**）：
  `lake env lean --root=/tmp/vaspwe2-w11-wt/lean -o /tmp/vaspwe2-w11/build/LocalAuto23Vas.olean <file>`
  → **RC=0，error 计数 0**，`declaration uses sorry` **4 → 3**
  （剩 LINDIH_11 / PWE3 / PWE4，warning 落在 3350/3359/3377），
  耗时 **217 s**、峰值 RSS **8.12 GB**。
- **未回灌主仓 `.lake`**（本车道明令不回灌）。axioms 探针用 **symlink farm**
  （`/tmp/vaspwe2-w11/farm/Kepler/...` 全树软链主仓 olean，仅
  `Text/LocalAuto23Vas.olean` 换成岛编产物）经 `LEAN_PATH` 取用；注意
  **`lake env` 会覆写 `LEAN_PATH`**，探针须直接调 toolchain `lean`
  （`~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean`）并手工前置 farm。
- 未加 import；未新增 `axiom`/`sorry`/`admit`/`native_decide`（新增行扫描 0 命中）；
  14 条声明的陈述逐字未动（diff 仅 2 个 hunk：`-3019,0 +3020,4` 注记、
  `-3035 +3039,306` 换 `sorry`）。

## HOL ↔ Lean 对照（JOTSWIX.hl:2994-3290）

整体是 V10 `LEMMA_PWE1` 的**镜像**：结论顶点序换成 `(v(p+3), v p, v(p+2))`，
镜像边 `hd : dist (v(p+2)) (v(p+3)) ≤ 2*h0`。骨架（`MMs⇒BBs` 基质、long/short
两分支、短分支的 `azim` 分裂 + 两 registry box 反证）与 PWE1 **逐段同构**，
真正需要改的是下面六处：

| HOL 步骤 | Lean 实现（与 PWE1 的差异） |
|---|---|
| `get_main_nonlinear "6184614449"` 六参数 `norm(v(p+3)), norm(v(p+2)), norm(v p), dist(v(p+2),v p), dist(v(p+3),v p), dist(v(p+3),v(p+2))` | 同 id 取用，但六参数按 **`(w,v1,v2) = (v(p+3), v p, v(p+2))`** 的 DIHV 序派生：`h1=‖v(p+3)‖, h2=‖v(p+2)‖, h3=‖v p‖, h4=dist(v(p+2),v p)∈[3.3,4h0]（三角不等式，上界由 annulus 现场派生）, h5=dist(v(p+3),v p)≤2h0（`hd_p3p_le`）, h6=dist(v(p+3),v(p+2))≤2h0（`hd`+`dist_comm`）` |
| `Tame_lemmas.delta_y_pos` / `coplanar_delta_y` at `(p+3)` | `g482w3_deltaY_pos (u0,u1,u2,u3) := (0, v(p+3), v(p+2), v p)`，需要 quad 集合序 `{0,v(p+3),v(p+2),v p}` ⇒ **新增集合外延步 `hncol_p3b`**（PWE1 只需 `{0,v p,·,·}` 序，故这步是镜像新增） |
| `dih_y_sym`（HOL rel 245，long 分支） | 私有 `vas10_dihY_swap23`（V10 同款）把桥接后的 `dihY ‖v(p+3)‖ ‖v p‖ ‖v(p+2)‖ (dist(v p,v(p+2))) (dist(v(p+3),v(p+2))) (dist(v(p+3),v p))` 换成 registry 序；再一条 `rw [dist_comm (v p) (v (p+2))]` 对齐第 4 槽 |
| `delta4_y_imp_obtuse` | 复用 V10 私有 `vas10_obtuse_of_delta4`（LA22 的 `delta4_y_imp_obtuse_p22` 仍是未证债，仍拒绝消费） |
| 短分支 `get_main_nonlinear "5557288534 delta"/"5557288534"`（y4=cstab） | **箱子位置镜像**：PWE1 在 `(p+3)` 顶点，PWE2 在 **`(p+1)` 顶点**；`y4` 真值 = `dist(v(p+1),v(p+2))`，其上界 **不再用 `hbc`+`hbnd` 的 `hle4`（PWE1 写法），而是新派生 `hd12_le : dist(v(p+1),v(p+2)) ≤ cstab`**（`(hbnd (p+1) (p+2)).2` ∘ `hbc (p+1)`，`(p+1)+1 ≡ p+2` defeq） |
| 短分支 `get_main_nonlinear "1348932091 delta"/"1348932091"`（y4=2h0） | 换到 **`(p+3)` 顶点**；`y4` 真值 = `dist(v(p+3),v(p+2))`，上界 = **`hd`**（PWE1 的 2h0 箱在 `(p+1)`，上界也是 `hd`——两件恰好对调）；结论 `< 1.4`，再 `vas10_dihY_swap23` + `dist_comm` 收进 `hsum` 第二项 |

短分支收口与 HOL 一致：`π = A + B`（`vv_split_azim_generic_p22` + 两次
`AZIM_DIHV_SAME_STRONG` + 两次 `DIHV_EQ_DIH_Y_4PT_B`），而 **A（5557/cstab）< 1.7**、
**B（1348/2h0）< 1.4** ⇒ `π ≤ 3.1 < π`（`Real.pi_gt_d2`）矛盾。PWE1 是
`A(1348/2h0)<1.4 + B(5557/cstab)<1.7`，**数值互换、总和同为 3.1**——这是镜像
最直接的体现。

## 依赖件 axioms（全部标准三，逐条实测）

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
| `BBs_inj_p21` / `LOCAL_FAN_AZIM_POS_p22` | LA21 / LA22 | 同（V10 已实测） |
| `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` | LA14 | 同 |
| `periodic2_MOD_p21` / `periodic_mod_eq_p23` | LA21 / 本文件 | 同 |
| registry 五 id | `h "…" (by simp [mainNonlinearTerminalV11Ids_t11])` | `get_main_nonlinear_of_mem` 标准三；5 id 均在 109 条列表内 |
| 本文件私有 `vas10_obtuse_of_delta4` / `vas10_dihY_swap23` | HEAD `b8df6bcb` 已有（V10 遗产） | 同 |

**registry box 形状**（源码核对，`LocalAuto1.lean:1496-1532`）：
`6184614449` = y1..y3,y5,y6∈[2,2h0]、y4∈[3.3,4h0] → `delta4Y<0`；
`1348932091*` = y1∈[2,2]、y2,y3,y6∈[2,2.52]、y4∈[2.52,2.52]、y5∈[3.01,3.3]；
`5557288534*` = 同上但 y4∈[3.01,3.01]；`delta` 版给 `deltaY>0`，裸版给
`dihY<1.4`/`<1.7`。PWE2 的 12 个 box 不等式全部现场派生。

## 行数与禁项

- `git diff --stat` = **310 insertions(+), 1 deletion(-)**；文件 3084 → 3393 行。
  310 = 4 行注记 + 306 行证明体；−1 = 原 `sorry` 行。
- 禁项：零新增 `axiom`/`sorry`/`admit`/`native_decide`（`git diff | grep '^+'`
  对这四个 token 0 命中）；陈述逐字未动；未加 import；未跑 `lake build` /
  `auto_gate.sh` / 地图仪器；未回灌主仓 `.lake`。

## UNRESOLVED

- 目标件：**无**。
- 观察（不阻塞）：
  1. 原 docstring 仍写 "NEEDS: same kit as `LEMMA_PWE1_p23`"——为保住
     「删除面恰 = 1 条 sorry」**故意未改**（沿用 V10 先例：状态写在上方
     `-- PROVED` 注记里）。若编排者要刷新 docstring，请走独立文档 commit。
  2. `hb : scsBasicV39 s` 与 `hsym` 在证明中未使用（与 V10 PWE1 同）。
  3. `LEMMA_PWE3_p23` / `LEMMA_PWE4_p23` 与本件共用短分支骨架（PWE3 结论
     `(v(p+1), v p, v(p+2))` + `hd2 : 2h0 ≤ dist(v(p+1),v(p+2))`；
     PWE4 结论与本件同、`ha01 : s.a p (p+1) = 2*h0` 换边条件），本件的
     `hd12_le`（cstab 上界）与箱子换位模式可直接搬到那两件。
