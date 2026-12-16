# la14-ybt-w10 — DELIVERY

一句话结论：LA14 own-sorry **11 → 8**，本轮闭合 `YBTASCZ1_p14` / `YBTASCZ2_p14` / `YBTASCZ3_p14`
三件，三件 `#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`；半平面 azim 字典序
kit 为 4 个 private 助件（176 行新增，其中 3 个证明体 + 1 个注入性桥），无新 import。

- 开工 HEAD：`f032c1d01d565db4fb493ddf406f66e19c377039`
- 收工复核 HEAD：`8a21776723883e8a1d739c9c118980698f03507e`（LA14 自 `f032c1d0` 起零改动：`git diff --stat f032c1d0..HEAD -- lean/Kepler/Text/LocalAuto14.lean` 为空）
- kit base：`f032c1d0:lean/Kepler/Text/LocalAuto14.lean`
- base sha256：`b69bdfbe84048bcd7278da2ce0d21b967a00b078583155791d83d66a764f3769`
- work sha256：`a4f78dd7062da286b4e324a225aec5df3631f5834ad60de0a8b53dafb160a454`
- kit.diff sha256：`07087c63c29821ff8b9af024ff50e87f94c4bac3f73f9e1dee1a0829a7869a10`
- kit.diff：单文件，`git apply -p1` 可用（收工 apply-check RC=0，见 Evidence.md）
- 编译：`nice -n 19 lake env lean` 单文件 standalone，RC=0，0 error（日志 `logs/compile-final.log`）

## 闭件表

| # | 件名（HEAD 坐标） | 证明一句 | axioms |
|---|------|----------|--------|
| 1 | `YBTASCZ1_p14` (:1681，w10 后 :1757) | 对 `i` 归纳：基例 `azim_self` + `ybt_inj_0_p14`（`azim ≠ 0`）+ `azim_nonneg`；步进用 `w10_azimCycle_properties` 在 `u i` 处的最小性给出 `azim(u i,u(i+1)) ≤ azim(u i,u j)`，`AZIM_BASE_SHIFT_LE`（基 `u 0` → `u i`）把 `a_j < a_{i+1}` 矛盾化，注入性由 `ybt_inj_p14` 给出。 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `YBTASCZ2_p14` (:1692) | `YBTASCZ1_p14` 给 `a_i < a_j`；`sum4_azim_fan`（基 `u 0`）把 `a_j = a_i + azim(u i,u j)`，`vuy4_p14` 给 `a_j < π`，`azim_nonneg` 给 `a_i ≥ 0`，`linarith`。 | `[propext, Classical.choice, Quot.sound]` |
| 3 | `YBTASCZ3_p14` (:1702) | 同上：`a_j = a_i + azim(u i,u j)` 与 `a_i < a_j` 直接给 `0 < azim(u i,u j)`。 | `[propext, Classical.choice, Quot.sound]` |

## 半平面 azim 字典序 kit 的结构与新增私助件清单

新增全部位于 LA14 文件内、`YBTASCZ1_p14` 之前（紧接 `collinear_cross_p14` 之后）：

1. `w10_exis_smallest` — 有限集 `W ⊄ {p}` 上按 `Prod.Lex` 的
   `(azim v w p x, ‖projection (x-v) (w-v)‖)` 字典序取极小元的**存在性**（`Set.exists_min_image`）。
2. `w10_azimCycle_properties` — `azimCycle_p14 W v w p` 的 epsilon 刻画：
   `≠ p`、`∈ W`、且对任意 `q ∈ W, q ≠ p` 有
   `azim … < azim … q ∨ (azim … = azim … q ∧ 投影范数 ≤)`。
   （波 5 的 `w5cA_azimCycle_properties` 声明在本三点**之后**，故此处复刻其最小性内核。）
3. `w10_affGe_of_affGt` — `affGt s t ⊆ affGe s t`（把 `h2` 的锥内 `affGt` 喂给 `vuy1→ybt_inj` 链）。
4. `w10_u_inj` — `Icc 0 r` 上不同下标给不同点（`h1` + `COLLINEAR_2`），供 `azimCycle` 的
   `q ≠ p` 前提与 `W ⊄ {u i}` 使用。

"字典序"本体的三项外部物料（均已在库、标准三，**无需新 import**）：
`azimCycle_p14` 的（azim, 投影范数）字典序选择 = 新增 1+2；半平面内的序关系 =
`AZIM_BASE_SHIFT_LE`（PackingAuto18，经 LA14→LocalAuto1 传递可见）+ `sum4_azim_fan`
（TopologyFan，经 LocalAuto5 传递可见）+ `vuy4_p14`（LA14 已闭，值域 `< π`）+ `azim_nonneg`。

## own-sorry base → work 逐条点名（11 → 8）

已闭（3）：
- `YBTASCZ1_p14`
- `YBTASCZ2_p14`
- `YBTASCZ3_p14`

仍 sorry（8，未搬移、未新增；均与 base 同名同位）：
`KCZXLLE_p14` / `KCZXLLE_SYM_p14` / `zlz_azim_p14` / `XIV_DEFORMATION_p14` /
`XIV_ECAU_p14` / `XIV_ECAU_BACK_p14` / `zlz_wedge_boundary_p14` / `ZLZTHIC_p14`

`zlz_azim_p14` 未触碰、未消费（其 SF-98 陈述缺 `ha/hb` 待裁决），YBTASCZ 链不依赖它。

## kit 删除面逐行核对

`kit.diff` 删除行共 6 行实质内容（另 3 行为 diff 替换块中的空行，非语义）：

| base 行号 | 删除内容 | 类别 |
|---|---|---|
| 1680 | `/-- HOL `YBTASCZ1` (hl:516).  NEEDS: azimuth-cycle ordering kit. -/` | 被闭件的过时注释（替换为数学描述 docstring） |
| 1689 | `  sorry` | `YBTASCZ1_p14` 的 sorry 行 |
| 1691 | `/-- HOL `YBTASCZ2` (hl:624).  NEEDS: azimuth-cycle ordering kit. -/` | 被闭件的过时注释 |
| 1699 | `  sorry` | `YBTASCZ2_p14` 的 sorry 行 |
| 1701 | `/-- HOL `YBTASCZ3` (hl:656).  NEEDS: azimuth-cycle ordering kit. -/` | 被闭件的过时注释 |
| 1709 | `  sorry` | `YBTASCZ3_p14` 的 sorry 行 |

没有删除/改动任何既有声明、没有改任何公开 statement：三件的签名段逐字节 `IDENTICAL`
（`logs/statement-freeze.log`）。diff 统计：`176 insertions(+), 6 deletions(-)`。

## KCZXLLE 侦察结论（未动工）

`KCZXLLE_p14` / `KCZXLLE_SYM_p14` 的夹角轴是 `u i`（不是 `cross3 u0 u1`），HOL 路径
（hl:681–1000+）为：平面性 `u i ∈ affineSpan {0,u0,u1}` → `AZIM_COND_FOR_COPLANAR`
把 `azim ∈ {0,π}` 二分 → `0` 分支即闭 → `π` 分支用 `LDURDPN` + `conv0 ⊆ aff_gt` +
`WEDGE_LUNE_GT` + `WEDGE_SIMPLE` + `AZIM_SCALE_ALL` + `sum3_azim_fan` + `AZIM_COMPL_EXT`
夹逼。现状缺口：

1. `AZIM_COND_FOR_COPLANAR`：**LA6:1173 仍是 sorry**（属 LA6 其余 43 条），消费即混入 `sorryAx`。
2. `LDURDPN`：**LocalAuto2:1716 是 `:= sorry`**（LA2 内联 sorry 大量存在），同样不可消费。
3. `AZIM_SCALE_ALL` **未移植**（LocalAuto31 的 NEEDS 标记明确记录缺口）；
   `AFF_GT_MONO_LEFT` 未以该名移植（ConformingAuto17 已记缺口）；`UIVNNRR2`、`AFF2_VEC0`
   在库中无对应物。
4. `WEDGE_LUNE_GT` / `WEDGE_SIMPLE` 有 Lean 版本，但在 LuneVolume / ConicCapVolume /
   PackingAuto24 名下（LA14 未 import，需另开 import 且要做名字映射）；LA18 的
   `w4sg_azim_plane_p18` 只有 Coplanar→{0,π} 的**单向**且是 private。
5. `YBTASCZ2/3`（本轮已闭）是 KCZXLLE 的 `sum3_azim_fan` 分支前提之一，这一环已就绪。

结论：KCZXLLE 链的**两个核心件仍是 sorry**，w8 的"不可靠"判定成立；本轮按纪律只侦察，
不动工、不消费。若后续要开：先等 `AZIM_COND_FOR_COPLANAR`(LA6) 与 `LDURDPN`(LA2) 落库，
再补 `AZIM_SCALE_ALL`/`AFF_GT_MONO_LEFT`/`UIVNNRR2` 三个移植缺口。

## 预算自报

- 工具调用约 57 次（上限 ~120）；墙钟约 12 分钟（上限 3h）。
- 并发 ≤ 2，全部 `nice -n 19 lake env lean` 单文件 standalone；无 `lake build`、无 `auto_gate.sh`、
  无官方地图仪器；主仓零写入（`git status --porcelain` 为空）。

## 风险

1. 主仓 HEAD 在本轮内从 `f032c1d0` 推进到 `8a217767`；LA14 文件零改动（已验证），
   apply-check 在 `8a217767` 上 RC=0；若 w11 之前 LA14 被他人改动，需重放 kit.diff。
2. `w10_exis_smallest` / `w10_azimCycle_properties` 是 `w5cA_*` 同族的前置副本；
   将来若把波 5 的 `w5cA_azimCycle_properties` 上移到三点之前，可删除这两个副本。
3. 证明大量使用 `omega`；随 Mathlib 版本变动可能需要微调（repo 固定 mathlib v4.32.2）。
4. 仅有 `push_neg` 的 deprecation warning（LA14 既有风格），无 error。
