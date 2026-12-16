# DELIVERY — 车道 `la28-tower-w3`（LA28 `_MK` 塔波 3：门件 `V3_DEFOR_INCREASING_IN_ANGLE` 闭合 + 4 支门后小件）

## 0. 一句话结论

`V3_DEFOR_INCREASING_IN_ANGLE_p28`（108 HOL 行，LA28 唯一 gate）**已闭**，且波 3 一次把门下 4 支小件
（`A_COM_MK1` / `A_COM_MK1_TWO_CASES` / `AA_COM_MK` / `AA_COM_MK_TWO_CASES`）全部收口：
**own-sorry 54 → 49（5 件闭）**，5 件 `#print axioms` **恰标准三**；kit +437/−5（删除面恰 5 条 `sorry`），
`git apply --check` PASS @ `5e24726c`，主仓 tracked 零改动。

## 1. 基线

| 项 | 值 |
|---|---|
| 开工 HEAD | `243bf8f5`（`ANGLES_ADD_AFF_GE` 由 `la7-angadd-w1` 闭合落库）；施工期间上游推进到 `5e24726c`，`lean/Kepler/Text/LocalAuto28.lean` 在两者上 **逐字节相同**（`git show HEAD:... \| diff - base.lean` IDENTICAL），故 kit 无 rebase |
| 收工 HEAD（apply-check 对表点） | `5e24726c` |
| 文件 | `lean/Kepler/Text/LocalAuto28.lean`，2670 行，54 条裸 `sorry` |
| 波 2 交付 | `~/c17_backup/lane_snapshots/la28-tower-w2/`（§5 工单与配方） |

## 2. 波 3 闭件表（5/5）

| # | 件（Lean） | HOL 锚 | HOL 块 | Lean 行数 | HOL 依赖 | 公理面 |
|---|---|---|---:|---:|---|---|
| 1 | `V3_DEFOR_INCREASING_IN_ANGLE_p28` | NUXCOEA.hl:705 | 108 | 139（含 2 支私助件） | `UPS_X_POS_SEG` / `V3_DEFOR_ID` / `V3_DEFOR_IN_AFF_GT_V1_MK` / `EYYPQDW_NORMV3` / `EYYPQDW_NORM_V3_V1` / `xrr_increasing` / `COS_MONO_LT_EQ` / `ANGLES_ADD_AFF_GE` | 标准三 |
| 2 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28` | NUXCOEA.hl:814 | 33 | 44 | `HYPER_MM_COLLINEAR_TWO_CASES`（前驱重索引）+ #1 | 标准三 |
| 3 | `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28` | NUXCOEA.hl:3889 | 37 | 34 | `HYPER_MM_COLLINEAR`（SUC 形）+ #1 | 标准三 |
| 4 | `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28` | NUXCOEA.hl:848 | 41 | 85 | #2 + `hi` + 有限半径族 min + 下界连续 | 标准三 |
| 5 | `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28` | NUXCOEA.hl:3927 | 47 | 75 | #3 + `hi` + 有限半径族 min + 下界连续 | 标准三 |

新增 3 支私助件（`w5cD_*` 前缀，全部 private）：

| 私助件 | 作用 | 行数 |
|---|---|---:|
| `w5cD_angles_add_aff_ge_p28` | LA7 `ANGLES_ADD_AFF_GE` 的本地副本（LA28 不 import LA7；逐字搬运 + `open Kepler.Geom` 解析 `sum_insert_*`），省零 import 变更 | 74 |
| `w5cD_cos_angle_zero_p28` | `cos (∠ a 0 b) = inner a b / (‖a‖ * ‖b‖)`（`InnerProductGeometry.cos_angle` 的原点形式） | 6 |
| `w5cD_dist_gt_small_p28` | **下界连续**：`c < dist v2 w` ⇒ 小 `t>0` 时 `c < dist (deform t) w`（`deformDistCont_p28` + `deforId_p28` + `Ioi_mem_nhds`）——AA 两支的 `i ≢ l+1` 分支的引擎 | 27 |

### 2.1 主目标配方实测（W2 §5.3 配方逐项落地）

```
upsX_pos_p28 / upsX_pos_seg_p28          -- 线段上 upsX > 0
V3_DEFOR_IN_AFF_GT_V1_MK_p28                -- deform t + v1 仍在 affGt {0}{v1,w}
EYYPQDW_NORMV3_p17 / EYYPQDW_NORM_V3_V1_p17 -- ‖deform‖² = x5−t, ‖deform+v1‖² = x2
w5cD_cos_angle_zero_p28 ∈ InnerProductGeometry.cos_angle
  ⇒ cos∠(v1,0,v2)     = (x1+x2−x5)      / (2‖v1‖‖v2‖)
  ⇒ cos∠(v1,0,v+v1)   = (x1+x2−(x5−t))  / (2‖v1‖‖v2‖)
  ⇒ cos 严格比较（正分母 + t>0）        -- 即 HOL `xrr_increasing` 展开式
Real.cos_lt_cos_of_nonneg_of_le_pi       -- cos 在 [0,π] 严格下降 ⇒ ∠(v1,0,v+v1) < ∠(v1,0,v2)
w5cD_angles_add_aff_ge_p28 (v2) / (v+v1) -- 两次 ANGLES_ADD_AFF_GE ⇒ ∠(v2,0,w) < ∠(v+v1,0,w)
Real.cos_lt_cos_of_nonneg_of_le_pi + cos 公式 ⇒ dist(v2,w) < dist(v+v1,w)
```

**与 W2 配方的一处等价改写**：`xrr_increasing`（LA22，`xrr_increasing_p22` 已证）**不在 LA28 的 import 闭包**
（LA28 只 import LA1/LA17/LA34/Mathlib；LA34 不 import LA22）。为守「零 import 变更」，把
`xrr` 单调性**就地展开为它等价的分母比较**（`xrr y1 y2 y6 = 8(1−(y1²+y2²−y6²)/(2y1y2))`，故
`xrr(‖v1‖,‖v2‖,‖v‖) < xrr(‖v1‖,‖v2‖,‖v2−v1‖) ⟺ (x1+x2−x5)/D < (x1+x2−(x5−t))/D`，D>0），
数学内容与 HOL 的 `xrr_increasing` 步逐字同值。若后续允许改 import 面，可换成 LA22 的现成件。

## 3. `INCREASING_IN_ANGLE` 状态

**已闭**（LA28 gate 完成）。它此前是 4 支小件（`A_COM_MK1`/`A_COM_MK1_TW`/`AA_COM_MK`/`AA_COM_MK_TW`）
的唯一上游门；门开当波即全部收割。

## 4. own-sorry 与剩余面

- `lean/Kepler/Text/LocalAuto28.lean`：54 → **49**（删除面恰 5 条 `  sorry`，零 sorry 搬移）。
- 剩余 49 条的分类（`logs/own_sorry_after_w3.tsv`）：
  - **`Finset.inf` 四支（W4 主目标）**：`DEFORMATION_DIST_LE_V3_DEFOR_{A,B}_COM_MK(_TWO_CASES)_p28`
    （HOL 块 128 / 125 / 122 / 114 行）——全上游已净，唯一新工位是「有限索引族的一致 ε」。
  - **2 支 KNOWN MIS-PORT（禁碰）**：`V3_DEFOR_EQ_IN_FF_SUB_MK_p28`、`V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`。
  - 其余 43 条：`EQ`/`NOT_IN_V`/`AZIM`/`INTERIOR_ANGLE`/`LUNAR`/`TAUSTAR`/`CONVEX_LOCAL_FAN`/注册表 twin 等下游件。

## 5. 波 4 工单（按可机械性排序）

1. **A_COM_MK（128）→ A_COM_MK_TW（125）**：`MP_TAC DEFORMATION_DIST_LE_MK_A` + inf 折叠；
   公开件 `DEFORMATION_DIST_LE_MK_A_p28` 现在**已转净**（`la34-hm2` 落库 `HYPER_MM_COLLINEAR_TWO_CASES`），
   可直接消费，无需再镜像 `w5cD_MK_A_p28`。
2. **B_COM_MK_TW（114）→ B_COM_MK（122）**：同一 inf 工位；MK 侧对角分支继续用 `w5cD_B_MK_p28`（干净）。
3. **有限半径族 min kit（本波已给模板，W4 直接复制）**：
   ```lean
   set S : Finset ℕ := (Finset.range k).filter (fun r => r ≠ l % k)
   have hstep : ∀ r, r ∈ S → ∃ e, 0 < e ∧ (∀ t, 0 < t ∧ t < e → …) := …
   choose e he hprop using hstep
   let f : ℕ → ℝ := fun r => if h : r ∈ S then e r h else 1
   obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image S f hSne
   -- hf0 : f r0 = e r0 hr0（dif_pos），hle : e r0 _ ≤ e (i%k) _
   -- 周期回折：CHANGE_W_IN_BBS_MOD_IS_SCS_p28（(i%k)%s.k = i%s.k 走 Nat.mod_mod）
   --           CHANGE_A_SCS_MODR_p28
   ```
   这正是 HOL `inf {(e i) | i<k ∧ …}` 的 Lean 对等物（用 `Finset.exists_min_image` 取 min，
   而不是 `Finset.inf`/`Finset.min'`；`SKOLEM_THM` 由 `Classical.choose` 吸收）。
4. 剩余下游件按「谁解锁最多」推进；2 支 MIS-PORT 继续冻结待上游裁。

## 6. 公理面原文（`logs/axioms_r2.log`）

```
'Kepler.Text.V3_DEFOR_INCREASING_IN_ANGLE_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

5/5 恰标准三（`propext, Classical.choice, Quot.sound`；零 `sorryAx`）。

## 7. kit 与 apply-check

| 项 | 值 |
|---|---|
| `kit-w3.diff` | 488 行；**+437 / −5**；单文件 `lean/Kepler/Text/LocalAuto28.lean` |
| 删除面 | **恰 5 条** `  sorry`（`grep -c '^-'` = 6，含 `---` 文件头）；无公开陈述行、无 import、无过时注记删除 |
| 陈述冻结 | 5 支签名段 base vs Work 逐字 `SIGNATURE_IDENTICAL`（`ALL_FROZEN`） |
| `git apply --check` | **PASS @ `5e24726c`**（`logs/applycheck.log`，RC=0） |
| 应用复验 | 干净 HEAD 文件上 `patch -p1` 后与 `Work.lean` **逐字节相同**（`cmp` OK） |
| sha256 | `kit-w3.diff` = `1c384cee69dc5d18e06659202a9477f6b916e097cf1bfc8b40819b6e58c22e4d`<br>`Work.lean` = `9d9d441fd05b1a205233225e858565506ebc5d54936b0f3baa10e7f4e27e0118`<br>`AxiomsProbe.lean` = `8b0feecaa8d14702a7cbb5bb48917fc0ee86f25926f70bd03917a9d3ce1de021` |
| import 面 | **零变更**（LA1 / LA17 / LA34 / Mathlib） |
| 主仓 status | 收工时 `git status --porcelain` **空** |

## 8. 预算

| 项 | 用量 |
|---|---|
| 墙钟 | ≈ 2h（预算 3h） |
| 工具调用 | ≈ 88 / 120 |
| standalone `lean` | 8 轮（2 轮 scratch 快测 + 6 轮 Work 全量），**并发 1**，全程 `nice -n 19` |
| 禁用项 | 零 `lake build`、零 `auto_gate`、零官方地图 |

## 9. 风险与注记

1. **`ANGLES_ADD_AFF_GE` 是本地副本**（LA7 原件未动）。若 LA7 侧日后改动该件，LA28 的副本需同步；
   更长期的解是把 LA28 改成 `import Kepler.Text.LocalAuto7`（非本波授权面，未做）。
2. **`w5cD_dist_gt_small_p28` 只给 `t > 0` 单侧**（AA 只消费单侧）；若 W4 的 inf 四支需要双侧，
   同一证明把 `abs_lt` 打开即可（模板已就位）。
3. **本波未消费 `HYPER_MM_COLLINEAR_TWO_CASES_p34`**：`la34-hm2` 在施工期间把它闭合了（`c98f4f33`），
   本波仍用 `HYPER_MM_COLLINEAR_p34` + 前驱重索引内联（等价、不依赖该件的最新状态），
   所以 kit 对上游 LA34 的改动**不敏感**（实测 apply-check 在 `5e24726c` 通过）。
4. **AA 两支的 `i ≢ l+1` 分支**是「`hi` + 下界连续 + 有限族 min」，与原 HOL 走
   `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK`（inf 件）的路线不同但结论同值；这使 AA 两支**先于**
   inf 四支闭合并把 min kit 提前定型（W4 直接复用）。
5. 4 支 inf 件仍为 sorry；其「有限 inf」工位已无未知数（本波模板 + `la34-hm2` 净化的 `MK_A` 公开件）。
