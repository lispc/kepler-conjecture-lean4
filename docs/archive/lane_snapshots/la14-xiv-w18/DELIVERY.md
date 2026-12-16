# la14-xiv-w18 交付

## 一句话结论

LA14 的 `XIV_DEFORMATION_p14`、`XIV_ECAU_p14`、`XIV_ECAU_BACK_p14` **三件全闭**，`#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`；LA14 own-sorry **5 → 2**（只剩下一波车道的 `zlz_wedge_boundary_p14:5864` / `ZLZTHIC_p14:5881`）；全文件 `nice -n 19 lake env lean Kepler/Text/LocalAuto14.lean` **RC=0 / 0 error**（20.0 s）；`kit.diff` 在 HEAD `090ecc59`（LA14 文件与当前 HEAD `00651d07` 逐字相同）上 `git apply --check` **PASS**；三件冻结陈述逐字未动（21/17/22 行程序化比对 IDENTICAL）。主仓零改动（只用 `git show` / `git apply --check` 只读；施工在 `/tmp/la14-xiv-w18/` 的 APFS CoW 镜像中）。

## §1 三件状态

| 声明 | 基线行 | 交付后（docstring/theorem） | 证明体行 | 状态 | `#print axioms` |
|---|---|---|---|---|---|
| `XIV_DEFORMATION_p14` | 4322 | 4730 / 4732 | 4753–4754（2 行：一行 `exact w17_xiv_deformation_strict … h1.1.1 h1.1.2 …`） | 闭 | `[propext, choice, Quot.sound]` |
| `XIV_ECAU_p14` | 4756 | 4756 / 4757 | 4774–4892（119 行） | 闭 | 同上 |
| `XIV_ECAU_BACK_p14` | 5456 | 5572 / 5574 | 5596–5851（256 行） | 闭 | 同上 |

- 文件行数：6809 → 7187（净 +378）；`kit.diff`：**+408 / −30**。
- own-sorry：`grep -c '^\s*sorry\s*$'` = **2**；注释里 3 处 `sorry` 字样（:18/:53/:2597）不计。
- 未新增 import；未新增任何命名声明（三个证明全部内联；私件命名规范 `w18_`/`w5cA18_` 因此无新增撞名面）；仅在 `namespace Kepler.Text` 末尾 `end` 前新增 4 行 `/-! ### w18 axiom audit -/` + 3 条 `#print axioms`（与 w14/w17 的审计块同例）。

## §2 关键工程决定：`XIV_DEFORMATION_p14` 的位置迁移

w17 的私证 `w17_xiv_deformation_strict` 在**基线 LA14:4628**，位于公共 `XIV_DEFORMATION_p14`（4322）**之后**；Lean 无前向引用，故 1 行转调在原位置不可写。处置：把冻结的 21 行陈述块（`theorem … := by`）**原样搬到 w17 kit 之后、`XIV_ECAU_p14` 之前**（新 4732），body 改为 1 行转调。脚本比对：搬移前后 21 行陈述 **IDENTICAL**（`logs/` 见 Evidence §3）。这是本次 diff 中唯一的“块移动”（−25/+26 行，其中签名 21 行逐字相同）；不搬 sorry、不改陈述。

## §3 证明路线（供 boundary/ZLZTHIC 车道参考）

### 3.1 `XIV_ECAU_p14`（HOL ZLZTHIC.hl:2562，`MATCH_MP_TAC XIV_DEFORMATION` 的 Lean 版）

1. `dh := fun p => dihV 0 (w p.1) (w p.2.1) (w p.2.2)`，`h4 := fun i j k => rfl`；`h2/h3 := h5/h6`、`h5/h6 := h7/h8` 直接对位。
2. 核心 `haz0`：对移位族 `u i = w (i+1)` 套 `KCZXLLE_SYM_p14`（HOL `KCZXLLE_SYM [w o SUC]`），把三种索引型（`(p,q,q+1)` / `(p,p+1,q)` / `(p+1,p,q)`）统一为 `azim 0 (w i) (w j) (w k) = 0`。集合等式 `u '' Icc 0 r = w '' Icc 1 (r+1)`、`h2u` 用 XIV_ECAU 的 `affGt` 前提（下标 `a+1`）。**`r = 0` 单独走空模式支**（冻结陈述没有 `1 ≤ r`，与 BACK 不同；该支由索引条件自相矛盾，`omega` 收口）。
3. `hdih0`：`azim = 0 → dihV = 0`，用 `AZIM_DIHV_SAME_STRONG`（`haz` 重写后 `0 ≤ π` 由 `Real.pi_pos.le`）。
4. 三个 `dh (…) = 0` 前提（`hZ7/hZ8/hZ9`）由 `haz0` + `hdih0` 逐型给出（`omega` 处理 `p≠q`、`p≠q+1`、`p+1<q`、`q<p` 的析取）。

### 3.2 `XIV_ECAU_BACK_p14`（HOL ZLZTHIC.hl:2938）

严格按 HOL 反向族路线：

1. `hpos_r`（`h5` 在 `i=r`）→ `hcop : Coplanar {0,w1,w2,w r,w(r+1)}`（`h6` + `h3` 经 `AFF_GT_SUBSET_AFFINE_HULL` 进入 `affineSpan {0,w(r+1),w r}`）→ `coplanar_cross_scale_p14` 得 `t0 > 0`、`cross3 (w r)(w(r+1)) = t0 • cross3 (w1)(w2)`。
2. 反向族 `u i = w ((r+1)-i)`：`hUeq`；正规 `cross3 (u 0)(u 1) = (-t0) • cross3(w1)(w2)`；`cyclicSet` 经 `cyclic_set_scale_p14`（尺度 `-t0`）转移。
3. 反向 `azimCycle`（HOL 的 `azim_cycle` 段）：`azim_cycle_scale_p14`（正尺度 `t0`）+ `azim_cycle_neg_p14`。后者需要 `∀ x ∈ U, e ⬝ cross3 x (azimCycle e x) ≠ 0`：
   - `x = w j (1≤j≤r)`：`h5 j`（`0 < (w j × w(j+1))·e`）+ `h7 j`；
   - `x = w(r+1)`：`h8` + `affGt_pair_iff`：由 `h6` 得 `w1 = c • w r + k • w(r+1)`，`c ≠ 0`（否则 `{0,w1,w(r+1)}` 共线与 `h10` 在 `(1, r+1)` 矛盾），于是 `e ⬝ cross3 (w(r+1)) w1 = c * (e ⬝ cross3 (w(r+1)) (w r)) = -c*t0*(e·e) ≠ 0`。
4. `KCZXLLE_SYM_p14 u r ((r+1)-i) ((r+1)-j) ((r+1)-k)`：反序索引的重排（HOL 的 `ARITH_TAC` 支）与 `r=0` 无虞（BACK 自带 `h2 : 1 ≤ r`）。
5. 与 ECAU 相同：`hdih0` + `hZ7/hZ8/hZ9` + `XIV_DEFORMATION_p14` 收口。

## §4 公理面（逐字，`logs/c7.log`）

```
'Kepler.Text.XIV_DEFORMATION_p14'  depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XIV_ECAU_p14'          depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.XIV_ECAU_BACK_p14'     depends on axioms: [propext, choice, Quot.sound]
```

无 `sorryAx`。所有消费件（`w17_xiv_deformation_strict`、`KCZXLLE_SYM_p14`、`AZIM_DIHV_SAME_STRONG`、`coplanar_cross_scale_p14`、`cyclic_set_scale_p14`、`azim_cycle_scale_p14`、`azim_cycle_neg_p14`、`affGt_pair_iff`、`AFF_GT_SUBSET_AFFINE_HULL` 等）的传递闭包由这三条 `#print axioms` 代表；无上游 sorryAx 渗入。

## §5 删除面（逐行类别）

`kit.diff` 的 30 条删除行，全部属于以下三类：

1. **3 条 `sorry`**：`XIV_DEFORMATION_p14`/`XIV_ECAU_p14`/`XIV_ECAU_BACK_p14` 的 body。
2. **过时 docstring 的 `NEEDS` 片段**：`XIV_ECAU` 1 行（整行替换为同义无 NEEDS 行）；`XIV_ECAU_BACK` 2 行（3 行 docstring 压到 2 行）；`XIV_DEFORMATION` 的 NEEDS 行随搬移一并更新（新位置 2 行）。
3. **搬迁块**：`XIV_DEFORMATION_p14` 的 21 行冻结陈述 + 其 docstring 2 行 + 空行 1 行（在新位置逐字重出，陈述经脚本比对 IDENTICAL）。

无其他删除；无陈述改动；无 `_hpin/_haff/h4` 的 `Icc` 改动；未触碰 `zlz_wedge_boundary_p14` / `ZLZTHIC_p14`。

## §6 给下一波 boundary 车道的接口注记（关键路径已清）

- **最终签名未变（逐字）**，调用方式与 `la14-zlz-scout-w1/workorder.md` 完全一致：
  - `XIV_ECAU_p14 f r uu a b h1' h2' h3' h4' h5' h6' h7' h8'`（新行 **4757**）；
  - `XIV_ECAU_BACK_p14 f r' uu a b h1' … h12'`（新行 **5574**）。
  两者结论同为 `∃ e > 0, ∀ |t| < e, f (w 1) t ∈ wedgeGe 0 (f (w (r+1)) t) (f (w (r+2)) t) (f (w r) t) ∧ f (w (r+1)) t ∈ wedgeGe 0 (f (w 1) t) (f (w 2) t) (f (w 0) t)`（`w` 即传入族）。
- **行号漂移**（以 grep 为准）：`zlz_wedge_boundary_p14` 5482 → **5855**（sorry 5864）；`ZLZTHIC_p14` 5497 → **5870**（sorry 5881）；`XIV_DEFORMATION_p14` 4322 → 4732；`XIV_ECAU` 4756 → 4757；`XIV_ECAU_BACK` 5456 → 5574。
- **无新增 import / 无新增公共声明**：boundary 车道不需要新的 import 或桥接；`XIV_ECAU(_BACK)` 的证明体全内联，无任何 `w18_*` 公共面需要消费。
- **boundary 的两个直接前提现在都 standard-three**；按工单硬序可以直接施工 boundary → ZLZTHIC。`XIV_ECAU_BACK` 的证明里给出了完整可复用的模式：反向族 + `KCZXLLE_SYM`、`coplanar_cross_scale` + `cyclic_set_scale` 换正规、`azim_cycle_scale` + `azim_cycle_neg` 反向圈；boundary 的 S8 若需同类换正规，可照搬该段（对照交付全文 `LocalAuto14.lean` 5600–5720 行，`XIV_ECAU_BACK_p14` 体内的 `hcop`/`hcross_u`/`hposcond`/`h4u` 段）。
- **仍开的两件**：`zlz_wedge_boundary_p14`（预期 600–850 行，HIGH）与 `ZLZTHIC_p14`（10–18 行装配，LOW）；它们的喂点（`zlz_reduction`/`zlz_generic`/`zlz_wedge_skolem`/`zlz_azim`/`zlz_wedge_refl`/`zlz_wedge_open`/`EGHNAVX`）均未动。

## §7 风险与注记

1. **文件头注释（:18–19）过时**：仍写 “`zlz_*`, `XIV_*` … keep `sorry` bodies”。按“删除面最小化”未改（改动会波及与其他车道共享的文件头）；**own-sorry 实测 2，以此为准**。
2. **`XIV_ECAU` 的 `r = 0` 支**：HOL 未显式分叉（其 `1..r+1` 在处理中自然收缩）；Lean 冻结陈述没有 `1 ≤ r`，故 `haz0` 内单独给出该空模式支。`XIV_ECAU_BACK` 有 `h2 : 1 ≤ r`，无需分叉。
3. **`dot3`/`cross3` 的 coercion 形态**：`⬝ᵥ` 的 `.ofLp` 插入会让 `rw [dot3_smul_right_p14]` 之类的语法匹配失败（defeq 成立但不同形）。本件改用“整子项 rw + `exact`（defeq 收口）”或“逐字同形 `have … = … := lemma`”规避；后续车道遇到同样症状可照此处理（见 `logs/c4.log`–`c7.log` 的收敛过程）。
4. **`azim_cycle_neg_p14` 的第 4 前提**是 BACK 的唯一非平凡缺口（HOL 的 `th3a`+算术段），本件用 `affGt_pair_iff` 的系数 + 非共线性给出 `c ≠ 0`，比 HOL 的 `AFF_GT_2_1` 展开短。
5. **验证环境**：镜像 `/tmp/la14-xiv-w18/lean` 由主仓 `cp -c -R`（APFS CoW，77 G 逻辑量、零额外物理占用）；主仓 `git status` 收工为空，`.lake` 未写入。

## §8 预算自报

约 **45 次工具调用 / 约 60 分钟**（含镜像复制 ~2 min、7 轮单文件编译，每轮 20 s 级）。2-strike 记录：`XIV_ECAU` 一次通过；`XIV_ECAU_BACK` 采用 HOL 路线，首版 6 处局部错误（omega 缺前提、`affGt_pair_iff` 三个 side condition、coercion 形态的 `rw` 失败），两轮局部修复后全绿；未换路线、未搬 sorry、未硬凑。未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；并发 ≤ 2（实际单线程）。

## 产物位置

- `~/c17_backup/lane_snapshots/la14-xiv-w18/DELIVERY.md`（本文件）
- `…/Evidence.md`（原始证据）
- `…/Work.lean`（三件插入块 + 审计块，逐字自交付文件；非独立可编译）
- `…/kit.diff`（+408 / −30；对 `lean/Kepler/Text/LocalAuto14.lean`）
- `…/LocalAuto14.base.lean`（基线，= HEAD `090ecc59` 版本）与 `…/LocalAuto14.lean`（交付后全文）
- `…/logs/`（`baseline.log`、`c1`–`c7.log`；`c7.log` 为全绿终局，含三条 `#print axioms`）
