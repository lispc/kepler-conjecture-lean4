# DELIVERY.md — atn-box-wide-w1（2026-11-30 收线）

车道：`atn-box-wide-w1`（用户 2026-11-30 明批「WKGUESB B4：发车」）。
checker kit 缺口 B4：`atnUnaryBox` 的 `|t|>1` 盒变体 + range-reduction。
工具链 **Lean 4.32.2**（Mathlib = `.lake-432` 池冻结版）；工作区 `/tmp/atn-box-wide-w1/`；
**主仓 tracked 零改动**（收工 `git status --porcelain` 仅见编排者在飞的
`docs/priority-queue.md` ERRATA 编辑，非本车道文件）；产物交 `patch.diff`。

---

## 0. §7.2 口径（开工即钉）

| 项 | 内容 |
|---|---|
| 原命题（工程件） | kit 缺口 B4：`QitnpeaKit6.lean` 的 `atnUnaryBox`（`UnaryBox Real.arctan I`）带 `hR1 : R ≤ 1`，只吃 |t|≤1 区间；两个实测卡点（WKGUESB case-140 f_gamma、QITNPEA 13 个 atn-blocked 子叶）都死在这条前提上。目标 = 纯新增 wide 变体，不动既有声明一字节。 |
| 当前方法 | 值通道 = 端点级 range reduction（`arctan t = π/2 − arctan(t⁻¹)`，Mathlib `Real.arctan_inv_of_pos`，π/2 用 kit 既有 `pi_mem` 有理包络），|q|≤1 分支与窄版完全一致；first 通道不变（区间普适）；second 通道 = `atnWideB`（R≤1 分支：`min(2R/((1+R²)(1+r2)), 13/20)`；R>1 分支：`min(1/(1+r2), 13/20)`；13/20 = 通用方界，真上确界 3√3/8≈0.6495，平方形式 `4u/(1+u)^4 ≤ 27/64`，因式分解 `(3u−1)²(3u²+14u+27) ≥ 0`）。soundness 走同一 `UnaryBox` 框架（同 smooth/first_eq/second_eq/value_mem/first_mem/second_mem 场）。 |
| HOL 原版证明对象 | HOL `informal_interval.atn` 的区间界无 |t|≤1 限制（mv2 已勘：azure 的 atn 界无此限制）；本件 = 我方表示层对该域覆盖的补齐，无独立数学对象。 |
| 证书单位/信任类别 | `UnaryBox Real.arctan I`（value/first/second 三通道 + 场级证明），端点 2^−256 outward（`roundOut`）——与既有 `atnUnaryBox` 同框架、同网格、同信任类别；尾部 `#print axioms` 自审同款。 |
| 终止参数 | E2E 搜索 = mv2 同款 M10+M19 忠实镜像：帽 64、最宽轴中点二分、~20 min 预算（实测 154 s/2.8 min 收敛）。 |

## 1. 闸 1 — Kit 变体（判：PASS）

- `QitnpeaKit6.lean` 纯新增 **382 行**（`git apply --stat`：382 insertions / **0 deletions**），
  追加于尾部审计块前；新增 6 条尾部 `#print axioms`：
  `half_pi_mem` / `atnPtLo_le_arctan` / `arctan_le_atnPtHi` / `atn_second_abs_le_inv` /
  `atn_second_abs_le_rat` / `atnUnaryBoxWide` **全部 = `[propext, Classical.choice, Quot.sound]`**。
- **既有 30 条尾部审计逐字节不变**（`diff kit_base.out kit_wide4.out` 前 30 行 = 0 差异）——
  `atnUnaryBox` 及全部既有声明零改动实测确认。
- 4.32 岛编译：**rc=0 / 0 error / 0 sorryAx**（基线 kit 8.51 s / 3.37 GB；wide kit 8.89 s / 3.31 GB，
  编译时间 +4.5%）。
- 关键 Lean 事实（全部新证，无新公理）：
  - `half_pi_mem`：π/2 有理包络（由 `pi_mem` 导出）；
  - `atnPtLo/atnPtHi` 四分支逐点紧包络（≥1 / [0,1) / [−1,0) / <−1，含跨零与倒数守卫：
    q<−1 支用 `rat_cast_neg_inv_real` 桥接 `(−↑q)⁻¹`，`inv_nonneg` 守分母非零）；
  - `atn_second_abs_le_inv`：|s₂t| ≤ 1/(1+r2)（因子 `2|t|/(1+t²) ≤ 1`，无 |t|≤1 需求）；
  - `atn_second_sq_le` / `atn_second_abs_le_rat`：|s₂t|² ≤ 27/64 ⇒ |s₂t| ≤ 13/20 全域。

## 2. 闸 2 — E2E GO（WKGUESB case-140；判：**GO**）

- 宽镜像（`jet6_v2.py` +51 行：`atn_pt_lo/atn_pt_hi/atn_wide_b/atn_box_wide` + `j_atn` 逐盒
  narrow/wide 选择）跑 mv2 同款忠实搜索（`search_wkguesb_lane.py`，帽 64）：
  - **全闭：leaves=288 / maxdepth=17 / unclosed=0**（对照基线 = mv2 的 **3,125 未闭**，
    当时 f_gamma 通道一叶未建）；墙钟 **154 s**（仪表复跑 2.8 min，两轮一致）。
  - 闭合直方图：**f_gamma（atn 析取）闭 199/288**；sqrt_x2−sqrt_x3 析取闭 86；
    sqrt_x2−sqrt_x5 析取闭 3 —— mv2 停止时卡死的 x2≈x3 对角区由 f_gamma 接管闭合。
  - f_gamma 构建失败仅剩 **3 个最深层对角 cell**（root + 2 子盒）：失败原因已**不是 atn**
    而是 **sqrt 通道跨负**（`sqrt_box` 的 `isqrt_floor` 在 VB 通道负下端断言）——
    这是 mv2 列出的缺口 2（sqrt-sub 通道），与本件 B4 正交；且这 3 个 cell 仍由其它析取闭合。
- **GO 依据**：atn 通道缺口消除（B4 目标达成）、case-140 析取体在帽 64 内全闭、
  无一盒触帽。**未外推**：不说 WKGUESB 全 case 族已闭；不说 sqrt 缺口已消。
- ERRATA（mv2 移交项 2 的精化）：mv2 将 root 盒 f_gamma 失败归因 atn |arg|≤1；
  本件实测 root 盒的 atn 消除后仍败于 **sqrt 跨负通道**（同一 f_gamma 里两个缺口叠加，
  atn 是主导缺口）。mv2 的三缺口清单维持，缺口 1（atn）由本件消除。

## 3. 闸 3 — QITNPEA 13 个 atn-blocked 子叶（判：**13/13 解锁**）

- 复现 recon `kit_repair_13031.json` 的分割树（冻结核语义、max-levels 4），
  13 个终局 atn-blocked 子叶（叶 18/19/20×5/21×4/24/32，路径逐条对上），
  逐一用宽镜像重测（`qitnpea_unlock.py`，`logs/qitnpea_unlock.json`）：
  **13/13 UNLOCKED**——全部构建成功且 slack > 0（+0.0151 ～ +0.0318），
  即 13/13 闭合为 PASS。零残留（无 wide-builds-NOTPASS、无 STILL-ERROR）。

## 4. 闸 4 — Parity（镜像 vs Lean 端点逐位；判：PASS）

- Lean 侧 `#eval` 探针（`work/parity_probe.lean`，输出 `num/den` 精确分数）
  vs Python 镜像（`work/parity_mirror.py`，Fraction）：**17/17 行逐位 diff = 0**。
  覆盖：14 个点（四分支 + 边界 q∈{1,0,−1} + WKGUESB 端点 ±3.543/4.071 + QITNPEA 1.06）
  的 `atnPtLo/atnPtHi`；3 组盒通道（wide 盒 / R≤1 盒 / 非零 r2 盒）的
  value/first/second（2^−256 roundOut 后）+ `atnWideB` 原值（含两分支 + min 两侧）。

## 5. 闸 5 — 回归（判：PASS，带 ERRATA）

- **C549CornerLeaf.lean**（mv2 车道的既有叶证书，36,893 行，走原 `atnUnaryBox` 窄路径，
  2 处窄 atn 盒）：对 patched kit 在 **4.32** 重编 **rc=0 / 0 error /
  `c549_corner_leaf_pass` = `[propext, Classical.choice, Quot.sound]`**（96.4 s wall / 8.05 GB RSS）。
- **ERRATA（工单验收项 5 的措辞勘误）**：工单建议用「既有 QITNPEA 叶」复编；
  实测 `QITNPEA13031_N13.lean`（v1 发射器产物）**在其出生车道就是 RC=1**
  （leaf_compile1–10 全败、无叶 olean，见 `qitnpea-hol2-lean-leaf-w1` DELIVERY D4；
  本车道复编复现同样的 7 个错误——hw6 的 max 原子与 hCoord6 wQ 推断等，
  属 v1 发射器历史缺陷，v2 发射器即为其修复件）。故回归对象改用**唯一一个
  真实编译过的既有叶证书 C549CornerLeaf**。本车道另以
  `WideAtnProbe.lean`（迷你宽叶，双 wide atn 盒，emit_leaf_v2 wide 路径发射）
  在 4.32 编译 **rc=0 / 0 error / 标准三**，覆盖宽路径的发射面。

## 6. 交付物（`patch.diff`，`git apply --check` PASS 于 `8bbcf878`）

| 文件 | 变更 | 内容 |
|---|---|---|
| `lean/scripts/qitnpeaemit/kit/QitnpeaKit6.lean` | **+382 / −0（纯新增）** | `qHalfPiLo/qHalfPiHi/half_pi_mem`、`atnPtLo/atnPtHi`（四分支紧包络）、`atnValueLoWide/HiWide`、`atn_second_abs_le_inv/sq_le/abs_le_rat`、`atnWideB`、`atnUnaryBoxWide`、6 条尾部审计 |
| `lean/scripts/qitnpeaemit/jet6_v2.py` | +52 / −1 | `HALF_PI_LO/HI`、`atn_pt_lo/atn_pt_hi/atn_wide_b/atn_box_wide`、`j_atn` 逐盒 narrow/wide 选择（R≤1 走原窄盒，语义零变化） |
| `lean/scripts/qitnpeaemit/emit_leaf_v2.py` | +161 / −30 | `atn_sides_wide`（无 R≤1 assert）、`emit_unary` 逐盒 narrow/wide、宽盒 `vlit`（atnPtLo/Hi 分支链）/`slit`（atnWideB unfold + min_eq）发射 |

Patch 头双侧 `a/lean/… b/lean/…`、6 个 `@@` hunk；`git apply --check` 干净通过。
**certtm 全程 hold**（本件纯区间 kit，未触碰 TM/bb_arb）。

## 7. 数字出处与复现（本快照）

- 岛环境：`work/env432.sh`（LEAN_PATH = 车道池 → `.lake-432` → 4.32 包；池复制式，0 symlink）。
- Kit 编译：`lean -R pool432 -o pool432/.../QitnpeaKit6.olean pool432/.../QitnpeaKit6.lean`（guard_wait 全程）。
- Parity：`python3 -I work/parity_mirror.py > logs/parity_mirror.txt`；
  `lean work/parity_probe.lean > logs/parity_lean.txt`；`diff` = 0。
- QITNPEA：`python3 -I work/qitnpea_unlock.py`（→ `logs/qitnpea_unlock.json`）。
- WKGUESB：`python3 -I work/search_wkguesb_lane.py`（logs/wkguesb_wide.log）；
  仪表复跑 `work/search_wkguesb_instr.py`（logs/wkguesb_instr.log：直方图/构建失败计数）。
- 发射验证：`python3 -I work/emit_wide_probe.py` → `work/out/WideAtnProbe.lean`（4.32 rc=0）。
- 回归：`C549CornerLeaf.lean` 对 patched kit 重编（logs/c549_regress.{out,time}）。

## 8. UNRESOLVED / 移交项

1. **sqrt 跨负通道**（f_gamma root 盒现存 blocker）：`sqrt_box` 的 VB 通道下端为负时
   `isqrt_floor` 断言失败——需 sqrt 域推理或复数步（mv2 缺口 2，正交，未在本件范围）。
2. WKGUESB 其余 case 族与完整 prep-cell 覆盖（需逐 case 重跑；本件只证 case-140 全闭）。
3. 叶级发射量产（WKGUESB f_gamma 叶 DAG ~5× C549）：发射器已就绪（宽路径已验证），
   实际发射与 4.32 叶编译属后续工单。
4. `docs/priority-queue.md` 回写（编排者动作）：pq §1/§8 一条 + mv2 移交项 2（kit atn
   |t|>1 变体）结案，指向本快照。
