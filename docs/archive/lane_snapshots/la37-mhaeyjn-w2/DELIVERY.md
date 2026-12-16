# la37-mhaeyjn-w2 — 重型施工车道交付（**PARTIAL：两件未闭，0/2**）

基线：主仓 `main` @ `412e373a`（收工时 HEAD 已前进到 `2effe8ad`；已核验
`git diff --stat 412e373a..HEAD -- lean/Kepler/Text/LocalAuto37.lean` **为空**，
故 kit 在新 HEAD 上 `git apply --check` 仍 PASS）。施工副本 `/tmp/la37-mhaeyjn-w2/Work.lean`；快照本目录。
纪律：主仓 **0 tracked/untracked 改动**（本车未写主仓；`git status` 现有
` M lean/Kepler/Text/PackingAuto22.lean` 属并发车道，mtime 非本车产物）；未跑
`lake build` / `auto_gate.sh` / 地图仪器；只用 `nice -n 19 lake env lean`（单进程）。

---

## 0. 一段话结论

两件**仍未闭**（LA37 own-sorry 2→2），但把上波的三个"缺口"中的 **B-1 与两个 azim
交换件彻底净证**，并**否证了上波的 B-2/B-3 路线**：`p = u` 支（C4）不需要 azim 连续性，
用**同一文件内已净证的** `AZIM_PI_ITER_LOCAL_FAN_p37`（形变扇 + `l = 2` + 平面
`affineSpan {0,v,u}`）即可直接给 `azim 0 u_t r q = π`。真正的剩余缺口只剩**逐 dart
四支分派里的一件装配引理** `w_b14_dart_convex`（数学四支全部有纸面证明，卡在 Lean
plumbing：`Submodule.mem_span_pair` 的等式方向、`rhoNode1_p2`/`rhoNode1` 的 syntact
不匹配、`hpin` 的 `u ≠ u'` 方向、`subst` 清变量），约 250–300 行机械代码 + 4 处语义修正。

**新发现（对上波配方的勘误，价值最高）**：
1. **B-2 不需要**。C4（`p = u`）用 `AZIM_PI_ITER_LOCAL_FAN_p37`（LA37:4079，已净证）
   在**形变扇**上取基 `r = ιu`、`l = 2`、平面 `affineSpan {0,v,u}`：
   给 `azim 0 u_t r q = π`，`azim_compl` 转成 `A_t = π`。平面归属只需
   `q, r ∈ affSpan {u,v,w}`（`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` 第二/三合取，LA5:6766）
   + `u_t ∈ affSpan {0,v,u}`（`_haff` + `w` 与 `0,v` 共线），**全部无需连续性**。
2. **B-3 不需要**。`q = u` / `r = u` / 固定 dart 三支都由 **target 交换**
   `IN_AFF_GT_IMP_AZIMEQ2_p37` + **reference 交换**（`azim_compl` 组合，本波净证
   `w_b14_azim_ref_swap`）处理，无需共面 0/π 分析。
3. **B-1 已净证**为 `w_b14_affGt_pair`（消费本文件已净证的 `CONTINUOUS_POS_PRES_p37`，
   HOL `ss` 窗的同构件），不需要自造线性泛函 `L(x)`。
4. `p` 内点（`p ∉ {v,w}`）的两条关键平面事实由 `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`
   直接给：`ρu, ιu ∈ affSpan {u,v,w}`；配合 K2 的"`q ∈ span {v,u}`"⇒ 换基
   （`w_b14_span_swap`，显式系数免维数）。
5. **施工期间 LA14 塔塌（`da88b3ca`，own-sorry 2→0）**：`w9_zlz_azim_strict`
   （LA14:3811）与 `zlz_wedge_boundary_p14`（LA14:5855）现已净证且与
   `zlz_reduction_p14` 的 h4/h6/h7 槽完全对应。下一波若四条 dart 支的 plumbing
   仍不收敛，可改走 **LA14 抄体**路线（h4 槽需补
   `∀ p ∈ V \ {v,w}, interiorAngle1 0 FF_t (f p t) ≤ π`，那正是 `w_b14_dart_convex`
   的 A 支内点情形——同样需要 `AZIM_PI_ITER_LOCAL_FAN_p37` 或半空间论证）。

---

## 1. 两件状态

| 目标 | 位置（Work.lean） | 状态 | 备注 |
|---|---|---|---|
| `MHAEYJN_CONVEX_LOCAL_FAN_p37` | `Work.lean:4262`（stmt）、`sorry`@`4387` | **OPEN** | 缺 `w_b14_dart_convex` + 总装 |
| `MHAEYJN_p37` | `Work.lean:4403`（stmt）、`sorry`@`4425` | **OPEN（被前件阻塞）** | 25 行 min 装配已定型 |

全文件 `lake env lean`：**RC=0 / 0 error**，仅剩上述 2 条 `declaration uses 'sorry'`。

## 2. 本波净证交付（5 件，全部 RC=0 且 `#print axioms` 恰标准三）

| # | 件 | Work.lean 行 | 内容 |
|---|---|---|---|
| 1 | `w_b14_affSpan_zero_eq_span` | 4283 | `affineSpan {0,A,B} = span {A,B}`（集合相等，`affineSpan_insert_zero`） |
| 2 | `w_b14_affGt_pair` | 4292 | **B-1**：`u_t ∈ affineSpan{0,p,u}` 连续 + `u_0 = u` ⇒ 窗口内 `u_t = c • u + h • p`（`c > 0`）；消费 `CONTINUOUS_POS_PRES_p37` |
| 3 | `w_b14_azim_ref_swap` | 4318 | **reference 交换**：`ut ∈ affGt {0,p}{u}` ⇒ `azim 0 p ut z = azim 0 p u z`（`azim_compl` + `IN_AFF_GT_IMP_AZIMEQ2_p37`） |
| 4 | `w_b14_halfspace` | 4334 | 半空间闭性：`n ⊥ v`、`n·u ≥ 0`、`ut = c • u + h • v`（`c > 0`）⇒ `0 ≤ n·ut` |
| 5 | `w_b14_span_swap` | 4344 | 显式换基：`q ∈ span{v,u}` + 两组非共线 ⇒ `v ∈ span{u,q}`（免维数） |

公理面实测（`logs/compile_final.log`）：
```
w_b14_affSpan_zero_eq_span : [propext, Classical.choice, Quot.sound]
w_b14_affGt_pair           : [propext, Classical.choice, Quot.sound]
w_b14_azim_ref_swap        : [propext, Classical.choice, Quot.sound]
w_b14_halfspace            : [propext, Classical.choice, Quot.sound]
w_b14_span_swap            : [propext, Classical.choice, Quot.sound]
```

## 3. 精确剩余缺口（唯一！）：`w_b14_dart_convex`

目标签名（已在 `Work_attempt_w2_partial_dart.lean` 写全，约 340 行，20 处 Lean 报错）：

```
private theorem w_b14_dart_convex
    (hcf) (hl) (hd) (hu) (huv) (huw) (hpin) (haff)
    {e1} (he1) (hLFt : ∀ t, |t| < e1 → LocalFan V_t E_t FF_t) (p) (hp) :
    ∃ e > 0, ∀ t, |t| < e → (∀ z ∈ V, azim 0 p_t q_t z_t ≤ azim 0 p_t q_t r_t) ∧ azim … ≤ π
```

**四支的数学证明（已完整推演，见 §4）**，**逐支的 Lean plumbing 修正清单**：

1. `Submodule.mem_span_pair.mp/mpr` 的等式方向是 **`a • x + b • y = z`**（左式在左！），
   不是 `z = …`。对应处需 `rw [← hab]` / `exact key.symm`。
2. `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` / `LOFA_IMP_NOT_COLL_IVS` 的结论用
   **`rhoNode1_p2` / `ivsRhoNode1_p2`**（与 `rhoNode1` defeq 但非 syntact），
   `rw [show rhoNode1_p2 … = rhoNode1 FF u from …]` 必须写成 `_p2` 形。
3. `hpin : ∀ u' ∈ V, u ≠ u' → …` 的第三个参数是 **`u ≠ u'`**；`ρu ≠ u` 要 `Ne.symm`。
4. **不要 `subst p`**：`subst` 会清掉 `p` 之外的绑定（实测把 `v`/`w` 从上下文里清掉，
   触发 15 处 `unknown identifier`）。改为 `rw [hpu]`（或先 `have hfp : f p t = p`）。
5. `obtain ⟨hlf, hcvx⟩ := hcf` 会**清掉** `hcf`（后续 `la37g5_clf2 hcf` 失败）；
   用 `have hlf := hcf.1` / `have hcvx := hcf.2` 保留。
6. `wedgeGe` vs `wedgeGe_p2`（defeq 但 simp 不折叠）：先
   `rw [show wedgeGe … = wedgeGe_p2 … from rfl]` 再 `simpa [cross3_p37, sub_zero] using AZIM_PI_WEDGE_GE_CROSS_DOT …`。
7. `Submodule.mem_span_pair` 造 witness 后收尾用 `rw [smul_add, smul_smul, smul_smul]; abel`
   （`module` 在带 `*` 的标量组合上偶发 `ring failed`）。

## 4. 四支证明摘要（直接照抄即可）

记 `q = ρp, r = ιp`，`A_0 = azim 0 p q r`；`A_0 ≤ π`（`X ∈ FF` 凸性桥
`w_b13_azimInFan_eq_azim`），`p 内点（p ∉ {v,w}）⇒ A_0 = π`（`HKIRPEP_ALT_p37.1`）。

- **固定 dart（`p,q,r` 皆 ≠ u）**：`A_t = A_0`。`z ≠ u`：t=0 凸性（`V ⊆ wedge` 桥
  `w_b13_wedgeInFanGe_eq_wedgeGe` + `WEDGE_GE_AZIM_LE`）。`z = u`：
  - `p = v`：`hB1`（`w5cB3_affGt_window`）⇒ `IN_AFF_GT_IMP_AZIMEQ2_p37` target 交换；
  - `p = w`：`haffGt_w`（K1 换基）⇒ 同上；
  - `p` 内点：`A_0 = π` ⇒ `wedgeGe = {x | 0 ≤ (p×q)·x}`（`AZIM_PI_WEDGE_GE_CROSS_DOT`）；
    `(p×q)·v = 0`（K2），`(p×q)·u ≥ 0`（`u ∈ V ⊆ wedge`）⇒ `w_b14_halfspace`。
- **`q = u`**：`A_t = azim 0 p u_t r = azim 0 p u r = A_0`（`w_b14_azim_ref_swap`；
  collinear 情形两侧同 0 由 `azim` 定义 `if_pos (Or.inr hcol)` 收口）。
  `z` 同理 ⇒ 整个 `azim` 阵列不变。所需 `u_t ∈ affGt{0,p}{u}`：
  `p = v` 用 `hB1`；`p = w` 用 `haffGt_w`；`p` 内点用 `p = ιu ∈ span{v,u}`（LUNAR）
  + `w_b14_span_swap` + `w_b14_affGt_pair`。
- **`r = u`**：`A_t = azim 0 p q u_t = A_0`（target 交换）。`z` 直接用 t=0 凸性。
  `u_t ∈ affGt{0,p}{u}`：`p = ρu ∈ span{v,u}`（LUNAR）+ `w_b14_span_swap` + `w_b14_affGt_pair`。
- **`p = u`**：`AZIM_PI_ITER_LOCAL_FAN_p37`（形变扇 `FF_t`，`v := r`，`l := 2`，
  `U := {r, u_t, q}`，`P := affineSpan {0,v,u}`）给 `azim 0 u_t r q = π`
  ⇒ `azim_compl` 给 `A_t = π`。`W`：`u_t = c' • u + h' • q`（`c' > 0`；
  `q ∈ span{v,u}`（LUNAR）+ `w_b14_span_swap` + `w_b14_affGt_pair`），
  `u_t × q = c'(u × q)` ⇒ 半空间与 t=0 同一 ⇒ `z ∈ wedge`。

## 5. 与上波配方的勘误（重要，省下一整条大支）

| 上波配方 | 本波结论 |
|---|---|
| B-2 azim 连续性（C4 必需） | **不需要**；`AZIM_PI_ITER_LOCAL_FAN_p37` 直接给 π |
| B-3 共面 0/π | **不需要**；target/reference 交换足够 |
| B-1 自造线性泛函 `L(x)` | **不需要**；`CONTINUOUS_POS_PRES_p37` 已净证（HOL `ss` 窗同构） |
| 弧索引簿记（HOL 490 行） | 由 K1/K2 + `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` 的 `ρ,ι ∈ affSpan{u,v,w}` 绕过 |
| 装配抄 LA14:3700–3790 | 仍需；但可更短（`MINIMIZE_OVER_MEMBERS_p17` 逐 p 窗 + A2/A3c 桥） |

## 6. kit 与验收

- `kit.diff`：**PARTIAL**，纯插入 **+110 行、0 删除**（5 件私有地基）。
  `git apply --check` 在 HEAD `412e373a` 上 **PASS**（已实测）。
- 删除面：**0 条 sorry**（两件仍开）。
- `#print axioms` 两件：本波无法给（仍 sorry）；5 件地基已过标准三。
- 主仓：本车 **0 改动**（`kit.diff` 只 `--check`，未 `git apply`）。

## 7. 产物

- `Work.lean` — 施工副本（RC=0，5 件地基 + 2 target sorry）
- `Work_attempt_w2_partial_dart.lean` — 四支分派引理的**完整尝试**（340 行，20 处 plumbing
  报错，逐条修正清单见 §3），下一波直接从此文件改
- `kit.diff` — PARTIAL 补丁（+110/−0，`git apply --check` PASS @ HEAD `2effe8ad`）
- `logs/compile_final.log` — RC=0 / 0 error / 2 sorry / 5 件 axioms
